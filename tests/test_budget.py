"""Tests for budget.py. Run from the budgeting-app folder:  python3 -m unittest discover tests"""

import datetime as dt
import http.cookiejar
import json
import re
import subprocess
import sys
import tempfile
import unittest
import urllib.error
import urllib.request
from argparse import Namespace
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import budget as b  # noqa: E402

D = dt.date


def txn(desc, amount, date=D(2026, 3, 5), ttype=""):
    return {"date": date, "desc": desc, "raw": amount, "amount": amount, "issuer_cat": "", "ttype": ttype,
            "merchant": b.merchant_key(desc), "source": "x.csv", "format": "CSV"}


def empty_learned():
    return {"descriptions": {}, "transactions": {}, "rules": [], "categories": {}, "renames": {}, "treatments": {},
            "reimbursements": {}, "settings": {"hide_refunded": True}}


CHASE_TEXT = """ACCOUNT SUMMARY
Previous Balance $100.00
Payment, Credits -$161.45
Purchases +$136.98
Fees Charged $0.00
Interest Charged +$12.83
Opening/Closing Date 12/15/25 - 01/14/26
ACCOUNT ACTIVITY
PAYMENTS AND OTHER CREDITS
01/04 SharkNinja Needham MA -61.45
01/11 AUTOMATIC PAYMENT - THANK YOU -100.00
PURCHASE
12/20 CORNER GROCERY #205 SPRINGFIELD IL 42.00
01/02 APPLE.COM/BILL CUPERTINO CA .99
01/05 Returned Payment 100.00
01/09 UNKNOWN SHOP LLC 1,000.00
"""


class Parsing(unittest.TestCase):
    def test_amounts(self):
        self.assertEqual(b.parse_amount(".99"), 0.99)
        self.assertEqual(b.parse_amount("(12.00)"), -12.0)
        self.assertEqual(b.parse_amount("12.00 CR"), -12.0)
        self.assertEqual(b.parse_amount("$1,234.56"), 1234.56)
        self.assertIsNone(b.parse_amount("abc"))

    def test_learn_key_ignores_digits(self):
        self.assertEqual(b.learn_key("ZZQ WIDGETS 4471"), b.learn_key("zzq  widgets 9902"))

    def test_pdf_sections_years_and_small_amounts(self):
        recs, closing = b.parse_statement_text(CHASE_TEXT, None)
        self.assertEqual(closing, D(2026, 1, 14))
        by = {r["desc"]: r for r in recs}
        self.assertEqual(by["CORNER GROCERY #205 SPRINGFIELD IL"]["raw"], 42.0)  # singular PURCHASE heading
        self.assertEqual(by["CORNER GROCERY #205 SPRINGFIELD IL"]["date"], D(2025, 12, 20))  # year rollover
        self.assertEqual(by["APPLE.COM/BILL CUPERTINO CA"]["raw"], 0.99)  # ".99" with no leading zero
        self.assertEqual(by["SharkNinja Needham MA"]["raw"], -61.45)

    def test_pdf_summary_check(self):
        recs, _ = b.parse_statement_text(CHASE_TEXT, None)
        note = b.pdf_summary_check(CHASE_TEXT, recs)
        # purchases: 42 + .99 + 100 (returned payment) + 1000 = 1142.99, but the summary says 136.98
        self.assertIn("WARNING purchases read as $1,142.99 but the statement says $136.98", note)
        self.assertIn("totals match the statement summary (credits)", note)
        self.assertIn("fees and interest read as $0.00 but the statement says $12.83", note)
        good = CHASE_TEXT.replace("+$136.98", "+$1,142.99").replace("+$12.83", "$0.00")
        self.assertNotIn("WARNING", b.pdf_summary_check(good, recs))

    def test_statement_gaps(self):
        notes = [{"closing": D(2026, 1, 14), "rows": 5}, {"closing": D(2026, 2, 14), "rows": 5},
                 {"closing": D(2026, 4, 14), "rows": 5}]
        gaps = b.statement_gaps(notes)
        self.assertEqual(len(gaps), 1)
        self.assertIn("Feb 14, 2026", gaps[0])


class Classifying(unittest.TestCase):
    def test_returned_payment_and_interest_are_not_purchases(self):
        t = b.classify(txn("Returned Payment", 100.0), [], [])
        self.assertEqual(t["kind"], "payment")
        t = b.classify(txn("PURCH INTEREST DEBIT ADJ", 12.83), [], [])
        self.assertEqual((t["kind"], t["category"]), ("fee", "Fees & Interest"))

    def test_precedence(self):
        L = empty_learned()
        t1, t2 = txn("TRADER JOE S #205", 40.0), txn("TRADER JOE S #205", 50.0, D(2026, 3, 6))
        txns = [t1, t2]
        b.assign_ids(txns)
        b.categorize(txns, [], [], L, {})
        self.assertEqual(t1["category"], "Groceries")  # built-in
        L["rules"] = [["TRADER JOE", "Food"]]
        b.categorize(txns, [], [], L, {})
        self.assertEqual(t1["category"], "Food")  # rule beats built-in
        L["descriptions"][b.learn_key(t1["desc"])] = "TJ"
        b.categorize(txns, [], [], L, {})
        self.assertEqual(t1["category"], "TJ")  # description choice beats rule
        L["transactions"][t2["id"]] = "Party"
        b.categorize(txns, [], [], L, {})
        self.assertEqual((t1["category"], t2["category"]), ("TJ", "Party"))  # one-off beats all

    def test_rename_and_merge(self):
        L = empty_learned()
        t = txn("STARBUCKS STORE 1", 5.0)
        txns = [t]
        b.assign_ids(txns)
        b.rename_category(L, "Dining", "Eating out")  # renames a built-in category
        b.categorize(txns, [], [], L, {})
        self.assertEqual(t["category"], "Eating out")
        self.assertNotIn("Dining", b.category_choices(txns, [], L))
        b.rename_category(L, "Eating out", "Dining")  # renaming back undoes it
        b.categorize(txns, [], [], L, {})
        self.assertEqual((t["category"], L["renames"]), ("Dining", {"Eating out": "Dining"}))

    def test_merge_can_be_undone(self):
        L = empty_learned()
        a, c = txn("OPEN TEMPLE VENICE", 18.0), txn("TICKETMASTER", 60.0, D(2026, 3, 6))
        txns = [a, c]
        b.assign_ids(txns)
        L["descriptions"][b.learn_key(a["desc"])] = "Entertainment"
        b.rename_category(L, "Entertainment", "Dining")  # merge
        b.categorize(txns, [], [], L, {})
        self.assertEqual((a["category"], c["category"]), ("Dining", "Dining"))
        del L["renames"]["Entertainment"]  # the Undo button
        b.categorize(txns, [], [], L, {})
        self.assertEqual((a["category"], c["category"]), ("Entertainment", "Entertainment"))

    def test_groups_and_budgets(self):
        self.assertEqual(b.group_of("Hobbies", set(b.DEFAULT_ESSENTIALS), {}), "Discretionary")
        self.assertEqual(b.group_of("Hobbies", set(), {"Hobbies": {"group": "Essential"}}), "Essential")
        txns = [txn("TRADER JOE S", 100.0, D(2026, m, 10)) for m in (1, 2, 3, 4)]
        b.assign_ids(txns)
        b.categorize(txns, [], [], empty_learned(), {})
        res = b.analyze(txns, None, set(b.DEFAULT_ESSENTIALS), {"Groceries": {"budget": 80.0}})
        row = res["cat_rows"][0]
        self.assertEqual((row["budget"], row["last"]), (80.0, 100.0))


class Adjustments(unittest.TestCase):
    def build(self, rows, learned=None):
        txns = [txn(d, a, date) for d, a, date in rows]
        b.assign_ids(txns)
        L = learned or empty_learned()
        b.categorize(txns, [], [], L, {})
        return txns, L

    def test_refund_pairs_same_merchant_only(self):
        txns, L = self.build([("AIRBNB * HMWZ2ANYBM AIRBNB.COM CA", 400.46, D(2026, 1, 26)),
                              ("AIRBNB * HMWZ2ANYBM 4158005959 CA", -400.46, D(2026, 2, 2)),
                              ("WWW.HUME.LA WWW.HUME.LA CA", 500.0, D(2026, 3, 2)),
                              ("KA COACHING VENICE CA", -500.0, D(2026, 7, 30))])
        view = b.apply_adjustments(txns, L)
        kinds = {t["desc"][:6]: t["kind"] for t in view}
        self.assertEqual(kinds["AIRBNB"], "refunded")
        self.assertEqual(kinds["WWW.HU"], "charge")  # a same-amount refund from another merchant is not a match
        self.assertEqual(kinds["KA COA"], "refund")
        L["settings"]["hide_refunded"] = False
        view = b.apply_adjustments(txns, L)
        self.assertEqual(sorted(t["kind"] for t in view if t["desc"].startswith("AIRBNB")), ["charge", "refund"])
        self.assertTrue(all(t.get("pair") for t in view if t["desc"].startswith("AIRBNB")))

    def test_refund_must_follow_charge_within_window(self):
        txns, L = self.build([("DELTA AIR 006751", -660.04, D(2026, 1, 1)), ("DELTA AIR 006751", 660.04, D(2026, 2, 1)),
                              ("SPIRIT AIRL 487", 145.18, D(2025, 1, 15)), ("SPIRIT AIRL 487", -145.18, D(2026, 4, 4))])
        view = b.apply_adjustments(txns, L)
        self.assertNotIn("refunded", [t["kind"] for t in view])

    def test_spread_and_one_time(self):
        rows = [("WWW.HUME.LA WWW.HUME.LA CA", 3645.0, D(2026, 3, 19)),
                ("SQ *INSTITUTE FOR INTEGRA gosq.com AZ", 9000.0, D(2026, 4, 15)),
                ("TRADER JOE S", 50.0, D(2026, 3, 1)), ("TRADER JOE S", 50.0, D(2026, 6, 10))]
        txns, L = self.build(rows)
        gym, cert = txns[2], txns[3]  # sorted by date by the caller? find them instead
        gym = next(t for t in txns if t["desc"].startswith("WWW.HUME"))
        cert = next(t for t in txns if t["desc"].startswith("SQ *INST"))
        L["treatments"] = {gym["id"]: {"type": "spread", "months": 12}, cert["id"]: {"type": "onetime", "fund": "Certification"}}
        view = b.apply_adjustments(txns, L)
        shares = [t for t in view if t.get("spread_of") == gym["id"]]
        self.assertEqual(len(shares), 4)  # Mar..Jun: the statements end Jun 10
        self.assertEqual(shares[-1]["date"], D(2026, 6, 10))  # the last share is capped at the last statement date
        self.assertEqual(round(sum(t["amount"] for t in shares), 2), round(3645 / 12 * 4, 2))
        self.assertEqual((gym["kind"], cert["kind"], cert["fund"]), ("spread", "onetime", "Certification"))
        res = b.analyze(view, None, set(b.DEFAULT_ESSENTIALS))
        self.assertNotIn("Education", [r["category"] for r in res["cat_rows"]])  # one-time is not spending
        self.assertEqual(res["recurring"], [])  # monthly shares are not a "subscription"
        full = [t for t in view if t.get("spread_of")]
        txns2, L2 = self.build(rows)
        g2 = next(t for t in txns2 if t["desc"].startswith("WWW.HUME"))
        L2["treatments"] = {g2["id"]: {"type": "spread", "months": 2}}
        shares2 = [t for t in b.apply_adjustments(txns2, L2) if t.get("spread_of")]
        self.assertEqual([t["amount"] for t in shares2], [1822.5, 1822.5])
        self.assertTrue(full)


class PaidBack(unittest.TestCase):
    def setUp(self):
        self.txns = [txn("TRADER JOE S", 120.0, D(2026, 3, 5)), txn("DELTA AIR 0067", 600.0, D(2026, 3, 9)),
                     txn("WWW.HUME.LA", 1200.0, D(2026, 1, 10)), txn("SQ *INSTITUTE", 9000.0, D(2026, 2, 1)),
                     txn("SHELL OIL", 40.0, D(2026, 3, 20))]
        b.assign_ids(self.txns)
        self.L = empty_learned()
        b.categorize(self.txns, [], [], self.L, {})
        self.id = {t["desc"][:5]: t["id"] for t in self.txns}

    def view(self):
        return b.apply_adjustments(self.txns, self.L)

    def test_partial_counts_in_purchase_month(self):
        self.L["reimbursements"][self.id["TRADE"]] = {"amount": 60.0, "note": "Venmo from Alex"}
        v = self.view()
        back = [t for t in v if t.get("reimb_of")]
        self.assertEqual(len(back), 1)
        self.assertEqual((back[0]["amount"], back[0]["kind"], back[0]["date"], back[0]["category"]),
                         (-60.0, "refund", D(2026, 3, 5), "Groceries"))
        res = b.analyze(v, None, set(b.DEFAULT_ESSENTIALS))
        self.assertEqual(round(res["cat_month"]["Groceries"]["2026-03"], 2), 60.0)

    def test_full_is_hidden_or_shown(self):
        self.L["reimbursements"][self.id["DELTA"]] = {"amount": 600.0, "note": "work trip"}
        v = self.view()
        self.assertEqual(next(t for t in v if t["id"] == self.id["DELTA"])["kind"], "refunded")
        self.assertFalse(any(t.get("reimb_of") for t in v))
        self.L["settings"]["hide_refunded"] = False
        v = self.view()
        self.assertEqual(sum(t["amount"] for t in v if t["desc"].startswith("DELTA") or t.get("reimb_of")), 0.0)

    def test_with_spread_and_one_time(self):
        self.L["treatments"] = {self.id["WWW.H"]: {"type": "spread", "months": 12},
                                self.id["SQ *I"]: {"type": "onetime", "fund": "Certification"}}
        self.L["reimbursements"] = {self.id["WWW.H"]: {"amount": 600.0, "note": ""},
                                    self.id["SQ *I"]: {"amount": 2000.0, "note": "employer"}}
        v = self.view()
        shares = [t for t in v if t.get("spread_of")]
        self.assertEqual(shares[0]["amount"], 50.0)  # (1200 - 600) / 12
        fund = sum(t["amount"] for t in v if t["kind"] == "onetime")
        self.assertEqual(fund, 7000.0)  # 9000 - 2000 paid back by the employer
        self.view()  # running again gives the same result
        self.assertEqual(sum(t["amount"] for t in self.view() if t["kind"] == "onetime"), 7000.0)


class Files(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def test_safe_cell(self):
        self.assertEqual(b.safe_cell("=HYPERLINK(1)"), "'=HYPERLINK(1)")
        self.assertEqual(b.safe_cell("@SUM"), "'@SUM")
        self.assertEqual(b.safe_cell("TRADER JOE"), "TRADER JOE")

    def test_learned_roundtrip_and_backup(self):
        p = self.dir / "learned.json"
        L = empty_learned()
        L["descriptions"]["A"] = "Dining"
        L["categories"]["Dining"] = {"group": "Essential", "budget": 300.0}
        L["renames"]["Dining"] = "Eating out"
        b.save_learned(p, L)
        self.assertEqual(b.load_learned(p), L)
        b.save_learned(p, L)  # second save: the first version is backed up
        self.assertEqual(len(list((self.dir / "category_backups").glob("learned.*.json"))), 1)

    def test_out_dir_protection(self):
        a, c = self.dir / "A", self.dir / "C"
        a.mkdir()
        c.mkdir()
        rep = a / b.OUTPUT_DIR_NAME
        rep.mkdir()
        (rep / b.REPORT_MARKER).write_text(json.dumps({"statements_folder": str(a.resolve())}))
        b.check_out_dir(rep, a)  # same folder: allowed
        with self.assertRaises(b.BudgetError):
            b.check_out_dir(rep, c)  # another folder's report: refused
        other = self.dir / "other"
        other.mkdir()
        (other / "notes.txt").write_text("hi")
        with self.assertRaises(b.BudgetError):
            b.check_out_dir(other, c)

    def test_report_folders_are_not_read_as_statements(self):
        (self.dir / "A" / b.OUTPUT_DIR_NAME).mkdir(parents=True)
        (self.dir / "A" / "card.csv").write_text("x")
        (self.dir / "A" / b.OUTPUT_DIR_NAME / "transactions.csv").write_text("x")
        custom = self.dir / "custom"
        custom.mkdir()
        (custom / b.REPORT_MARKER).write_text("{}")
        (custom / "review.csv").write_text("x")
        files, _ = b.collect_files(self.dir, self.dir / "out")
        self.assertEqual([f.name for f in files], ["card.csv"])

    def test_dedupe_across_files(self):
        r1 = [txn("SHOP", 10.0), txn("SHOP", 10.0)]
        r2 = [txn("SHOP", 10.0), txn("SHOP", 10.0), txn("SHOP", 10.0)]
        out, removed = b.dedupe([("a", "CSV", r1), ("b", "CSV", r2)])
        self.assertEqual((len(out), removed), (3, 2))


class Server(unittest.TestCase):
    """Starts the real app on a test folder and checks who may read and change it."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        d = Path(cls.tmp.name)
        (d / "st").mkdir()
        (d / "st" / "card.csv").write_text(
            "Transaction Date,Description,Amount,Type\n"
            "01/03/2026,TRADER JOE S,-50.00,Sale\n02/03/2026,TRADER JOE S,-60.00,Sale\n"
            "03/03/2026,QQZ MYSTERY SHOP,-20.00,Sale\n01/20/2026,PAYMENT THANK YOU,100.00,Payment\n")
        cls.proc = subprocess.Popen(
            [sys.executable, str(ROOT / "budget.py"), str(d / "st"), "--learned", str(d / "learned.json"),
             "--port", "8899", "--no-browser"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        line = cls.proc.stdout.readline()
        cls.url = re.search(r"(http://\S+)", line).group(1)
        cls.base = cls.url.split("?")[0]
        cls.token = cls.url.split("t=")[1]
        cls.dir = d

    @classmethod
    def tearDownClass(cls):
        cls.proc.terminate()
        cls.proc.wait(5)
        cls.proc.stdout.close()
        cls.tmp.cleanup()

    def get(self, url, opener=None):
        try:
            r = (opener or urllib.request.build_opener()).open(url, timeout=10)
            return r.status, r.read().decode()
        except urllib.error.HTTPError as e:
            return e.code, e.read().decode()

    def post(self, path, body, opener, token=None):
        req = urllib.request.Request(self.base.rstrip("/") + path, data=json.dumps(body).encode(), method="POST",
                                     headers={"Content-Type": "application/json", "X-Token": token or self.token})
        try:
            r = opener.open(req, timeout=10)
            return r.status, json.loads(r.read())
        except urllib.error.HTTPError as e:
            return e.code, json.loads(e.read() or b"{}")

    def test_access_and_question_flow(self):
        status, body = self.get(self.base)
        self.assertEqual(status, 403)  # no key: locked
        self.assertIn("Open the link from the terminal", body)
        jar = http.cookiejar.CookieJar()
        op = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(jar))
        status, body = self.get(self.url, op)
        self.assertEqual(status, 200)
        self.assertIn("QQZ MYSTERY SHOP", body)  # the one description no rule can place is asked first
        self.assertEqual(self.post("/api/answer", {"key": "QQZ MYSTERY SHOP", "category": "Hobbies"}, op,
                                   token="wrong")[0], 403)
        no_cookie = urllib.request.build_opener()
        self.assertEqual(self.post("/api/answer", {"key": "QQZ MYSTERY SHOP", "category": "Hobbies"}, no_cookie)[0], 403)
        self.assertEqual(self.post("/api/answer", {"key": "QQZ MYSTERY SHOP", "category": "Hobbies"}, op)[0], 200)
        status, body = self.get(self.base, op)
        self.assertIn("Spending summary", body)  # all answered: the report
        self.assertEqual(self.post("/api/category", {"name": "Groceries", "new_name": "Groceries",
                                                     "group": "Essential", "budget": "80"}, op)[0], 200)
        saved = json.loads((self.dir / "learned.json").read_text())
        self.assertEqual(saved["descriptions"], {"QQZ MYSTERY SHOP": "Hobbies"})
        self.assertEqual(saved["categories"]["Groceries"]["budget"], 80.0)
        status, body = self.get(self.base, op)
        self.assertIn("Budget: Feb 2026", body)


if __name__ == "__main__":
    unittest.main()
