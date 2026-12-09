#!/usr/bin/env python3
"""
budget.py - Local credit card spending summary.

Runs entirely on this computer. Uses only the Python standard library
(plus pdfplumber or pypdf, if installed, for PDF statements). It makes no
network connections, and the HTML report it writes blocks all outside requests.

Supported inputs (put them in one folder; subfolders are scanned too):
  .csv          exports from the card issuer's website (most reliable)
  .ofx / .qfx   Quicken / Money exports
  .pdf          text-based statements (best effort; needs pdfplumber or pypdf)

Quick start:
  python3 budget.py
  Opens the app in your browser (served only to this computer; keep the
  terminal window open while using it, Ctrl+C quits). Everything happens there:
    1. Choose a statements folder (recent folders are remembered).
    2. Answer a question for each description no rule can place. Each answer
       applies to every transaction with that description, now and later.
    3. Read the report. Click any category to change it, and add or remove
       rules under "Rules". Changes save immediately.
  python3 budget.py ~/Documents/Statements    opens the app on that folder
  python3 budget.py ~/Documents/Statements --static
    no app: only writes the report files (stops if a description still needs
    a category)

Outputs (default folder: <statements folder>/budget_report/):
  report.html               the summary; open it in any browser
  transactions.csv          every transaction with its category
  review.csv                transactions that need a human decision
  monthly_by_category.csv   month x category totals

Several statement folders:
  Each folder gets its own report folder, so running on another folder never
  touches an earlier report. budget.py refuses to write into a folder that
  holds another folder's report (or unrelated files), and never reads any
  report folder back in as statements. Re-running the SAME folder replaces that
  folder's report with an up-to-date one. Categories and rules are shared by
  all folders (learned_categories.json).

Fixing categories:
  A. Edit the "category" column in transactions.csv (type EXCLUDE to drop a
     row), save it somewhere outside the report folder, then re-run with
       --overrides path/to/your_edited_transactions.csv
  B. Or write merchant rules once:
       python3 budget.py --init-rules my_rules.json   (then edit it)
       python3 budget.py ~/Documents/Statements --rules my_rules.json

Your choices:
  Answers, category changes and rules from the app are saved to
  learned_categories.json (next to budget.py; change it with --learned).
  Recent folders are remembered in budget_settings.json.
"""

import argparse
import csv
import datetime as dt
import hashlib
import html
import io
import json
import math
import re
import secrets
import statistics
import sys
import threading
import webbrowser
from collections import Counter, defaultdict
from pathlib import Path

VERSION = "1.0"
OUTPUT_DIR_NAME = "budget_report"
REPORT_MARKER = ".budget_report.json"  # written into every report folder: which statements folder it belongs to
LEARNED_FILE_NAME = "learned_categories.json"
NON_SPEND_CATS = {"Uncategorized", "Card payment", "Excluded", "Balance transfer"}

# ---------------------------------------------------------------------------
# Patterns
# ---------------------------------------------------------------------------
PAYMENT_RE = re.compile(
    r"\b(PAYMENT|PAYMNT|PYMT|AUTOPAY|AUTO-PAY|AUTO PAY|THANK YOU|E-PAYMENT|EPAYMENT|"
    r"ONLINE TRANSFER|MOBILE PMT|ACH PMT|ONLINE PMT)\b", re.I)
RETURNED_PAYMENT_RE = re.compile(r"RETURNED PAYMENT|PAYMENT RETURNED|PAYMENT REVERSAL|REVERSED PAYMENT", re.I)
BALANCE_TRANSFER_RE = re.compile(r"BALANCE TRANSFER|BAL TRANSFER|BALANCE XFER", re.I)
FEE_RE = re.compile(
    r"INTEREST CHARGE|INTEREST CHARGED|PURCHASE INTEREST|INTEREST ON PURCHASES|"
    r"CASH ADVANCE INTEREST|FINANCE CHARGE|LATE FEE|LATE PAYMENT FEE|ANNUAL FEE|"
    r"ANNUAL MEMBERSHIP FEE|\bCARD FEE\b|FOREIGN TRANSACTION FEE|FOREIGN TRANS FEE|FOREIGN TX FEE|"
    r"INTL TRANSACTION FEE|INTERNATIONAL TRANSACTION FEE|CASH ADVANCE FEE|"
    r"BALANCE TRANSFER FEE|RETURNED PAYMENT FEE|RETURN PAYMENT FEE|OVER ?LIMIT FEE|"
    r"MINIMUM INTEREST|^INTEREST\b|\bPLAN FEE\b|\bPURCH INTEREST\b", re.I)
REVIEW_RE = re.compile(
    r"AMAZON|\bAMZN|COSTCO|TARGET|WALMART|WAL-MART|SAMS ?CLUB|PAYPAL|VENMO|ZELLE|"
    r"CASH ?APP|SQUARE CASH|\bAPPLE CASH|CASH ADVANCE|\bATM\b", re.I)
MIXED_CATS = {"Shopping", "Transfers & P2P", "Cash & ATM"}

BUILTIN_RULES_SRC = [
    ("Rewards & Credits", r"CASH ?BACK|REWARDS? (REDEMPTION|CREDIT)|STATEMENT CREDIT|AMEX OFFER|\bOFFER CREDIT"),
    ("Transfers & P2P", r"\bVENMO\b|\bZELLE\b|CASH ?APP|SQUARE CASH|PAYPAL \*?INST XFER|\bAPPLE CASH"),
    ("Subscriptions & Streaming",
     r"NETFLIX|SPOTIFY|\bHULU\b|DISNEY ?(\+|PLUS)|\bHBO\b|\bMAX\.COM|YOUTUBE|APPLE\.COM/BILL|APPLE COM BILL|"
     r"ITUNES|PARAMOUNT|PEACOCK|AUDIBLE|KINDLE|PATREON|SUBSTACK|NYTIMES|NY TIMES|\bWSJ\b|WASHPOST|DROPBOX|"
     r"ADOBE|MICROSOFT|\bMSFT\b|ICLOUD|GOOGLE \*?(ONE|STORAGE|PLAY)\b|OPENAI|CHATGPT|ANTHROPIC|CLAUDE\.AI|"
     r"AMAZON PRIME|AMZN PRIME|PRIME VIDEO|SIRIUS ?XM|\bPANDORA\b|DUOLINGO|HEADSPACE|\bCALM\.COM"),
    ("Groceries",
     r"SAFEWAY|TRADER JOE|WHOLE ?FOODS|WHOLEFDS|KROGER|RALPHS|\bVONS\b|ALBERTSONS|PUBLIX|\bALDI\b|SPROUTS|"
     r"\bH-E-B\b|\bHEB\b|WEGMANS|FOOD LION|GIANT EAGLE|GIANT FOOD|STOP & SHOP|MEIJER|WINCO|FOOD 4 LESS|"
     r"FOODMAXX|LUCKY STORES?|RALEY|SMART & FINAL|SMART AND FINAL|INSTACART|GROCERY|GROCERIES|SUPERMARKET|"
     r"AMAZON FRESH|FRESH MARKET|HARRIS TEETER|SHOPRITE|HY-VEE|FRY'?S FOOD|KING SOOPERS|SAVE MART|"
     r"STATER BROS|99 RANCH|H MART|MARKET BASKET|PIGGLY"),
    ("Dining",
     r"RESTAURANT|\bCAFE\b|CAFFE|COFFEE|STARBUCKS|PEET'?S|DUNKIN|MCDONALD|CHIPOTLE|\bTACO|PIZZA|BURGER|"
     r"SUSHI|\bGRILL|KITCHEN|BISTRO|DOORDASH|GRUBHUB|UBER\s*\*?\s*EATS|POSTMATES|CAVIAR|SEAMLESS|"
     r"CHICK-FIL-A|CHICKFILA|\bSUBWAY\b|PANERA|SWEETGREEN|IN-N-OUT|WENDY|BAKERY|\bTST\s?\*|\bDINER\b|"
     r"BREWING|BREWERY|TAQUERIA|RAMEN|\bTHAI\b|\bPHO\b|NOODLE|\bDELI\b|\bBBQ\b|STEAKHOUSE|\bTAVERN|"
     r"\bPUB\b|WINGSTOP|POPEYES|\bKFC\b|DOMINO|PANDA EXPRESS|SHAKE SHACK|FIVE GUYS|JAMBA|BOBA|\bTEA\b|"
     r"DONUT|BAGEL|CREAMERY|GELATO|ICE CREAM|\bEATS\b|\bBAR\b|POKE"),
    ("Utilities & Phone",
     r"PG&E|\bPGE\b|EDISON|CON ?ED\b|COMCAST|XFINITY|\bAT&T\b|\bATT\*|VERIZON|T-MOBILE|TMOBILE|SPECTRUM|"
     r"\bCOX\b|\bWATER\b|ELECTRIC|UTILIT|SONIC\.NET|GOOGLE \*?FI\b|MINT MOBILE|METROPCS|CRICKET WIRELESS|"
     r"\bVISIBLE\b|DUKE ENERGY|\bENERGY\b|\bPOWER\b|WASTE MGMT|WASTE MANAGEMENT|RECOLOGY|\bGAS CO\b|"
     r"NATIONAL GRID|SOCALGAS|PAYMENTUS|FRONTIER COMM"),
    ("Transport",
     r"\bUBER\b|\bLYFT\b|\bSHELL\b|CHEVRON|EXXON|\bMOBIL\b|\bARCO\b|\bVALERO\b|SUNOCO|CIRCLE K|\bGAS\b|"
     r"\bFUEL|PHILLIPS 66|\bCONOCO|SPEEDWAY|QUIKTRIP|\bWAWA\b|SHEETZ|COSTCO GAS|PARKING|PARKMOBILE|"
     r"SPOTHERO|\bTOLL|FASTRAK|E-?ZPASS|CLIPPER|\bBART\b|\bMTA\b|TRANSIT|CALTRAIN|AMTRAK|\bDMV\b|CAR WASH|"
     r"JIFFY LUBE|AUTOZONE|O'?REILLY AUTO|PEP BOYS|SUPERCHARGER|CHARGEPOINT|\bEVGO\b|ELECTRIFY AMERICA|"
     r"\bLIME\b|CITI ?BIKE|BAY WHEELS"),
    ("Travel",
     r"AIRLINE|AIRWAYS|UNITED AIR|DELTA AIR|AMERICAN AIR|\bAA\.COM|SOUTHWES|ALASKA AIR|JETBLUE|SPIRIT AIR|"
     r"FRONTIER AIR|HOTEL|MARRIOTT|HILTON|HYATT|\bIHG\b|AIRBNB|\bVRBO\b|EXPEDIA|BOOKING\.COM|HOTELS\.COM|"
     r"PRICELINE|HERTZ|\bAVIS\b|ENTERPRISE RENT|NATIONAL CAR|BUDGET RENT|\bTSA\b|CLEAR ?ME|\bRESORT|"
     r"\bINN\b|\bMOTEL"),
    ("Health",
     r"\bCVS\b|WALGREENS|RITE AID|PHARMACY|MEDICAL|DENTAL|DENTIST|ORTHODONT|CLINIC|HOSPITAL|\bDOCTOR|"
     r"\bMD\b|OPTOMETR|\bVISION\b|LABCORP|QUEST DIAG|KAISER|URGENT CARE|THERAP|CHIROPRACT|DERMATOLOG"),
    ("Fitness",
     r"\bGYM\b|FITNESS|EQUINOX|24 HOUR|\bYOGA|PELOTON|CLASSPASS|CROSSFIT|ORANGETHEORY|SOULCYCLE|\bCLIMB|"
     r"BOULDER|\bPILATES|\bBARRE\b|STRAVA"),
    ("Pets", r"PETCO|PETSMART|CHEWY|\bVET\b|VETERINAR|ANIMAL HOSP|\bROVER\b|\bWAG\b|BANFIELD"),
    ("Home",
     r"HOME DEPOT|LOWE'?S|\bIKEA\b|WAYFAIR|BED BATH|CRATE|POTTERY BARN|WILLIAMS[- ]SONOMA|ACE HARDWARE|"
     r"TRUE VALUE|HARDWARE|TASKRABBIT|\bANGI\b|THUMBTACK|CONTAINER STORE|\bRENT\b|PROPERTY MGMT|\bHOA\b"),
    ("Insurance",
     r"GEICO|STATE FARM|PROGRESSIVE|ALLSTATE|LEMONADE|INSURANCE|\bUSAA\b|LIBERTY MUTUAL|FARMERS INS|NATIONWIDE"),
    ("Personal Care", r"SALON|BARBER|\bSPA\b|\bNAIL|\bHAIR|SEPHORA|ULTA|\bLASH|\bWAX\b|MASSAGE|BEAUTY"),
    ("Education", r"TUITION|UNIVERSITY|COLLEGE|COURSERA|UDEMY|\bSCHOOL|MASTERCLASS|SKILLSHARE|BOOKSTORE|CHEGG"),
    ("Charity & Gifts", r"DONAT|CHARITY|GOFUNDME|RED CROSS|UNICEF|FOUNDATION|\bNPR\b|WIKIMEDIA|\bGIFT"),
    ("Entertainment",
     r"TICKETMASTER|STUBHUB|SEATGEEK|LIVE NATION|\bAMC\b|REGAL|CINEMA|THEATER|THEATRE|STEAMGAMES|"
     r"STEAM ?(GAMES|PURCHASE|POWERED)|PLAYSTATION|\bPSN\b|XBOX|NINTENDO|EVENTBRITE|MUSEUM|BOWLING|"
     r"BOWLERO|\bGOLF|\bZOO\b|CONCERT|FANDANGO|ARCADE|KARAOKE"),
    ("Shopping",
     r"AMAZON|\bAMZN|TARGET|WALMART|WAL-MART|COSTCO|SAMS ?CLUB|BEST ?BUY|APPLE STORE|\bAPPLE\.COM\b|\bETSY|"
     r"\bEBAY|NORDSTROM|MACY|TJ ?MAXX|MARSHALLS|\bROSS\b|OLD NAVY|\bGAP\b|UNIQLO|\bZARA\b|\bH&M\b|\bNIKE\b|"
     r"ADIDAS|LULULEMON|\bREI\b|DICK'?S SPORTING|BARNES|\bKOHL|DOLLAR TREE|DOLLAR GENERAL|FIVE BELOW|"
     r"MICHAELS|JOANN|HOBBY LOBBY|\bSHEIN|\bTEMU|ALIEXPRESS|SHOPIFY|OFFICE DEPOT|STAPLES|\bUSPS\b|\bUPS\b|FEDEX"),
    ("Cash & ATM", r"CASH ADVANCE|\bATM\b"),
]
BUILTIN_RULES = [(c, re.compile(p, re.I)) for c, p in BUILTIN_RULES_SRC]

# Issuer-supplied category text (Chase, Amex, Discover, Capital One, ...) -> our category
ISSUER_MAP = [
    (r"grocer|supermarket", "Groceries"),
    (r"restaurant|dining|food ?& ?drink|food and drink|fast food", "Dining"),
    (r"airfare|airline|lodging|hotel|car rental|travel", "Travel"),
    (r"gas|fuel|automotive|transportation|parking|taxi", "Transport"),
    (r"phone|cable|internet|utilit|bills", "Utilities & Phone"),
    (r"health|medical|pharmac|drug", "Health"),
    (r"insurance", "Insurance"),
    (r"education", "Education"),
    (r"donation|gift|charit", "Charity & Gifts"),
    (r"entertainment|recreation", "Entertainment"),
    (r"home|furnish|hardware", "Home"),
    (r"personal", "Personal Care"),
    (r"fee|interest", "Fees & Interest"),
    (r"merchandise|shopping|retail|department|warehouse|clothing", "Shopping"),
]
ISSUER_MAP = [(re.compile(p, re.I), c) for p, c in ISSUER_MAP]

DEFAULT_ESSENTIALS = ["Groceries", "Utilities & Phone", "Insurance", "Health", "Transport", "Education"]
OTHER_GROUP = {"Uncategorized", "Transfers & P2P", "Rewards & Credits", "Fees & Interest", "Cash & ATM"}

MERCHANT_ALIASES = [(re.compile(p, re.I), name) for p, name in [
    (r"AMAZON PRIME|AMZN PRIME|PRIME VIDEO", "AMAZON PRIME"),
    (r"AMAZON FRESH", "AMAZON FRESH"),
    (r"AMZN|AMAZON", "AMAZON"),
    (r"UBER\s*\*?\s*EATS", "UBER EATS"),
    (r"\bUBER\b", "UBER"),
    (r"\bLYFT\b", "LYFT"),
    (r"DOORDASH", "DOORDASH"),
    (r"STARBUCKS", "STARBUCKS"),
    (r"APPLE\.COM/BILL|APPLE COM BILL", "APPLE.COM/BILL"),
    (r"NETFLIX", "NETFLIX"),
    (r"SPOTIFY", "SPOTIFY"),
    (r"COSTCO GAS", "COSTCO GAS"),
    (r"COSTCO", "COSTCO"),
    (r"TRADER JOE", "TRADER JOE'S"),
    (r"WHOLE ?FOODS|WHOLEFDS", "WHOLE FOODS"),
]]
PROCESSOR_PREFIX = re.compile(
    r"^(SQ|SQU|TST|SP|PP|PAYPAL|PY|DD|IC|GOOGLE|CKE|BT|FS|PAR|LS|EB|WPY|ZTL|CLR|PMT|AMZ|GRUBHUB|"
    r"TOAST|SQUARE)\s*\*\s*", re.I)

PURCHASE_TYPES = {"sale", "purchase", "purchases", "debit", "pos", "charge"}

# ---------------------------------------------------------------------------
# Small helpers
# ---------------------------------------------------------------------------
DATE_FORMATS_MDY = ["%m/%d/%Y", "%m/%d/%y", "%Y-%m-%d", "%m-%d-%Y", "%m-%d-%y", "%Y/%m/%d",
                    "%d %b %Y", "%b %d, %Y", "%b %d %Y", "%d-%b-%Y", "%d-%b-%y", "%B %d, %Y", "%Y%m%d"]
DATE_FORMATS_DMY = ["%d/%m/%Y", "%d/%m/%y", "%Y-%m-%d", "%d-%m-%Y", "%d-%m-%y", "%Y/%m/%d",
                    "%d %b %Y", "%b %d, %Y", "%b %d %Y", "%d-%b-%Y", "%d-%b-%y", "%B %d, %Y", "%Y%m%d"]


def parse_date(s, dayfirst=False):
    s = (s or "").strip().strip('"')
    if not s or len(s) > 40:
        return None
    s = s.split("T")[0]
    s = re.sub(r"\s+\d{1,2}:\d{2}(:\d{2})?.*$", "", s)
    if re.fullmatch(r"\d{8}", s) and not s.startswith(("19", "20")):
        return None
    for f in (DATE_FORMATS_DMY if dayfirst else DATE_FORMATS_MDY):
        try:
            d = dt.datetime.strptime(s, f).date()
        except ValueError:
            continue
        if 1990 <= d.year <= 2100:
            return d
    return None


def parse_amount(s):
    if s is None:
        return None
    t = str(s).strip().replace("−", "-").strip('"')
    if not t:
        return None
    neg = False
    up = t.upper()
    if up.endswith("CR"):
        neg, t = True, t[:-2].strip()
    elif up.endswith("DR"):
        t = t[:-2].strip()
    if t.startswith("(") and t.endswith(")"):
        neg, t = (not neg), t[1:-1]
    t = t.replace("$", "").replace(",", "").replace(" ", "")
    if t.startswith("-"):
        neg, t = (not neg), t[1:]
    elif t.endswith("-"):
        neg, t = (not neg), t[:-1]
    if t.startswith("+"):
        t = t[1:]
    if not re.fullmatch(r"\d+(\.\d+)?|\.\d+", t):
        return None
    v = float(t)
    return -v if neg else v


def read_text(path):
    data = Path(path).read_bytes()
    for enc in ("utf-8-sig", "cp1252"):
        try:
            return data.decode(enc)
        except UnicodeDecodeError:
            pass
    return data.decode("latin-1")


def norm_desc(s):
    return " ".join((s or "").upper().split())


def merchant_key(desc):
    raw = norm_desc(desc)
    for rx, name in MERCHANT_ALIASES:
        if rx.search(raw):
            return name
    d = re.split(r"\s{2,}", (desc or "").upper().strip())[0] or raw
    d = PROCESSOR_PREFIX.sub("", d)
    if "*" in d:
        d = d.split("*")[0].strip() or d.replace("*", " ")
    d = re.sub(r"#\s*\d+", " ", d)
    d = re.sub(r"\b\d[\d\-]{2,}\b", " ", d)
    d = re.sub(r"^WWW\.", "", d)
    d = re.sub(r"[^A-Z0-9&'. +\-/]", " ", d)
    words = d.split()
    return " ".join(words[:3]) if words else (raw[:30] or "UNKNOWN")


def ym(d):
    return "%04d-%02d" % (d.year, d.month)


def month_label(m, short=False):
    y, mo = m.split("-")
    return dt.date(int(y), int(mo), 1).strftime("%b %y" if short else "%b %Y")


def pat_match(pat, upper_desc):
    if pat.startswith("re:"):
        try:
            return re.search(pat[3:], upper_desc, re.I) is not None
        except re.error:
            return False
    return pat.upper() in upper_desc


# ---------------------------------------------------------------------------
# Readers
# ---------------------------------------------------------------------------
ALIASES = {
    "date": ["transaction date", "trans. date", "trans date", "transaction_date", "date of transaction",
             "date", "posted date", "post date", "posting date", "posted_date", "date posted"],
    "desc": ["description", "merchant", "merchant name", "payee", "name", "transaction description",
             "details", "original description", "merchant_name", "narrative", "memo"],
    "amount": ["amount", "transaction amount", "amount (usd)", "amount usd", "billing amount", "charge amount"],
    "debit": ["debit", "debits", "withdrawal", "withdrawals", "charges", "charge", "debit amount"],
    "credit": ["credit", "credits", "deposit", "deposits", "payments", "payment", "credit amount"],
    "category": ["category", "transaction category", "merchant category"],
    "type": ["type", "transaction type", "trans type"],
}


def norm_header(h):
    return re.sub(r"\s+", " ", (h or "").strip().strip('"').lower())


def map_columns(headers):
    h = [norm_header(x) for x in headers]
    cols, used = {}, set()
    for role in ("date", "amount", "debit", "credit", "desc", "category", "type"):
        for alias in ALIASES[role]:
            if alias in h and h.index(alias) not in used:
                cols[role] = h.index(alias)
                used.add(cols[role])
                break
    fallbacks = [("desc", ("description", "merchant", "payee")), ("date", ("date",)), ("amount", ("amount",))]
    for role, words in fallbacks:
        if role in cols or (role == "amount" and ("debit" in cols or "credit" in cols)):
            continue
        for i, x in enumerate(h):
            if i not in used and any(w in x for w in words):
                cols[role] = i
                used.add(i)
                break
    ok = "date" in cols and "desc" in cols and ("amount" in cols or "debit" in cols or "credit" in cols)
    return cols if ok else None


def infer_columns(rows, dayfirst):
    sample = [r for r in rows[:60] if any(c.strip() for c in r)]
    if not sample:
        return None
    ncol = max(len(r) for r in sample)

    def vals(i):
        return [r[i] for r in sample if i < len(r) and r[i].strip()]

    def frac(i, fn):
        v = vals(i)
        return (sum(1 for x in v if fn(x) is not None) / len(v)) if v else 0.0

    date_scores = [frac(i, lambda v: parse_date(v, dayfirst)) for i in range(ncol)]
    di = max(range(ncol), key=lambda i: date_scores[i])
    if date_scores[di] < 0.8:
        return None
    amt = [i for i in range(ncol) if i != di and frac(i, parse_amount) >= 0.8]
    if not amt:
        return None
    ai = max(amt, key=lambda i: sum(1 for x in vals(i) if (parse_amount(x) or 0) != 0))
    text = [i for i in range(ncol) if i not in (di, ai) and vals(i)]
    if not text:
        return None
    desc = max(text, key=lambda i: sum(len(x) for x in vals(i) if parse_amount(x) is None) / max(1, len(vals(i))))
    return {"date": di, "amount": ai, "desc": desc}


def read_csv_file(path, dayfirst):
    text = read_text(path)
    try:
        dialect = csv.Sniffer().sniff(text[:4096], delimiters=",;\t|")
    except csv.Error:
        dialect = csv.excel
    rows = list(csv.reader(io.StringIO(text), dialect))
    header_idx, cols = -1, None
    for i in range(min(25, len(rows))):
        cols = map_columns(rows[i])
        if cols:
            header_idx = i
            break
    if not cols:
        cols = infer_columns(rows, dayfirst)
        if not cols:
            return [], "skipped: could not find date / description / amount columns", None
    recs = []
    single = "amount" in cols
    for r in rows[header_idx + 1:]:
        if not r or not any(c.strip() for c in r):
            continue

        def get(role):
            i = cols.get(role)
            return r[i].strip() if i is not None and i < len(r) else ""

        d = parse_date(get("date"), dayfirst)
        if not d:
            continue
        if single:
            a = parse_amount(get("amount"))
            if a is None:
                continue
        else:
            deb = parse_amount(get("debit")) or 0.0
            cre = parse_amount(get("credit")) or 0.0
            if not deb and not cre:
                continue
            a = abs(deb) - abs(cre)
        recs.append({"date": d, "desc": get("desc"), "raw": a,
                     "issuer_cat": get("category"), "ttype": get("type")})
    names = []
    if header_idx >= 0:
        names = [rows[header_idx][cols[k]].strip() for k in ("date", "desc", "amount", "debit", "credit") if k in cols]
    colnote = ("columns: " + " / ".join(names)) if names else "no header row; columns inferred from content"
    return recs, colnote, ("single" if single else "split")


def read_ofx_file(path):
    text = read_text(path)
    recs = []
    for block in re.split(r"<STMTTRN>", text, flags=re.I)[1:]:
        block = re.split(r"</STMTTRN>", block, flags=re.I)[0]

        def tag(n):
            m = re.search(r"<%s>\s*([^<\r\n]*)" % n, block, re.I)
            return m.group(1).strip() if m else ""

        ds = (tag("DTPOSTED") or tag("DTUSER"))[:8]
        try:
            d = dt.datetime.strptime(ds, "%Y%m%d").date()
        except ValueError:
            continue
        a = parse_amount(tag("TRNAMT"))
        if a is None:
            continue
        desc = html.unescape(tag("NAME") or tag("MEMO"))
        recs.append({"date": d, "desc": desc, "raw": a, "issuer_cat": "", "ttype": tag("TRNTYPE")})
    return recs


PDF_TXN_RE = re.compile(
    r"^\s*(\d{1,2}/\d{1,2}(?:/\d{2,4})?)\s+(?:(\d{1,2}/\d{1,2}(?:/\d{2,4})?)\s+)?(.*?\S)\s+"
    r"(\(?-?\$?\s?[\d,]*\.\d{2}\)?(?:\s?CR)?)\s*$", re.I)
CREDIT_SECTION_RE = re.compile(r"\bPAYMENTS?\b.*\bCREDITS?\b|^CREDITS?\b|\bOTHER CREDITS\b", re.I)
CHARGE_SECTION_RE = re.compile(
    r"^PURCHASES?\b|\bPURCHASES?\b.*\b(ADJUSTMENTS|AND|&)\b|^TRANSACTIONS\b|NEW CHARGES|^FEES\b|FEES CHARGED|"
    r"INTEREST CHARGED|^CHARGES\b|STANDARD PURCHASES|^CASH ADVANCES?\b|^BALANCE TRANSFERS?\b", re.I)
PDF_SUMMARY_RES = {  # account-summary lines (Chase layout) used to cross-check what was read
    "purchases": re.compile(r"^Purchases\s+\+?\$([\d,]+\.\d{2})\s*$", re.I | re.M),
    "credits": re.compile(r"^Payments?,? (?:and )?(?:Other )?Credits\s+-?\$([\d,]+\.\d{2})\s*$", re.I | re.M),
    "fees": re.compile(r"^Fees Charged\s+\+?\$([\d,]+\.\d{2})\s*$", re.I | re.M),
    "interest": re.compile(r"^Interest Charged\s+\+?\$([\d,]+\.\d{2})\s*$", re.I | re.M),
}
PDF_SKIP_RE = re.compile(r"^(PREVIOUS|NEW|OPENING|CLOSING) BALANCE|^TOTAL\b|^BALANCE\b", re.I)


def find_closing_date(text, dayfirst=False):
    for m in re.finditer(r"(closing date|statement closing|period ending|statement date|billing period|"
                         r"statement period|opening/closing date)", text, re.I):
        window = text[m.end(): m.end() + 80].split("\n")[0]
        ds = [parse_date(x, dayfirst) for x in re.findall(r"\d{1,2}/\d{1,2}/\d{2,4}", window)]
        ds = [d for d in ds if d]
        if ds:
            return max(ds)
    ds = [parse_date(x, dayfirst) for x in re.findall(r"\b\d{1,2}/\d{1,2}/\d{2,4}\b", text)]
    ds = [d for d in ds if d]
    return max(ds) if ds else None


def parse_statement_text(text, fallback_date, dayfirst=False):
    closing = find_closing_date(text, dayfirst) or fallback_date
    recs, credit_section = [], False
    for line in text.splitlines():
        s = line.strip()
        m = PDF_TXN_RE.match(s)
        if not m:
            if CREDIT_SECTION_RE.search(s):
                credit_section = True
            elif CHARGE_SECTION_RE.search(s):
                credit_section = False
            continue
        dstr, desc, amt = m.group(1), m.group(3), m.group(4)
        if PDF_SKIP_RE.search(desc):
            continue
        if dstr.count("/") == 2:
            d = parse_date(dstr, dayfirst)
        else:
            a_, b_ = (int(x) for x in dstr.split("/"))
            mo, da = (b_, a_) if dayfirst else (a_, b_)
            y = closing.year if mo <= closing.month else closing.year - 1
            try:
                d = dt.date(y, mo, da)
            except ValueError:
                d = None
        a = parse_amount(amt)
        if d is None or a is None:
            continue
        if credit_section and a > 0:
            a = -a
        recs.append({"date": d, "desc": desc, "raw": a, "issuer_cat": "", "ttype": ""})
    return recs, closing


def read_pdf_file(path, dayfirst):
    text = None
    try:
        import pdfplumber  # optional
        with pdfplumber.open(str(path)) as pdf:
            text = "\n".join((pg.extract_text() or "") for pg in pdf.pages)
    except ImportError:
        try:
            from pypdf import PdfReader  # optional
            text = "\n".join((pg.extract_text() or "") for pg in PdfReader(str(path)).pages)
        except ImportError:
            return [], ("skipped: PDF support needs one extra package. Run  python3 -m pip install pdfplumber  "
                        "or download CSV exports instead"), None
        except Exception as e:  # noqa: BLE001
            return [], "skipped: could not read PDF (%s)" % e, None
    except Exception as e:  # noqa: BLE001
        return [], "skipped: could not read PDF (%s)" % e, None
    if not text or not text.strip():
        return [], "skipped: no text in this PDF (probably a scanned image); download a CSV export instead", None
    fallback = dt.date.fromtimestamp(Path(path).stat().st_mtime)
    recs, closing = parse_statement_text(text, fallback, dayfirst)
    note = "PDF (best effort), statement closing %s" % closing.isoformat()
    if not recs:
        return recs, "skipped: no transaction lines recognized in this PDF; download a CSV export instead", None
    return recs, note + pdf_summary_check(text, recs), closing


def pdf_summary_check(text, recs):
    """Compare what was read with the statement's own summary totals. Returns a note fragment."""
    stated = {}
    for k, rx in PDF_SUMMARY_RES.items():
        m = rx.search(text)
        if m:
            stated[k] = parse_amount(m.group(1))
    parsed = {
        "purchases": sum(r["raw"] for r in recs if r["raw"] > 0 and not FEE_RE.search(r["desc"])),
        "credits": -sum(r["raw"] for r in recs if r["raw"] < 0),
        "fees and interest": sum(r["raw"] for r in recs if r["raw"] > 0 and FEE_RE.search(r["desc"])),
    }
    if "fees" in stated or "interest" in stated:
        stated["fees and interest"] = stated.pop("fees", 0.0) + stated.pop("interest", 0.0)
    ok, bad = [], []
    for k in ("purchases", "credits", "fees and interest"):
        if k not in stated:
            continue
        if abs(round(parsed[k], 2) - stated[k]) <= 0.01:
            ok.append(k)
        else:
            bad.append("%s read as %s but the statement says %s" % (k, money(parsed[k]), money(stated[k])))
    out = ""
    if ok:
        out += "; totals match the statement summary (%s)" % ", ".join(ok)
    if bad:
        out += "; WARNING %s: check this file" % "; ".join(bad)
    return out


def detect_purchase_sign(recs):
    typed = [r["raw"] for r in recs if r["ttype"].strip().lower() in PURCHASE_TYPES and r["raw"]]
    if typed:
        pos = sum(1 for a in typed if a > 0)
        return (1 if pos >= len(typed) / 2 else -1), "detected from the Type column"
    pays = [r["raw"] for r in recs if r["raw"] and (PAYMENT_RE.search(r["desc"]) or
                                                    r["ttype"].strip().lower() == "payment")]
    if pays:
        pos = sum(1 for a in pays if a > 0)
        return (-1 if pos >= len(pays) / 2 else 1), "detected from card-payment rows"
    nz = [r["raw"] for r in recs if r["raw"]]
    if not nz:
        return 1, "no amounts"
    pos = sum(1 for a in nz if a > 0)
    return (1 if pos >= len(nz) / 2 else -1), "guessed from most rows (no payment rows found: check this file)"


# ---------------------------------------------------------------------------
# Classification
# ---------------------------------------------------------------------------
def map_issuer(cat):
    if not cat:
        return None
    for rx, c in ISSUER_MAP:
        if rx.search(cat):
            return c
    return None


def kind_for(a):
    return "charge" if a >= 0 else "refund"


def learn_key(desc):
    """Description with digits removed, so store numbers and reference codes don't split one merchant."""
    return " ".join(re.sub(r"\d+", " ", norm_desc(desc)).split())


def classify(t, user_rules, excludes, learned=None):
    """Precedence: exclude list, card payments, your choice for the description, rules, then built-in guesses.
    t["why"] records which step decided, and t["rule"] the matching rule text."""
    D = norm_desc(t["desc"])
    a = t["amount"]
    tt = t["ttype"].strip().lower()
    t["review"], t["rule"] = "", None

    def done(kind, cat, review="", why="built-in category"):
        t["kind"], t["category"], t["review"], t["why"] = kind, cat, review, why
        return t

    for p in excludes:
        if pat_match(p, D):
            return done("excluded", "Excluded", why="exclude list in the rules file")
    if a < 0 and (PAYMENT_RE.search(D) or tt == "payment"):
        return done("payment", "Card payment", why="card payment")
    if RETURNED_PAYMENT_RE.search(D) and not FEE_RE.search(D):
        # a bounced payment added back to the balance: not spending
        return done("payment", "Card payment", why="returned card payment")
    if BALANCE_TRANSFER_RE.search(D) and not FEE_RE.search(D):
        return done("excluded", "Balance transfer", why="balance transfer")
    cat = (learned or {}).get(learn_key(t["desc"]))
    if cat:
        set_category(t, cat)
        t["why"] = "your choice for this description"
        return t
    for p, cat in user_rules:
        if pat_match(p, D):
            set_category(t, cat)
            t["why"], t["rule"] = "rule “%s”" % p, p
            return t
    if FEE_RE.search(D) or tt in ("fee", "fees", "interest"):
        return done("fee", "Fees & Interest")
    for cat, rx in BUILTIN_RULES:
        if rx.search(D):
            review = "Mixed-purpose merchant: confirm the category" if (cat in MIXED_CATS and REVIEW_RE.search(D)) else ""
            return done(kind_for(a), cat, review)
    ic = map_issuer(t["issuer_cat"])
    if ic:
        return done("fee" if ic == "Fees & Interest" else kind_for(a), ic, why="card issuer's category")
    note = "No category matched"
    if a > 0 and PAYMENT_RE.search(D):
        note += " (description mentions a payment, but the amount is a charge)"
    return done(kind_for(a), "Uncategorized", note, why="nothing matched")


# ---------------------------------------------------------------------------
# Pipeline
# ---------------------------------------------------------------------------
def is_report_dir(d):
    return d.name == OUTPUT_DIR_NAME or (d / REPORT_MARKER).is_file()


def collect_files(folder, out_dir):
    files, skipped = [], []
    out_res = out_dir.resolve()
    report_dirs = {}
    for p in sorted(folder.rglob("*")):
        if not p.is_file():
            continue
        rel_parts = p.relative_to(folder).parts
        if any(part.startswith(".") for part in rel_parts) or p.name.startswith("~$"):
            continue
        try:
            rp = p.resolve()
            if rp == out_res or out_res in rp.parents:
                continue
        except OSError:
            continue
        # Never read a report folder (this run's or any earlier run's) back in as statements.
        parents = [folder.joinpath(*rel_parts[:i]) for i in range(1, len(rel_parts))]
        if any(report_dirs.setdefault(d, is_report_dir(d)) for d in parents):
            continue
        ext = p.suffix.lower()
        if ext in (".csv", ".ofx", ".qfx", ".pdf"):
            files.append(p)
        elif ext in (".xlsx", ".xls", ".numbers"):
            skipped.append((p, "spreadsheet file: export it as CSV and re-run"))
    return files, skipped


def load_all(files, folder, args):
    per_file, file_notes = [], []
    for p in files:
        rel = str(p.relative_to(folder))
        ext = p.suffix.lower()
        closing = None
        try:
            if ext == ".csv":
                recs, note, mode = read_csv_file(p, args.dayfirst)
                fmt = "CSV"
            elif ext in (".ofx", ".qfx"):
                recs, note, mode = read_ofx_file(p), "", "single"
                fmt = "OFX"
            else:
                recs, note, closing = read_pdf_file(p, args.dayfirst)
                mode, fmt = "pdf", "PDF"
        except Exception as e:  # noqa: BLE001
            file_notes.append({"file": rel, "format": ext, "rows": 0, "note": "skipped: error reading (%s)" % e,
                               "first": None, "last": None})
            continue
        if not recs:
            file_notes.append({"file": rel, "format": fmt, "rows": 0, "first": None, "last": None,
                               "note": note if note.startswith("skipped") else "skipped: no transactions found"})
            continue
        if mode == "single":
            if args.purchases_sign == "auto":
                sign, why = detect_purchase_sign(recs)
            else:
                sign = 1 if args.purchases_sign == "positive" else -1
                why = "set by --purchases-sign"
            sign_note = "purchases were %s (%s)" % ("positive" if sign == 1 else "negative", why)
        elif mode == "split":
            sign, sign_note = 1, "separate debit/credit columns"
        else:
            sign, sign_note = 1, "charges positive, credits section negated"
        for r in recs:
            r["amount"] = round(r["raw"] * sign, 2)
            r["source"] = rel
            r["format"] = fmt
        ds = [r["date"] for r in recs]
        file_notes.append({"file": rel, "format": fmt, "rows": len(recs), "first": min(ds), "last": max(ds),
                           "closing": closing, "note": "; ".join(x for x in (note, sign_note) if x)})
        per_file.append((rel, fmt, recs))
    return per_file, file_notes


def dedupe(per_file):
    kept_max, out, removed = Counter(), [], 0
    for _, _, recs in per_file:
        local = Counter()
        for r in recs:
            k = (r["date"], norm_desc(r["desc"]), round(r["amount"], 2))
            local[k] += 1
            if local[k] <= kept_max[k]:
                removed += 1
                continue
            out.append(r)
        for k, v in local.items():
            kept_max[k] = max(kept_max[k], v)
    return out, removed


def mixed_format_overlap(file_notes):
    warn = []
    pdfs = [f for f in file_notes if f["format"] == "PDF" and f["rows"]]
    others = [f for f in file_notes if f["format"] in ("CSV", "OFX") and f["rows"]]
    for a in pdfs:
        for b in others:
            lo, hi = max(a["first"], b["first"]), min(a["last"], b["last"])
            if (hi - lo).days > 7:
                warn.append("%s and %s cover overlapping dates. If they are the same card, keep only one format, "
                            "or charges may be counted twice." % (a["file"], b["file"]))
    return warn


def assign_ids(txns):
    occ = Counter()
    for t in txns:
        base = "%s|%s|%.2f" % (t["date"].isoformat(), norm_desc(t["desc"]), t["amount"])
        occ[base] += 1
        t["id"] = hashlib.sha1(("%s|%d" % (base, occ[base])).encode()).hexdigest()[:12]


def load_rules(path):
    data = json.loads(Path(path).expanduser().read_text(encoding="utf-8"))
    rules = [(r["match"], r["category"]) for r in data.get("rules", []) if r.get("match") and r.get("category")]
    excludes = [x for x in data.get("exclude", []) if x]
    essentials = data.get("essential_categories") or DEFAULT_ESSENTIALS
    return rules, excludes, set(essentials)


def load_overrides(path):
    m = {}
    with open(Path(path).expanduser(), newline="", encoding="utf-8-sig") as f:
        for row in csv.DictReader(f):
            i = (row.get("id") or "").strip()
            c = (row.get("category") or "").strip()
            auto = (row.get("auto_category") or "").strip()
            if i and c and c != auto:
                m[i] = c
    return m


def set_category(t, c):
    t["review"] = ""
    if c.upper() == "EXCLUDE":
        t["kind"], t["category"] = "excluded", "Excluded"
    elif c == "Fees & Interest":
        t["kind"], t["category"] = "fee", c
    else:
        t["kind"], t["category"] = kind_for(t["amount"]), c


def apply_overrides(txns, overrides, why="overrides file"):
    n = 0
    for t in txns:
        c = overrides.get(t["id"])
        if not c:
            continue
        n += 1
        set_category(t, c)
        t["why"] = why
    return n


GROUPS = ("Essential", "Discretionary", "Other")
BACKUP_KEEP = 14


def load_learned(path):
    """{"descriptions": {key: category}, "transactions": {id: category}, "rules": [[match, category], ...],
    "categories": {name: {"group": ..., "budget": ...}}, "renames": {old name: new name}}"""
    out = {"descriptions": {}, "transactions": {}, "rules": [], "categories": {}, "renames": {}, "treatments": {},
           "reimbursements": {}, "settings": {"hide_refunded": True}}
    if not path.exists():
        return out
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError("expected a JSON object")
    out["descriptions"] = {k: v for k, v in data.get("descriptions", {}).items() if k and v}
    out["transactions"] = {k: v for k, v in data.get("transactions", {}).items() if k and v}
    out["rules"] = [[r["match"], r["category"]] for r in data.get("rules", []) if r.get("match") and r.get("category")]
    for name, s in data.get("categories", {}).items():
        group = s.get("group") if s.get("group") in GROUPS else None
        budget = s.get("budget")
        budget = float(budget) if isinstance(budget, (int, float)) and budget > 0 else None
        if name and (group or budget):
            out["categories"][name] = {"group": group, "budget": budget}
    out["renames"] = {k: v for k, v in data.get("renames", {}).items() if k and v and k != v}
    for k, v in data.get("treatments", {}).items():
        if v.get("type") == "spread" and isinstance(v.get("months"), int) and 2 <= v["months"] <= 120:
            out["treatments"][k] = {"type": "spread", "months": v["months"]}
        elif v.get("type") == "onetime":
            out["treatments"][k] = {"type": "onetime", "fund": str(v.get("fund") or "One-time purchases")[:60]}
    for k, v in data.get("reimbursements", {}).items():
        amt = v.get("amount")
        if k and isinstance(amt, (int, float)) and amt > 0:
            out["reimbursements"][k] = {"amount": round(float(amt), 2), "note": str(v.get("note") or "")[:80]}
    if isinstance(data.get("settings"), dict) and "hide_refunded" in data["settings"]:
        out["settings"]["hide_refunded"] = bool(data["settings"]["hide_refunded"])
    return out


def backup_learned(path):
    """Before the first save of each day, copy the file to <folder>/category_backups/ (newest 14 kept)."""
    if not path.exists():
        return
    bdir = path.parent / "category_backups"
    dest = bdir / ("%s.%s%s" % (path.stem, dt.date.today().isoformat(), path.suffix))
    if dest.exists():
        return
    try:
        bdir.mkdir(exist_ok=True)
        dest.write_bytes(path.read_bytes())
        for old in sorted(bdir.glob("%s.*%s" % (path.stem, path.suffix)))[:-BACKUP_KEEP]:
            old.unlink()
    except OSError:
        pass  # a failed backup must never block saving


def save_learned(path, learned):
    data = {
        "_help": ["Your category choices, rules and budgets from the budget.py app. A copy is kept each day in",
                  "category_backups/ next to this file.",
                  "descriptions: key is the description in capitals with digits removed; applies to every match.",
                  "transactions: key is the id column of transactions.csv; applies to that one transaction.",
                  "rules: 'match' is text found in the description (start with re: for a regular expression).",
                  "categories: group (Essential, Discretionary or Other) and monthly budget per category.",
                  "renames: a category name and the name it is shown as instead.",
                  "treatments: per transaction id, spread over N months, or one-time from a sinking fund.",
                  "reimbursements: per transaction id, money paid back outside the card (amount, note).",
                  "settings: hide_refunded hides purchases that were fully refunded.",
                  "A category can also be EXCLUDE. Delete a line to undo it."],
        "descriptions": dict(sorted(learned["descriptions"].items())),
        "transactions": dict(sorted(learned["transactions"].items())),
        "rules": [{"match": m, "category": c} for m, c in learned["rules"]],
        "categories": {k: {x: y for x, y in v.items() if y is not None}
                       for k, v in sorted(learned["categories"].items())},
        "renames": dict(sorted(learned["renames"].items())),
        "treatments": dict(sorted(learned["treatments"].items())),
        "reimbursements": dict(sorted(learned.get("reimbursements", {}).items())),
        "settings": learned["settings"],
    }
    backup_learned(path)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(json.dumps(data, indent=2), encoding="utf-8")
    tmp.replace(path)


def rename_category(learned, old, new):
    """Rename (or merge into an existing category). Saved choices and rules keep their original names and
    are shown under the new one through learned["renames"], so removing the rename undoes it completely."""
    for k, v in list(learned["renames"].items()):
        if v == old:
            learned["renames"][k] = new
    learned["renames"][old] = new
    learned["renames"].pop(new, None)  # renaming back undoes an earlier rename
    for k, v in list(learned["renames"].items()):
        if k == v:
            del learned["renames"][k]
    s_old = learned["categories"].pop(old, None)
    if s_old and new not in learned["categories"]:
        learned["categories"][new] = s_old


def categorize(txns, user_rules, excludes, learned, file_overrides):
    """(Re)assign every category. Returns how many came from the --overrides file."""
    rules = user_rules + learned["rules"]
    renames = learned["renames"]
    for t in txns:
        t.pop("base_kind", None)  # apply_adjustments' saved kind is stale once the category is recomputed
        classify(t, rules, excludes, learned["descriptions"])
        t["auto_category"] = t["category"]
    n = apply_overrides(txns, file_overrides)
    apply_overrides(txns, learned["transactions"], why="your choice for this transaction")
    for t in txns:
        new = renames.get(t["category"])
        if new and t["kind"] not in ("payment",):
            why = t["why"]
            set_category(t, new)
            t["why"] = why
        t["auto_category"] = renames.get(t["auto_category"], t["auto_category"])
    return n


REFUND_WINDOW_DAYS = 180


def merchant_family(t):
    """First two words of the merchant: matches a refund to its purchase even when store codes differ."""
    return " ".join(t["merchant"].split()[:2])


def match_refunds(txns):
    """Pair each refund with an earlier charge of exactly the same amount from the same merchant.
    Returns {charge id: refund, refund id: charge}."""
    charges = defaultdict(list)
    for t in txns:
        if t["kind"] == "charge" and t["amount"] > 0:
            charges[(merchant_family(t), round(t["amount"], 2))].append(t)
    pairs = {}
    for r in sorted((t for t in txns if t["kind"] == "refund"), key=lambda t: t["date"]):
        cands = [c for c in charges.get((merchant_family(r), round(-r["amount"], 2)), [])
                 if c["id"] not in pairs and c["date"] <= r["date"] and (r["date"] - c["date"]).days <= REFUND_WINDOW_DAYS]
        if cands:
            c = max(cands, key=lambda c: c["date"])  # the most recent purchase before the refund
            pairs[c["id"]], pairs[r["id"]] = r, c
    return pairs


def add_months(d, n):
    y, m = divmod(d.month - 1 + n, 12)
    y, m = d.year + y, m + 1
    days = (dt.date(y + (m == 12), m % 12 + 1, 1) - dt.timedelta(days=1)).day
    return dt.date(y, m, min(d.day, days))


def apply_adjustments(txns, learned):
    """The transactions the report counts: refunded pairs hidden (if set), one-time purchases set aside,
    and spread purchases replaced by monthly shares up to the last statement date."""
    for t in txns:  # safe to run again: undo the previous run's changes first
        if "base_kind" in t:
            t["kind"] = t.pop("base_kind")
        for k in ("pair", "fund", "treat", "counted", "reimbursed", "reimb_note"):
            t.pop(k, None)
    pairs = match_refunds(txns)
    hide = learned["settings"].get("hide_refunded", True)
    for t in txns:
        if t["id"] in pairs:
            t["pair"] = pairs[t["id"]]["id"]
            if hide:
                t["base_kind"], t["kind"] = t["kind"], "refunded"
    real = [t["date"] for t in txns if t["kind"] in ("charge", "refund", "fee")]
    last = max(real) if real else None
    shares = []

    def paid_back(t, kind, **extra):
        """A row for money paid back outside the card, counted in the purchase's month."""
        row = dict(t, id=t["id"] + "~pb", amount=-t["reimbursed"], raw=-t["reimbursed"], kind=kind, reimb_of=t["id"],
                   desc="Paid back separately" + (": " + t["reimb_note"] if t["reimb_note"] else "") + " (" + t["desc"] + ")",
                   review="", **extra)
        for k in ("treat", "base_kind", "counted", "reimbursed", "reimb_note", "pair", "spread_of", "share"):
            row.pop(k, None)
        shares.append(row)

    for t in txns:
        r = learned.get("reimbursements", {}).get(t["id"])
        if r and not t.get("pair") and t["kind"] == "charge" and t["amount"] > 0:
            t["reimbursed"], t["reimb_note"] = round(min(r["amount"], t["amount"]), 2), r.get("note", "")
    for t in txns:
        tr = learned["treatments"].get(t["id"])
        if not tr or t["kind"] not in ("charge",) or t["amount"] <= 0:
            if t.get("reimbursed") and t["kind"] == "charge":
                if t["reimbursed"] >= t["amount"] - 0.005 and hide:
                    t["base_kind"], t["kind"] = t["kind"], "refunded"
                else:
                    paid_back(t, "refund")
            continue
        t["treat"] = tr
        t["base_kind"] = t["kind"]
        if tr["type"] == "onetime":
            t["kind"], t["fund"] = "onetime", tr["fund"]
            if t.get("reimbursed"):
                paid_back(t, "onetime", fund=tr["fund"])
            continue
        n = tr["months"]
        net = round(t["amount"] - t.get("reimbursed", 0.0), 2)
        each = round(net / n, 2)
        t["kind"], t["counted"] = "spread", 0.0
        for i in range(n if net > 0 else 0):
            d = add_months(t["date"], i)
            if last and d > last:
                if d.replace(day=1) > last.replace(day=1):
                    break
                d = last  # the last statement month: count this month's share on the last statement day
            amt = round(net - each * (n - 1), 2) if i == n - 1 else each
            share = dict(t, id="%s~%d" % (t["id"], i + 1), date=d, amount=amt, raw=amt, kind="charge",
                         spread_of=t["id"], share="%d of %d" % (i + 1, n))
            for k in ("treat", "base_kind", "counted", "reimbursed", "reimb_note"):
                share.pop(k, None)
            shares.append(share)
            t["counted"] = round(t["counted"] + amt, 2)
    view = sorted(txns + shares, key=lambda t: (t["date"], norm_desc(t["desc"]), t["amount"]))
    return view


def category_choices(txns, rules, learned):
    cats = {c for c, _ in BUILTIN_RULES_SRC} | {"Fees & Interest"}
    cats |= {c for _, c in rules} | set(learned["descriptions"].values()) | set(learned["transactions"].values())
    cats |= {t["category"] for t in txns} | set(learned["categories"])
    cats = {learned["renames"].get(c, c) for c in cats}
    return sorted((c for c in cats if c not in NON_SPEND_CATS and c.upper() != "EXCLUDE"), key=str.lower)


def group_of(c, essentials, settings):
    s = settings.get(c) or {}
    if s.get("group"):
        return s["group"]
    if c in essentials:
        return "Essential"
    if c in OTHER_GROUP:
        return "Other"
    return "Discretionary"


def clean_category(c):
    c = " ".join(str(c or "").split())
    if not c:
        raise ValueError("Enter a category name.")
    if c.upper() == "EXCLUDE":
        return "EXCLUDE"
    if c in NON_SPEND_CATS or len(c) > 60:
        raise ValueError("Pick a different category name.")
    return c


# ---------------------------------------------------------------------------
# Analysis
# ---------------------------------------------------------------------------
def analyze(txns, income, essentials, settings=None):
    settings = settings or {}
    spend = [t for t in txns if t["kind"] in ("charge", "refund", "fee")]
    if not spend:
        return None
    dates = [t["date"] for t in spend]
    first, last = min(dates), max(dates)
    months = []
    y, m = first.year, first.month
    while (y, m) <= (last.year, last.month):
        months.append("%04d-%02d" % (y, m))
        m += 1
        if m == 13:
            y, m = y + 1, 1
    has = {ym(d) for d in dates}
    missing = [mm for mm in months if mm not in has]
    partial = set()
    if len(months) >= 3:
        if first.day > 5:
            partial.add(months[0])
        if last.day < 25:
            partial.add(months[-1])
    full = [mm for mm in months if mm not in partial and mm not in missing] or [mm for mm in months if mm in has]
    nfull = len(full)

    month_total = defaultdict(float)
    cat_month = defaultdict(lambda: defaultdict(float))
    cat_total = defaultdict(float)
    cat_count = Counter()
    for t in spend:
        k = ym(t["date"])
        month_total[k] += t["amount"]
        cat_month[t["category"]][k] += t["amount"]
        cat_total[t["category"]] += t["amount"]
        cat_count[t["category"]] += 1
    total = sum(cat_total.values())
    avg_month = sum(month_total.get(mm, 0.0) for mm in full) / nfull

    cats = sorted(cat_total, key=lambda c: -cat_total[c])
    last_full = full[-1]
    cat_rows = []
    for c in cats:
        vals = [cat_month[c].get(mm, 0.0) for mm in full]
        avg = sum(vals) / nfull
        med = statistics.median(vals)
        cat_rows.append({
            "category": c, "group": group_of(c, essentials, settings), "total": cat_total[c], "count": cat_count[c],
            "budget": (settings.get(c) or {}).get("budget"), "last": cat_month[c].get(last_full, 0.0),
            "share": cat_total[c] / total if total else 0.0, "avg": avg, "median": med,
            "baseline": (math.ceil(med / 10.0) * 10) if med > 0 else 0,
            "pct_income": (avg / income) if income else None,
        })

    groups = defaultdict(float)
    for r in cat_rows:
        groups[r["group"]] += r["avg"]

    # merchants
    merch = defaultdict(lambda: {"total": 0.0, "count": 0, "cats": Counter()})
    for t in spend:
        if t["kind"] == "fee":
            continue
        mm = merch[t["merchant"]]
        mm["total"] += t["amount"]
        if t["amount"] > 0 and not t.get("spread_of"):
            mm["count"] += 1
        mm["cats"][t["category"]] += 1
    merch_rows = [{"merchant": k, "total": v["total"], "count": v["count"],
                   "category": v["cats"].most_common(1)[0][0]} for k, v in merch.items()]
    top_total = sorted(merch_rows, key=lambda r: -r["total"])[:15]
    top_count = sorted(merch_rows, key=lambda r: (-r["count"], -r["total"]))[:10]

    # recurring
    by_m = defaultdict(list)
    for t in spend:
        if t["kind"] == "charge" and t["amount"] > 0 and not t.get("spread_of"):
            by_m[t["merchant"]].append(t)
    recurring = []
    for mk, lst in by_m.items():
        if len(lst) < 2:
            continue
        lst.sort(key=lambda t: t["date"])
        amts = [t["amount"] for t in lst]
        med = statistics.median(amts)
        cat = Counter(t["category"] for t in lst).most_common(1)[0][0]
        stable = all(abs(a - med) <= max(0.2 * med, 1.0) for a in amts)
        if not stable and cat not in ("Utilities & Phone", "Insurance"):
            continue
        gaps = [(b["date"] - a["date"]).days for a, b in zip(lst, lst[1:])]
        g = statistics.median(gaps)
        need_monthly = min(3, max(2, len(months) - 1))
        if 25 <= g <= 35 and len(lst) >= need_monthly:
            period, label = 30.44, "Monthly"
        elif 6 <= g <= 8 and len(lst) >= 4:
            period, label = 7.0, "Weekly"
        elif 85 <= g <= 95:
            period, label = 91.3, "Quarterly"
        elif 350 <= g <= 380:
            period, label = 365.25, "Annual"
        else:
            continue
        monthly = med * 30.44 / period
        fixed_price = len({round(a, 2) for a in amts}) <= 3
        change = (amts[0], amts[-1]) if fixed_price and amts[-1] > amts[0] * 1.01 + 0.005 else None
        recurring.append({"merchant": mk, "category": cat, "frequency": label, "typical": med,
                          "monthly": monthly, "annual": monthly * 12, "count": len(lst),
                          "last": lst[-1]["date"], "change": change})
    recurring.sort(key=lambda r: -r["monthly"])
    recurring_monthly = sum(r["monthly"] for r in recurring)

    fees = sorted([t for t in spend if t["kind"] == "fee"], key=lambda t: t["date"])
    refunds_total = sum(t["amount"] for t in spend if t["kind"] == "refund")

    seen = defaultdict(list)
    for t in spend:
        if t["kind"] == "charge" and t["amount"] >= 20 and not t.get("spread_of"):
            seen[(t["source"], t["date"], t["merchant"], round(t["amount"], 2))].append(t)
    dups = [v for v in seen.values() if len(v) > 1]

    spikes = []
    if nfull >= 3:
        med_total = statistics.median([month_total.get(mm, 0.0) for mm in full])
        for mm in full:
            v = month_total.get(mm, 0.0)
            if v > 1.3 * med_total and v - med_total > 200:
                spikes.append((v - med_total, "%s: total spending %s vs a typical month of %s"
                               % (month_label(mm), money(v, False), money(med_total, False))))
        for c in cats:
            if c in ("Uncategorized",):
                continue
            vals = [cat_month[c].get(mm, 0.0) for mm in full]
            med = statistics.median(vals)
            for mm, v in zip(full, vals):
                if v > max(1.5 * med, med + 100):
                    spikes.append((v - med, "%s in %s: %s vs a typical month of %s"
                                   % (c, month_label(mm), money(v, False), money(med, False))))
    spikes = [s for _, s in sorted(spikes, key=lambda x: -x[0])[:12]]

    largest = sorted([t for t in spend if t["kind"] == "charge" and not t.get("spread_of")], key=lambda t: -t["amount"])[:10]

    return {
        "spend": spend, "first": first, "last": last, "months": months, "full": full,
        "partial": sorted(partial), "missing": missing, "month_total": month_total,
        "cat_month": cat_month, "cat_rows": cat_rows, "cats": cats, "total": total,
        "avg_month": avg_month, "groups": groups, "top_total": top_total, "top_count": top_count,
        "recurring": recurring, "recurring_monthly": recurring_monthly, "fees": fees,
        "fees_total": sum(t["amount"] for t in fees), "refunds_total": refunds_total,
        "dups": dups, "spikes": spikes, "largest": largest, "income": income, "last_full": last_full,
    }


# ---------------------------------------------------------------------------
# Output
# ---------------------------------------------------------------------------
def money(x, cents=True):
    s = ("$%s" % format(abs(x), ",.2f")) if cents else ("$%s" % format(abs(x), ",.0f"))
    return ("-" + s) if x < -0.004 else s


def pct(x):
    return "%.1f%%" % (x * 100)


def esc(s):
    return html.escape(str(s), quote=True)


CAT_SLOTS = 7  # categorical colors --s1..--s7; any further categories share the neutral "All other" color


def cat_colors(R):
    """Fixed color per category for this report: biggest spending categories first."""
    pos = [r["category"] for r in R["cat_rows"] if r["total"] > 0]
    return {c: "var(--s%d)" % (i + 1) for i, c in enumerate(pos[:CAT_SLOTS])}


def drill(**f):
    """Make an element open the details panel for the transactions matching f. Keys: c (category),
    m (YYYY-MM), mer (merchant key), k (kind), g (group), rev (needs review), id (one transaction)."""
    return ' data-drill="%s" role="button" tabindex="0"' % esc(json.dumps({k: v for k, v in f.items() if v is not None}))


def tip_attrs(value, label, pick=None):
    a = ' data-tv="%s" data-tl="%s"' % (esc(value), esc(label))
    if isinstance(pick, str):
        pick = {"c": pick}
    return a + (drill(**pick) if pick is not None else ' tabindex="0"')


def compact(v):
    s = "$%gK" % round(abs(v) / 1000.0, 1) if abs(v) >= 1000 else "$%d" % round(abs(v))
    return "-" + s if v < -0.5 else s


def nice_ticks(maxv, target=4):
    raw = max(maxv, 1.0) / target
    mag = 10 ** math.floor(math.log10(raw))
    step = next(m * mag for m in (1, 2, 2.5, 5, 10) if m * mag >= raw)
    top = step * math.ceil(max(maxv, 1.0) / step)
    return [step * i for i in range(int(round(top / step)) + 1)]


def html_hbar(items, color="var(--s1)"):
    """items: (label, value, tooltip label, drill filter (dict or category name) or None)."""
    maxv = max([v for _, v, _, _ in items] + [1.0])
    out = ['<div class="hb">']
    for lab, v, tip, pick in items:
        w = 100.0 * max(0.0, v) / maxv
        out.append('<div class="hb-row"%s><span class="hb-l">%s</span><span class="hb-t">'
                   '<span class="hb-b" style="width:%.2f%%;background:%s"></span></span>'
                   '<span class="hb-v">%s</span></div>'
                   % (tip_attrs(money(v), tip, pick), esc(lab), w, color, money(v, False)))
    out.append("</div>")
    return "".join(out)


def html_split(parts):
    """One 100% bar for part-to-whole. parts: (label, value, color)."""
    parts = [(l, max(0.0, v), c) for l, v, c in parts]
    total = sum(v for _, v, _ in parts) or 1.0
    out = ['<div class="split">']
    for lab, v, c in parts:
        if v > 0:
            out.append('<span style="flex-grow:%.4f;background:%s"%s></span>'
                       % (v, c, tip_attrs(money(v) + "/mo", "%s, %s of spending" % (lab, pct(v / total)), {"g": lab})))
    out.append('</div><div class="legend">')
    for lab, v, c in [p for p in parts if p[1] > 0]:
        out.append('<span><i style="background:%s"></i>%s <b>%s</b> <span class="muted">%s</span></span>'
                   % (c, esc(lab), money(v, False), pct(v / total)))
    out.append("</div>")
    return "".join(out)


def html_budget(rows, month):
    """Latest full month vs budget: the bar is what was spent, the tick is the budget."""
    out = ['<div class="hb bud">']
    for r in rows:
        act, b = max(0.0, r["last"]), r["budget"]
        scale = max(act, b) or 1.0
        over = act - b
        status = ('<span class="over">▲ Over by %s</span>' % money(over, False) if over > 0.5
                  else '<span class="muted">%s left</span>' % money(-over, False))
        out.append('<div class="hb-row"%s><span class="hb-l">%s</span><span class="hb-t"><span class="hb-b" '
                   'style="width:%.2f%%;background:var(--s1)"></span><i class="bud-mark" style="left:%.2f%%"></i></span>'
                   '<span class="hb-v">%s of %s · %s</span></div>'
                   % (tip_attrs(money(act), "%s: spent in the latest full month, budget %s. Click for details."
                                % (r["category"], money(b, False)), {"c": r["category"], "m": month}),
                      esc(r["category"]), 100.0 * act / scale, 100.0 * b / scale, money(act, False), money(b, False), status))
    out.append("</div>")
    return "".join(out)


def categories_section(R):
    out = ['<h2 id="catset">Categories and budgets</h2>',
           '<p class="muted">Rename a category (type a name that already exists to merge them), choose its group, '
           'or set a monthly budget. Each change saves when you leave the box or press Enter. Leave the budget '
           'empty for none.</p><p id="cat-err" class="err"></p>']
    rows = []
    for r in R["cat_rows"]:
        c = r["category"]
        sel = "".join('<option%s>%s</option>' % (" selected" if g == r["group"] else "", g) for g in GROUPS)
        rows.append({"attrs": ' data-catname="%s"' % esc(c),
                     "cells": ['<input type="text" class="cs-name" value="%s" aria-label="Name for %s">' % (esc(c), esc(c)),
                               '<select class="cs-group" aria-label="Group for %s">%s</select>' % (esc(c), sel),
                               '<input type="text" class="cs-budget" inputmode="decimal" value="%s" placeholder="none" '
                               'aria-label="Monthly budget for %s">' % ("%g" % r["budget"] if r["budget"] else "", esc(c)),
                               (money(r["avg"], False), r["avg"]), (money(r["median"], False), r["median"])]})
    out.append(html_table(["Category", "Group", "Monthly budget", "Avg / month", "Typical month"], rows,
                          num_cols={3, 4}, tid="catset-table"))
    return "".join(out)


def round_top_path(x, y, w, h, r):
    r = min(r, w / 2, h)
    return ("M%.1f %.1fV%.1fQ%.1f %.1f %.1f %.1fH%.1fQ%.1f %.1f %.1f %.1fV%.1fZ"
            % (x, y + h, y + r, x, y, x + r, y, x + w - r, x + w, y, x + w, y + r, y + h))


def svg_stacked_months(R, colors):
    """Columns per month, stacked by category (colored ones, then everything else)."""
    months, full_set = R["months"], set(R["full"])
    order = list(colors)
    width, height, top, bottom, left, right = 720, 300, 26, 34, 50, 8
    stacks = []
    for m in months:
        segs = [(c, max(0.0, R["cat_month"][c].get(m, 0.0))) for c in order]
        rest = sum(max(0.0, R["cat_month"][c].get(m, 0.0)) for c in R["cats"] if c not in colors)
        segs.append(("All other", rest))
        stacks.append(segs)
    ticks = nice_ticks(max([sum(v for _, v in s) for s in stacks] + [1.0]))
    ymax = ticks[-1]
    ph = height - top - bottom
    slot = (width - left - right) / max(1, len(months))
    bw = min(24.0, slot * 0.62)
    step = 1 if len(months) <= 14 else 2
    out = ['<svg class="chart wide" viewBox="0 0 %d %d" role="img" aria-label="Monthly spending by category">'
           % (width, height)]
    for t in ticks:
        y = top + ph - ph * t / ymax
        out.append('<line x1="%d" x2="%d" y1="%.1f" y2="%.1f" class="%s"/>'
                   % (left, width - right, y, y, "axis" if t == 0 else "grid"))
        out.append('<text x="%d" y="%.1f" text-anchor="end" class="tick">%s</text>' % (left - 6, y + 4, compact(t)))
    for i, (m, segs) in enumerate(zip(months, stacks)):
        partial = m not in full_set
        cx = left + slot * i + slot / 2
        x = cx - bw / 2
        net = R["month_total"].get(m, 0.0)
        out.append('<g%s>' % (' class="partial"' if partial else ""))
        out.append('<rect x="%.1f" y="%d" width="%.1f" height="%d" class="hit"%s/>'
                   % (cx - slot / 2, top, slot, ph,
                      tip_attrs(money(net), "%s total%s. Click for details." % (month_label(m), " (partial month)" if partial else ""),
                                {"m": m})))
        y0 = top + ph
        visible = [(c, v) for c, v in segs if v > 0]
        for j, (c, v) in enumerate(visible):
            h = ph * v / ymax
            y = y0 - h
            fill = colors.get(c, "var(--sother)")
            attrs = tip_attrs(money(v), "%s, %s" % (c, month_label(m)), {"m": m} if c == "All other" else {"c": c, "m": m})
            last = j == len(visible) - 1
            draw_h = h if last else h - 2
            if draw_h >= 0.5:
                if last:
                    out.append('<path d="%s" style="fill:%s"%s/>' % (round_top_path(x, y, bw, draw_h, 4), fill, attrs))
                else:
                    out.append('<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" style="fill:%s"%s/>'
                               % (x, y + 2, bw, draw_h, fill, attrs))
            y0 = y
        if len(months) <= 14:
            out.append('<text x="%.1f" y="%.1f" text-anchor="middle" class="cap">%s</text>' % (cx, y0 - 6, compact(net)))
        if i % step == 0:
            out.append('<text x="%.1f" y="%d" text-anchor="middle" class="tick">%s%s</text>'
                       % (cx, height - bottom + 18, esc(month_label(m, True)), "*" if partial else ""))
        out.append("</g>")
    out.append("</svg>")
    legend = "".join('<span><i style="background:%s"></i>%s</span>' % (col, esc(c)) for c, col in colors.items())
    if any(v > 0 for s in stacks for c, v in s if c == "All other"):
        legend += '<span><i style="background:var(--sother)"></i>All other</span>'
    return '<div class="legend">%s</div><div class="tw">%s</div>' % (legend, "".join(out))


def html_table(headers, rows, num_cols=(), sortable=False, tid=None, cls=""):
    attrs = ' class="%s"' % " ".join(x for x in ("sortable" if sortable else "", cls) if x)
    if tid:
        attrs += ' id="%s"' % tid
    out = ["<div class=\"tw\"><table%s><thead><tr>" % attrs]
    for i, h in enumerate(headers):
        out.append('<th%s%s>%s</th>' % (' class="n"' if i in num_cols else "",
                                         ' data-type="num"' if i in num_cols else "", esc(h)))
    out.append("</tr></thead><tbody>")
    for r in rows:
        attrs_r = ""
        if isinstance(r, dict):
            attrs_r = r.get("attrs", "")
            r = r["cells"]
        out.append("<tr%s>" % attrs_r)
        for i, c in enumerate(r):
            if isinstance(c, tuple):
                disp, sv = c
                out.append('<td%s data-v="%s">%s</td>' % (' class="n"' if i in num_cols else "", esc(sv), disp))
            else:
                out.append('<td%s>%s</td>' % (' class="n"' if i in num_cols else "", c))
        out.append("</tr>")
    out.append("</tbody></table></div>")
    return "".join(out)


CSS = """
:root{--bg:#f9f9f7;--fg:#0b0b0b;--muted:#52514e;--card:#fcfcfb;--line:#e1e0d9;--axis:#c3c2b7;--bar:#2a78d6;--warn:#b45309;--warnbg:#fffbeb;
--s1:#2a78d6;--s2:#eb6834;--s3:#1baf7a;--s4:#eda100;--s5:#e87ba4;--s6:#008300;--s7:#6250d6;--sother:#c3c2b7;--heat:42 120 214}
@media (prefers-color-scheme:dark){:root{--bg:#0d0d0d;--fg:#f0efec;--muted:#c3c2b7;--card:#1a1a19;--line:#2c2c2a;--axis:#383835;--bar:#3987e5;--warn:#fbbf24;--warnbg:#3a2a0a;
--s1:#3987e5;--s2:#d95926;--s3:#199e70;--s4:#c98500;--s5:#d55181;--s6:#008300;--s7:#9085e9;--sother:#52514e;--heat:57 135 229}}
.legend{display:flex;flex-wrap:wrap;gap:4px 16px;font-size:13px;margin:6px 0}.legend i{display:inline-block;width:10px;height:10px;border-radius:2px;margin-right:6px;vertical-align:-1px}
.chart.wide{min-width:560px}.chart .grid{stroke:var(--line);stroke-width:1}.chart .axis{stroke:var(--axis);stroke-width:1}.chart .tick{fill:var(--muted);font-size:11px;font-variant-numeric:tabular-nums}.chart .cap{fill:var(--fg);font-size:11px;font-weight:600}
.chart .hit{fill:transparent}.chart .partial path,.chart .partial rect:not(.hit){opacity:.45}
.hb{margin:8px 0}.hb-row{display:grid;grid-template-columns:minmax(90px,190px) 1fr 64px;gap:10px;align-items:center;padding:3px 0;border-radius:4px}
.hb-l{font-size:13px;text-align:right;overflow-wrap:anywhere}.hb-t{height:18px}.hb-b{display:block;height:18px;min-width:2px;border-radius:0 4px 4px 0}
.hb-v{font-size:12.5px;color:var(--muted);font-variant-numeric:tabular-nums}
.split{display:flex;gap:2px;height:22px;margin:10px 0 4px}.split span:first-child{border-radius:4px 0 0 4px}.split span:last-child{border-radius:0 4px 4px 0}
td.hm{background:rgb(var(--heat) / var(--a))}
[data-tv]{cursor:default;outline:none}[data-drill],[data-goto]{cursor:pointer}.hb-row[data-tv]:hover,.hb-row[data-tv]:focus-visible{background:var(--line)}
svg [data-tv]:not(.hit):hover,svg [data-tv]:focus-visible,.split [data-tv]:hover{filter:brightness(1.12)}[data-tv]:focus-visible{outline:2px solid var(--bar);outline-offset:1px}
.tip{position:fixed;z-index:10;pointer-events:none;display:none;background:var(--card);color:var(--fg);border:1px solid var(--line);border-radius:6px;padding:6px 10px;font-size:12.5px;box-shadow:0 4px 14px rgba(0,0,0,.12);max-width:260px}
.tip b{display:block;font-size:14px}.tip span{color:var(--muted)}
@media (max-width:600px){.hb-row{grid-template-columns:minmax(70px,110px) 1fr 56px;gap:6px}}
.chip{font:inherit;font-size:13px;color:var(--fg);background:transparent;border:1px solid var(--line);border-radius:12px;padding:1px 9px;cursor:pointer;text-align:left}
.chip:hover,.chip:focus-visible{border-color:var(--bar);outline:none}
.btn{font:inherit;font-size:14px;padding:6px 14px;border-radius:6px;border:1px solid var(--bar);background:var(--bar);color:#fff;cursor:pointer}
.btn.ghost{background:transparent;color:var(--fg);border-color:var(--line)}.btn:disabled{opacity:.5;cursor:default}
.link{font:inherit;font-size:13px;background:none;border:0;color:var(--bar);cursor:pointer;padding:0}
.err{color:#d03b3b;font-size:13px;margin:4px 0;min-height:1em}.note.live{border-left-color:var(--bar)}
dialog{border:1px solid var(--line);border-radius:10px;background:var(--card);color:var(--fg);padding:0;width:min(460px,calc(100vw - 32px))}
dialog::backdrop{background:rgba(0,0,0,.35)}.dlg{padding:16px 18px}.dlg h3{margin:0 0 6px}.ed-desc{font-weight:600;margin:0;overflow-wrap:anywhere}
.dlg .fld{display:block;margin:12px 0 6px}.dlg select,.dlg input:not([type=radio]),.rule-form input,.rule-form select{font:inherit;padding:5px 8px;border:1px solid var(--line);border-radius:6px;background:var(--card);color:var(--fg)}
.dlg select,.dlg input:not([type=radio]){width:100%;margin-top:4px}.dlg fieldset{border:0;padding:0;margin:12px 0}.dlg legend{font-size:13px;color:var(--muted);padding:0}
.dlg fieldset label{display:block;margin:6px 0;font-size:14px}.btns{display:flex;justify-content:flex-end;gap:8px}
details{margin:10px 0}summary{cursor:pointer;font-weight:600;font-size:15px}
.bud .hb-row{grid-template-columns:minmax(90px,190px) 1fr minmax(150px,auto)}.bud .hb-t{position:relative}
.bud-mark{position:absolute;top:-3px;width:2px;height:24px;background:var(--fg);border-radius:1px}.over{color:#d03b3b;font-weight:600}
#catset-table input,#catset-table select{font:inherit;font-size:13.5px;padding:4px 7px;border:1px solid var(--line);border-radius:6px;background:var(--card);color:var(--fg)}
#catset-table .cs-name{width:100%;min-width:140px}#catset-table .cs-budget{width:90px;text-align:right}
.hint-click{font-size:13px;color:var(--muted);margin:-6px 0 0}.card.click{cursor:pointer}.card.click:hover,.card.click:focus-visible{border-color:var(--bar);outline:none}
tr[data-drill]{cursor:pointer}tr[data-drill]:hover td:not(.hm),tr[data-drill]:focus-visible td:not(.hm){background:var(--line)}tr[data-drill]:focus-visible{outline:2px solid var(--bar)}
td.hm[data-drill]:hover,td.hm[data-drill]:focus-visible,th span[data-drill]:hover{outline:2px solid var(--bar);outline-offset:-2px}
.btn.sm{font-size:13px;padding:4px 10px}.down{color:var(--muted)}.up{color:#b45309;font-weight:600}
.mr-controls{align-items:center}.mr-controls select{min-width:160px}.mr-controls .btn{padding:4px 12px;font-size:16px}.mr-controls .btn:disabled{opacity:.35}
.mr-grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(250px,1fr));gap:12px 24px;margin:8px 0 14px}
.mr-box h3{margin:12px 0 6px}.mr-row{display:flex;justify-content:space-between;gap:12px;padding:5px 6px;border-bottom:1px solid var(--line);font-size:13.5px;cursor:pointer;border-radius:4px}
.mr-row:hover,.mr-row:focus-visible{background:var(--line);outline:none}.mr-row span:first-child{overflow-wrap:anywhere}.mr-row .n{white-space:nowrap;font-variant-numeric:tabular-nums}
.dr-scrim{position:fixed;inset:0;background:rgba(0,0,0,.28);z-index:18}
#drawer{position:fixed;top:0;right:0;bottom:0;width:min(600px,100vw);background:var(--bg);border-left:1px solid var(--line);box-shadow:-10px 0 30px rgba(0,0,0,.18);z-index:19;display:flex;flex-direction:column}
#drawer[hidden],.dr-scrim[hidden]{display:none}
.dr-head{display:flex;align-items:center;gap:8px;padding:12px 16px;border-bottom:1px solid var(--line);background:var(--card)}
.dr-head h2{margin:0;padding:0;border:0;font-size:17px;flex:1;outline:none;overflow-wrap:anywhere}
#dr-body{overflow:auto;padding:6px 16px 48px;flex:1}.dr-sub{margin:6px 0 4px}
.stats{display:grid;grid-template-columns:repeat(auto-fill,minmax(150px,1fr));gap:8px;margin:8px 0 6px}
.stat{background:var(--card);border:1px solid var(--line);border-radius:8px;padding:8px 10px}.stat .k{font-size:11.5px;color:var(--muted);text-transform:uppercase;letter-spacing:.04em}
.stat .v{font-size:17px;font-weight:600;margin-top:1px}.stat .d{font-size:12px;color:var(--muted)}
.chart.mini{max-width:100%}.chart.mini .hit{fill:transparent;cursor:pointer}.chart.mini .hit:hover{fill:var(--line)}
.brk h3{margin:14px 0 6px}.brk-row{display:grid;grid-template-columns:minmax(90px,170px) 1fr auto;gap:10px;align-items:center;padding:4px 6px;border-radius:4px;cursor:pointer;font-size:13.5px}
.brk-row:hover,.brk-row:focus-visible{background:var(--line);outline:none}.brk-l{overflow-wrap:anywhere}.brk-t{height:12px}
.brk-b{display:block;height:12px;min-width:2px;border-radius:0 3px 3px 0;background:var(--s1)}.brk-v{font-size:12.5px;color:var(--muted);white-space:nowrap;font-variant-numeric:tabular-nums}
table.dr-tx{font-size:13px}.facts{display:grid;grid-template-columns:max-content 1fr;gap:6px 14px;margin:10px 0 14px;font-size:14px}
.facts dt{color:var(--muted)}.facts dd{margin:0;overflow-wrap:anywhere}
@media (max-width:600px){.brk-row{grid-template-columns:minmax(70px,110px) 1fr auto}}
.treat{background:var(--card);border:1px solid var(--line);border-radius:10px;padding:10px 14px;margin:12px 0}.treat h3{margin:2px 0 8px}
.tr-opt,.tr-also{display:block;margin:7px 0;font-size:14px}.tr-num{width:64px}.tr-fund{width:min(220px,100%)}
.treat input[type=number],.treat input[type=text]{font:inherit;font-size:14px;padding:3px 7px;border:1px solid var(--line);border-radius:6px;background:var(--bg);color:var(--fg)}
.toggle{display:inline-flex;gap:8px;align-items:center;font-size:14px;margin:4px 0 8px;cursor:pointer}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--fg);font:15px/1.5 -apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,Helvetica,Arial,sans-serif}
main{max-width:1080px;margin:0 auto;padding:28px 20px 80px}h1{font-size:26px;margin:0 0 4px}h2{font-size:19px;margin:40px 0 10px;padding-top:8px;border-top:1px solid var(--line)}
h3{font-size:15px;margin:20px 0 6px}.muted{color:var(--muted)}.sub{color:var(--muted);margin:0 0 18px}
.cards{display:grid;grid-template-columns:repeat(auto-fill,minmax(190px,1fr));gap:12px;margin:18px 0}
.card{background:var(--card);border:1px solid var(--line);border-radius:10px;padding:12px 14px}.card .k{font-size:12px;color:var(--muted);text-transform:uppercase;letter-spacing:.04em}.card .v{font-size:22px;font-weight:600;margin-top:2px}.card .d{font-size:12px;color:var(--muted)}
.tw{overflow-x:auto;margin:8px 0}table{border-collapse:collapse;width:100%;font-size:13.5px;background:var(--card)}th,td{padding:6px 9px;border-bottom:1px solid var(--line);text-align:left;vertical-align:top}
th{font-weight:600;font-size:12px;text-transform:uppercase;letter-spacing:.03em;color:var(--muted);white-space:nowrap}td.n,th.n{text-align:right;font-variant-numeric:tabular-nums;white-space:nowrap}
table.sortable th{cursor:pointer;user-select:none}table.sortable th:hover{color:var(--fg)}
.chart{width:100%;height:auto;display:block;margin:6px 0}
.note{background:var(--warnbg);border-left:3px solid var(--warn);padding:8px 12px;margin:8px 0;border-radius:4px;font-size:14px}
ul{padding-left:20px}li{margin:3px 0}.tag{display:inline-block;font-size:11px;padding:1px 6px;border-radius:9px;border:1px solid var(--line);color:var(--muted)}
.up{color:var(--warn);font-weight:600}.controls{display:flex;gap:8px;flex-wrap:wrap;margin:8px 0}.controls input,.controls select{font:inherit;padding:5px 8px;border:1px solid var(--line);border-radius:6px;background:var(--card);color:var(--fg)}
code{background:var(--card);border:1px solid var(--line);border-radius:4px;padding:1px 5px;font-size:12.5px}.topbar{position:sticky;top:0;z-index:12;background:var(--bg);border-bottom:1px solid var(--line);margin:0 -20px 18px;padding:10px 20px 0}
.tb-row{display:flex;justify-content:space-between;align-items:baseline;gap:12px;flex-wrap:wrap}.tb-title{display:flex;align-items:baseline;gap:4px 12px;flex-wrap:wrap;min-width:0}
.tb-title h1{font-size:19px;margin:0}.tb-title .sub{margin:0;font-size:12.5px}.tb-link{font-size:13px;color:var(--bar);text-decoration:none;white-space:nowrap}
.tabs{display:flex;gap:2px;overflow-x:auto;scrollbar-width:none;margin-top:8px}.tabs::-webkit-scrollbar{display:none}
.tabs button{all:unset;box-sizing:border-box;cursor:pointer;white-space:nowrap;padding:9px 14px 10px;font-size:14px;color:var(--muted);border-bottom:2px solid transparent;border-radius:6px 6px 0 0}
.tabs button:hover{color:var(--fg);background:var(--card)}.tabs button[aria-selected=true]{color:var(--fg);font-weight:600;border-bottom-color:var(--bar)}
.tabs button:focus-visible{outline:2px solid var(--bar);outline-offset:-2px}
.badge{display:inline-block;min-width:18px;padding:0 5px;margin-left:4px;border-radius:9px;background:var(--line);color:var(--fg);font-size:11.5px;font-weight:600;text-align:center}
.subnav{display:flex;gap:4px 16px;flex-wrap:wrap;padding:6px 0 8px;font-size:13px}.subnav[hidden]{display:none}.subnav a{color:var(--bar);text-decoration:none;white-space:nowrap}
.subnav a:hover,.tb-link:hover{text-decoration:underline}.pager{display:flex;gap:8px;align-items:center;flex-wrap:wrap;font-size:13px;color:var(--muted);margin:8px 0}section.tab>h2:first-child,section.tab>.note:first-child+h2{border-top:0;margin-top:6px}
@media (max-width:600px){.cards{grid-template-columns:repeat(2,minmax(0,1fr));gap:8px}.card{padding:10px}.card .v{font-size:18px;overflow-wrap:anywhere}.topbar{margin:0 -12px 14px;padding:8px 12px 0}.tb-title .sub{display:none}.tabs button{padding:8px 10px;font-size:13.5px}}
"""

JS = """
document.querySelectorAll('table.sortable').forEach(function(tbl){
  tbl.querySelectorAll('th').forEach(function(th,i){
    th.addEventListener('click',function(){
      var tb=tbl.tBodies[0],rows=Array.prototype.slice.call(tb.rows),num=th.dataset.type==='num';
      var dir=th.dataset.dir==='asc'?'desc':'asc';th.dataset.dir=dir;
      rows.sort(function(a,b){
        var x=a.cells[i].dataset.v!==undefined?a.cells[i].dataset.v:a.cells[i].textContent;
        var y=b.cells[i].dataset.v!==undefined?b.cells[i].dataset.v:b.cells[i].textContent;
        if(num){x=parseFloat(x)||0;y=parseFloat(y)||0}else{x=x.toLowerCase();y=y.toLowerCase()}
        return (x>y?1:x<y?-1:0)*(dir==='asc'?1:-1)});
      rows.forEach(function(r){tb.appendChild(r)});
      if(tbl.id==='txns'&&window.txRun)window.txRun(true);
    });
  });
});
(function(){
  var q=document.getElementById('q'),c=document.getElementById('catf'),mf=document.getElementById('monf'),tbl=document.getElementById('txns'),out=document.getElementById('vis');
  if(!tbl)return;
  var PAGE=100,limit=PAGE,pager=document.createElement('div');pager.className='pager';
  tbl.closest('.tw').after(pager);
  function run(keep){
    if(!keep)limit=PAGE;
    var s=(q.value||'').toLowerCase(),cat=c.value,sum=0,n=0,shown=0,matched=0;
    Array.prototype.forEach.call(tbl.tBodies[0].rows,function(r){
      var ok=(!s||r.textContent.toLowerCase().indexOf(s)>=0)&&(!cat||r.dataset.cat===cat)&&(!mf||!mf.value||r.dataset.month===mf.value);
      if(ok)matched++;
      r.style.display=ok&&shown<limit?'':'none';if(ok&&shown<limit)shown++;
      if(ok&&r.dataset.spend==='1'){sum+=parseFloat(r.dataset.amt)||0;n++}
    });
    out.textContent=matched+' rows match ('+n+' spending, total $'+sum.toLocaleString(undefined,{minimumFractionDigits:2,maximumFractionDigits:2})+')';
    pager.textContent='';
    if(matched>shown){
      pager.appendChild(document.createTextNode('Showing '+shown+' of '+matched+'. '));
      [['Show '+Math.min(PAGE,matched-shown)+' more',limit+PAGE],['Show all',matched]].forEach(function(o){
        var b=document.createElement('button');b.type='button';b.className='btn ghost sm';b.textContent=o[0];
        b.addEventListener('click',function(){limit=o[1];run(true)});pager.appendChild(b)});
    }
  }
  window.txRun=run;
  q.addEventListener('input',function(){run()});c.addEventListener('change',function(){run()});if(mf)mf.addEventListener('change',function(){run()});run();
})();
(function(){
  var tip=document.createElement('div');tip.className='tip';document.body.appendChild(tip);
  function show(el,x,y){
    tip.textContent='';
    var b=document.createElement('b');b.textContent=el.dataset.tv;
    var s=document.createElement('span');s.textContent=el.dataset.tl;
    tip.appendChild(b);tip.appendChild(s);tip.style.display='block';
    var r=tip.getBoundingClientRect(),nx=Math.max(8,Math.min(x+14,window.innerWidth-r.width-8)),ny=y-r.height-12;
    if(ny<8)ny=y+18;tip.style.left=nx+'px';tip.style.top=ny+'px';
  }
  function hide(){tip.style.display='none'}
  function find(e){return e.target&&e.target.closest?e.target.closest('[data-tv]'):null}
  document.addEventListener('pointermove',function(e){var el=find(e);el?show(el,e.clientX,e.clientY):hide()});
  document.addEventListener('focusin',function(e){var el=find(e);if(el){var r=el.getBoundingClientRect();show(el,r.left+r.width/2,r.top)}});
  document.addEventListener('focusout',hide);window.addEventListener('scroll',hide,{passive:true});
  window.hideTip=hide;
})();
(function(){
  var btns=[].slice.call(document.querySelectorAll('.tabs [data-tab]'));if(!btns.length)return;
  var sub=document.getElementById('subnav'),bar=document.querySelector('.topbar');
  function sectionOf(el){var s=el&&el.closest?el.closest('section.tab'):null;return s?s.id.slice(4):null}
  function activate(key,focus){
    var found=false;
    btns.forEach(function(b){var on=b.dataset.tab===key;if(on)found=true;b.setAttribute('aria-selected',on);b.tabIndex=on?0:-1;
      document.getElementById('tab-'+b.dataset.tab).hidden=!on;if(on&&focus)b.focus();if(on)b.scrollIntoView({block:'nearest',inline:'nearest'})});
    if(!found)return activate('overview',focus);
    try{sessionStorage.setItem('budget-tab',key)}catch(e){}
    sub.textContent='';
    var hs=document.querySelectorAll('#tab-'+key+' h2[id]');
    if(hs.length>1)hs.forEach(function(h){var a=document.createElement('a');a.href='#'+h.id;a.textContent=h.textContent.replace(/:.*/,'');sub.appendChild(a)});
    sub.hidden=hs.length<2;
    if(window.hideTip)window.hideTip();
  }
  function scrollToEl(el){var y=el.getBoundingClientRect().top+window.scrollY-bar.offsetHeight-12;window.scrollTo({top:Math.max(0,y)})}
  window.showSection=function(id){
    var el=document.getElementById(id);if(!el)return false;
    var key=sectionOf(el);if(key)activate(key);
    if(el.tagName==='SECTION')window.scrollTo({top:0});else scrollToEl(el);
    return true;
  };
  btns.forEach(function(b,i){
    b.addEventListener('click',function(){activate(b.dataset.tab);history.replaceState(null,'','#tab-'+b.dataset.tab);window.scrollTo({top:0})});
    b.addEventListener('keydown',function(e){var j=e.key==='ArrowRight'?i+1:e.key==='ArrowLeft'?i-1:e.key==='Home'?0:e.key==='End'?btns.length-1:-1;
      if(j<0)return;e.preventDefault();j=(j+btns.length)%btns.length;activate(btns[j].dataset.tab,true);history.replaceState(null,'','#tab-'+btns[j].dataset.tab)});
  });
  document.addEventListener('click',function(e){
    var a=e.target.closest&&e.target.closest('a[href^="#"]');if(!a)return;
    var id=decodeURIComponent(a.getAttribute('href').slice(1));if(!id)return;
    if(window.showSection(id)){e.preventDefault();history.replaceState(null,'','#'+id)}
  });
  window.addEventListener('hashchange',function(){window.showSection(decodeURIComponent(location.hash.slice(1)))});
  var start=decodeURIComponent(location.hash.slice(1)),saved=null;try{saved=sessionStorage.getItem('budget-tab')}catch(e){}
  if(!(start&&document.getElementById(start)&&window.showSection(start)))activate(saved||'overview');
})();
"""


LIVE_JS = """
(function(){
  var cfg=JSON.parse(document.getElementById('live-cfg').textContent);
  var $=function(id){return document.getElementById(id)};
  var q=$('q'),catf=$('catf');
  try{
    var s=JSON.parse(sessionStorage.getItem('budget-pos')||'null');
    if(s){sessionStorage.removeItem('budget-pos');q.value=s.q||'';catf.value=s.c||'';if($('monf'))$('monf').value=s.m||'';
      catf.dispatchEvent(new Event('change'));window.scrollTo(0,s.y||0);}
  }catch(e){}
  function reloadKeep(){
    try{sessionStorage.setItem('budget-pos',JSON.stringify({y:window.scrollY,q:q.value,c:catf.value,m:$('monf')?$('monf').value:''}))}catch(e){}
    location.reload();
  }
  function post(path,body){
    return fetch(path,{method:'POST',headers:{'Content-Type':'application/json','X-Token':cfg.token},body:JSON.stringify(body)})
      .then(function(r){return r.json().catch(function(){return {}}).then(function(j){if(!r.ok)throw new Error(j.error||'Could not save. Is budget.py still running?');return j})},
            function(){throw new Error('Could not reach budget.py. Is it still running in the terminal?')});
  }
  window.budgetPost=post;window.budgetReload=reloadKeep;
  var hr=$('hide-ref');
  if(hr)hr.addEventListener('change',function(){hr.disabled=true;post('/api/setting',{hide_refunded:hr.checked}).then(reloadKeep,function(e){hr.disabled=false;alert(e.message)})});
  function fill(sel,cur){
    sel.textContent='';
    if(!cur){var ph=new Option('Choose a category','');ph.disabled=true;sel.add(ph)}
    cfg.cats.forEach(function(c){sel.add(new Option(c,c))});
    sel.add(new Option('Exclude from spending','EXCLUDE'));
    sel.add(new Option('New category\\u2026','__new'));
    sel.value=!cur?'':cfg.cats.indexOf(cur)>=0?cur:(cur==='Excluded'?'EXCLUDE':cfg.cats[0]);
  }
  function wireNew(sel,inp){sel.addEventListener('change',function(){inp.hidden=sel.value!=='__new';if(!inp.hidden)inp.focus()})}
  function chosen(sel,inp){return sel.value==='__new'?inp.value.trim():sel.value}

  var dlg=$('edit'),cur=null;
  wireNew($('ed-cat'),$('ed-new'));
  document.addEventListener('click',function(e){
    var b=e.target.closest&&e.target.closest('[data-edit]');if(!b)return;
    var d=b.closest('tr').dataset;cur=d;
    $('ed-desc').textContent=d.desc;
    $('ed-why').textContent='Now: '+d.cat+(d.why?' (set by '+d.why+')':'');
    fill($('ed-cat'),d.cat);$('ed-new').hidden=true;$('ed-new').value='';$('ed-err').textContent='';
    var n=0;Array.prototype.forEach.call(document.querySelectorAll('#txns tbody tr'),function(r){if(r.dataset.key===d.key)n++});
    $('ed-n').textContent=n;
    dlg.querySelector('input[value=description]').checked=true;$('ed-save').disabled=false;
    dlg.showModal();
  });
  $('ed-cancel').addEventListener('click',function(){dlg.close()});
  dlg.querySelector('form').addEventListener('submit',function(e){
    e.preventDefault();
    var cat=chosen($('ed-cat'),$('ed-new'));
    if(!cat){$('ed-err').textContent='Enter a category name.';return}
    $('ed-save').disabled=true;
    post('/api/categorize',{id:cur.id,category:cat,scope:dlg.querySelector('input[name=scope]:checked').value})
      .then(reloadKeep,function(er){$('ed-err').textContent=er.message;$('ed-save').disabled=false});
  });

  var rf=$('rule-form');
  if(rf){
    fill($('rule-cat'),'');wireNew($('rule-cat'),$('rule-new'));
    var descs=Array.prototype.map.call(document.querySelectorAll('#txns tbody tr'),function(r){return r.dataset.desc.toUpperCase().replace(/\\s+/g,' ').trim()});
    function matches(d,m){
      if(m.slice(0,3)==='re:'){try{return new RegExp(m.slice(3),'i').test(d)}catch(e){return false}}
      return d.indexOf(m.toUpperCase())>=0;
    }
    $('rule-match').addEventListener('input',function(){
      var m=this.value.trim();
      $('rule-n').textContent=m?descs.filter(function(d){return matches(d,m)}).length+' transaction(s) match':'';
    });
    rf.addEventListener('submit',function(e){
      e.preventDefault();
      var m=$('rule-match').value.trim(),cat=chosen($('rule-cat'),$('rule-new'));
      if(!m){$('rule-err').textContent='Enter text to match.';return}
      if(!cat){$('rule-err').textContent=$('rule-cat').value==='__new'?'Enter a category name.':'Choose a category.';return}
      post('/api/rules/add',{match:m,category:cat}).then(reloadKeep,function(er){$('rule-err').textContent=er.message});
    });
  }
  var ct=$('catset-table');
  if(ct){
    function saveCat(tr){
      var name=tr.dataset.catname,nn=tr.querySelector('.cs-name').value.trim(),g=tr.querySelector('.cs-group').value,
          bv=tr.querySelector('.cs-budget').value.trim().replace(/[$,]/g,'');
      if(!nn){$('cat-err').textContent='A category needs a name.';tr.querySelector('.cs-name').value=name;return}
      if(bv&&!(parseFloat(bv)>=0)){$('cat-err').textContent='Budget should be a number, like 400.';return}
      post('/api/category',{name:name,new_name:nn,group:g,budget:bv}).then(reloadKeep,function(er){$('cat-err').textContent=er.message});
    }
    ct.addEventListener('change',function(e){var tr=e.target.closest('tr');if(tr&&tr.dataset.catname)saveCat(tr)});
    ct.addEventListener('keydown',function(e){if(e.key==='Enter'&&e.target.tagName==='INPUT'){e.preventDefault();e.target.blur()}});
  }
  document.addEventListener('click',function(e){
    var b=e.target.closest&&e.target.closest('[data-del]');if(!b)return;
    b.disabled=true;
    post('/api/remove',{kind:b.dataset.del,key:b.dataset.key}).then(reloadKeep,function(er){b.disabled=false;alert(er.message)});
  });
})();
"""


def report_data(R, txns, colors, live):
    """Everything the page's details panel and month review need, embedded as JSON."""
    full_totals = [R["month_total"].get(m, 0.0) for m in R["full"]]
    return {
        "months": R["months"], "full": R["full"], "live": bool(live),
        "medTotal": round(statistics.median(full_totals), 2) if full_totals else 0,
        "cats": {r["category"]: {"g": r["group"], "b": r["budget"], "col": colors.get(r["category"])}
                 for r in R["cat_rows"]},
        "tx": [[t["id"], t["date"].isoformat(), t["desc"], round(t["amount"], 2), t["category"], t["kind"],
                t["merchant"], t["source"], t.get("why", ""), t["review"],
                {k: v for k, v in (("so", t.get("spread_of")), ("sh", t.get("share")), ("pair", t.get("pair")),
                                   ("tr", t.get("treat")), ("fund", t.get("fund")), ("counted", t.get("counted")),
                                   ("re", t.get("reimbursed")), ("rn", t.get("reimb_note")), ("rb", t.get("reimb_of")))
                 if v is not None}] for t in txns],
    }


DRAWER_HTML = """
<div class="dr-scrim" id="dr-scrim" hidden></div>
<aside id="drawer" hidden aria-labelledby="dr-title">
<div class="dr-head"><button type="button" id="dr-back" class="btn ghost sm" hidden>‹ Back</button>
<h2 id="dr-title" tabindex="-1"></h2><button type="button" id="dr-close" class="btn ghost sm" aria-label="Close details">✕</button></div>
<div id="dr-body"></div></aside>
"""

REPORT_JS = r"""
(function(){
  var dataEl=document.getElementById('report-data');if(!dataEl)return;
  var D=JSON.parse(dataEl.textContent);
  var TX=D.tx.map(function(a){return {id:a[0],date:a[1],desc:a[2],amt:a[3],cat:a[4],kind:a[5],mer:a[6],src:a[7],why:a[8],rev:a[9],x:a[10]||{},m:a[1].slice(0,7)}});
  var BYID={};TX.forEach(function(t){BYID[t.id]=t});
  var SPEND={charge:1,refund:1,fee:1},FULL={};D.full.forEach(function(m){FULL[m]=1});
  var MON=['Jan','Feb','Mar','Apr','May','Jun','Jul','Aug','Sep','Oct','Nov','Dec'];
  var KIND={fee:'Fees & interest',refund:'Refunds & credits',charge:'Charges',payment:'Card payments',excluded:'Excluded',
    refunded:'Refunded in full (hidden)',spread:'Spread over several months',onetime:'One-time purchases'};
  function $(id){return document.getElementById(id)}
  function ml(m,short){var p=m.split('-');return MON[+p[1]-1]+' '+(short?p[0].slice(2):p[0])}
  function dl(d){var p=d.split('-');return MON[+p[1]-1]+' '+(+p[2])+', '+p[0]}
  function money(v,cents){var c=cents===false?0:2;return (v<-0.004?'-$':'$')+Math.abs(v).toLocaleString('en-US',{minimumFractionDigits:c,maximumFractionDigits:c})}
  function titleCase(s){return s.toLowerCase().replace(/(^|[\s\-\/])([a-z])/g,function(a,b,c){return b+c.toUpperCase()})}
  function el(tag,cls,text){var e=document.createElement(tag);if(cls)e.className=cls;if(text!=null)e.textContent=text;return e}
  function svg(tag,attrs){var e=document.createElementNS('http://www.w3.org/2000/svg',tag);for(var k in attrs)e.setAttribute(k,attrs[k]);return e}
  function sum(l){return l.reduce(function(a,t){return a+t.amt},0)}
  function median(a){if(!a.length)return 0;var s=a.slice().sort(function(x,y){return x-y}),h=s.length>>1;return s.length%2?s[h]:(s[h-1]+s[h])/2}
  function ext(f,k,v){var o={};for(var x in f)o[x]=f[x];o[k]=v;return o}
  function drillAttr(e,f,tip,val){e.setAttribute('data-drill',JSON.stringify(f));e.setAttribute('role','button');e.setAttribute('tabindex','0');
    if(tip){e.setAttribute('data-tl',tip);e.setAttribute('data-tv',val)}return e}
  function match(f){return TX.filter(function(t){
    if(f.id)return t.id===f.id;
    if(f.k){if(t.kind!==f.k)return false}else if(!SPEND[t.kind])return false;
    if(f.c&&t.cat!==f.c)return false;if(f.m&&t.m!==f.m)return false;if(f.d&&t.date!==f.d)return false;
    if(f.mer&&t.mer!==f.mer)return false;if(f.g&&((D.cats[t.cat]||{}).g||'Other')!==f.g)return false;
    if(f.rev&&!t.rev)return false;return true})}
  function byMonth(list){var o={};list.forEach(function(t){o[t.m]=(o[t.m]||0)+t.amt});return o}
  function typical(list){var bm=byMonth(list);return median(D.full.map(function(m){return bm[m]||0}))}
  function prevMonth(m){var i=D.months.indexOf(m);return i>0?D.months[i-1]:null}
  function delta(cur,base){
    if(Math.abs(base)<0.5)return cur>0.5?{t:'new',cls:''}:{t:'—',cls:'muted'};
    var d=cur-base,p=d/Math.abs(base)*100;
    if(Math.abs(d)<0.5)return {t:'same',cls:'muted'};
    return {t:(d>0?'▲ ':'▼ ')+money(Math.abs(d),false)+' ('+(d>0?'+':'−')+Math.abs(p).toFixed(0)+'%)',cls:d>0&&p>10?'up':'down'};
  }
  function heading(f){
    var parts=[];if(f.c)parts.push(f.c);if(f.mer)parts.push(titleCase(f.mer));if(f.g)parts.push(f.g+' spending');
    if(f.k)parts.push(KIND[f.k]||f.k);if(f.rev)parts.push('Needs review');
    var when=f.d?dl(f.d):f.m?ml(f.m):'All months';
    return {t:parts.join(' · ')||'All spending',s:when};
  }

  // ---- bar charts (month trend, days of a month) ----
  function barChart(items,color,wide){
    var W=wide?1000:520,H=wide?190:150,top=18,bottom=22,n=Math.max(1,items.length),slot=(W-8)/n,bw=Math.min(22,slot*0.66);
    var max=Math.max.apply(null,items.map(function(i){return i.v}).concat([1]));
    var s=svg('svg',{viewBox:'0 0 '+W+' '+H,'class':'chart mini',role:'img','aria-label':'bar chart'});
    s.appendChild(svg('line',{x1:4,x2:W-4,y1:H-bottom,y2:H-bottom,'class':'axis'}));
    var step=n>16?Math.ceil(n/12):1,peak=items.reduce(function(a,i,k){return i.v>items[a].v?k:a},0);
    items.forEach(function(it,i){
      var cx=4+slot*i+slot/2,h=Math.max(0,(H-top-bottom)*Math.max(0,it.v)/max),y=H-bottom-h;
      var hit=svg('rect',{x:cx-slot/2,y:top,width:slot,height:H-top-bottom,'class':'hit'});
      drillAttr(hit,it.f,it.tip,money(it.v));s.appendChild(hit);
      if(h>0.5){var r=svg('rect',{x:cx-bw/2,y:y,width:bw,height:h,rx:Math.min(3,h),style:'fill:'+color+(it.faded?';opacity:.45':''),'pointer-events':'none'});s.appendChild(r)}
      if(i%step===0){var tx=svg('text',{x:cx,y:H-6,'text-anchor':'middle','class':'tick'});tx.textContent=it.l;s.appendChild(tx)}
      if(i===peak&&it.v>0){var pv=svg('text',{x:cx,y:y-4,'text-anchor':'middle','class':'cap'});pv.textContent=money(it.v,false);s.appendChild(pv)}
    });
    return s;
  }
  function monthBars(list,f,color){
    var bm=byMonth(list);
    return barChart(D.months.map(function(m){return {l:ml(m,true),v:bm[m]||0,f:ext(f,'m',m),tip:ml(m)+(FULL[m]?'':' (partial month)'),faded:!FULL[m]}}),color);
  }
  function dayBars(list,f,m,color,wide){
    var p=m.split('-'),days=new Date(+p[0],+p[1],0).getDate(),bd={};
    list.forEach(function(t){bd[t.date]=(bd[t.date]||0)+t.amt});
    var items=[];for(var d=1;d<=days;d++){var iso=m+'-'+(d<10?'0':'')+d;items.push({l:String(d),v:bd[iso]||0,f:ext(f,'d',iso),tip:dl(iso)})}
    return barChart(items,color,wide);
  }

  // ---- breakdown list (by category or merchant) ----
  function breakdown(list,key,f,titleText){
    var o={},cnt={};list.forEach(function(t){var k=t[key];o[k]=(o[k]||0)+t.amt;cnt[k]=(cnt[k]||0)+1});
    var keys=Object.keys(o).sort(function(a,b){return o[b]-o[a]});
    var tot=Math.max(1,keys.reduce(function(a,k){return a+Math.max(0,o[k])},0));
    var wrap=el('div','brk');wrap.appendChild(el('h3',null,titleText));
    keys.slice(0,12).forEach(function(k){
      var row=el('div','brk-row');drillAttr(row,ext(f,key==='cat'?'c':'mer',k));
      row.appendChild(el('span','brk-l',key==='mer'?titleCase(k):k));
      var tr=el('span','brk-t'),b=el('span','brk-b');b.style.width=(100*Math.max(0,o[k])/tot).toFixed(1)+'%';
      if(key==='cat'&&D.cats[k]&&D.cats[k].col)b.style.background=D.cats[k].col;tr.appendChild(b);row.appendChild(tr);
      row.appendChild(el('span','brk-v',money(o[k],false)+' · '+cnt[k]));wrap.appendChild(row);
    });
    if(keys.length>12)wrap.appendChild(el('p','muted',(keys.length-12)+' more not shown.'));
    return wrap;
  }
  function txTable(list,limit){
    var w=el('div','tw'),tb=el('table','dr-tx'),hd=el('thead'),hr=el('tr');
    ['Date','Description','Category','Amount'].forEach(function(h,i){var th=el('th',i===3?'n':null,h);hr.appendChild(th)});
    hd.appendChild(hr);tb.appendChild(hd);var body=el('tbody');
    list.slice(0,limit).forEach(function(t){
      var r=el('tr');drillAttr(r,{id:t.id});
      r.appendChild(el('td',null,t.date));r.appendChild(el('td',null,t.desc));r.appendChild(el('td',null,t.cat));
      r.appendChild(el('td','n',money(t.amt)));body.appendChild(r);
    });
    tb.appendChild(body);w.appendChild(tb);
    if(list.length>limit)w.appendChild(el('p','muted','Showing the latest '+limit+' of '+list.length+'.'));
    return w;
  }
  function stat(k,v,d){var s=el('div','stat');s.appendChild(el('div','k',k));s.appendChild(el('div','v',v));if(d)s.appendChild(el('div','d',d));return s}

  // ---- details panel ----
  var dr=$('drawer'),body=$('dr-body'),stack=[],cur=null,lastFocus=null;
  function render(f){
    body.textContent='';body.scrollTop=0;
    if(f.id)return renderTxn(BYID[f.id]);
    var list=match(f).sort(function(a,b){return a.date<b.date?1:a.date>b.date?-1:0});
    var h=heading(f);$('dr-title').textContent=h.t;
    body.appendChild(el('p','dr-sub muted',h.s));
    var total=sum(list),stats=el('div','stats');
    stats.appendChild(stat('Total',money(total)));
    stats.appendChild(stat('Transactions',String(list.length)));
    stats.appendChild(stat('Average',list.length?money(total/list.length):'—','per transaction'));
    var color=(f.c&&D.cats[f.c]&&D.cats[f.c].col)||'var(--s1)';
    if(!f.m&&!f.d){
      var bm=byMonth(list),fullSum=D.full.reduce(function(a,m){return a+(bm[m]||0)},0);
      stats.appendChild(stat('Per month',money(fullSum/Math.max(1,D.full.length),false),'average over full months'));
      stats.appendChild(stat('Typical month',money(typical(list),false),'median'));
      stats.appendChild(stat('Active months',Object.keys(bm).length+' of '+D.months.length));
    }else if(f.m&&!f.d){
      var base=match(ext(f,'m',null)),typ=typical(base),pm=prevMonth(f.m),prev=pm?sum(match(ext(f,'m',pm))):0;
      var dt=delta(total,typ),dp=delta(total,prev);
      stats.appendChild(stat('vs typical month',dt.t,'typical '+money(typ,false)));
      if(pm)stats.appendChild(stat('vs '+ml(pm),dp.t,money(prev,false)+' then'));
    }
    body.appendChild(stats);
    if(!list.length){body.appendChild(el('p','muted','No spending matches this.'));return}
    if(!f.m&&!f.d){body.appendChild(el('h3',null,'By month'));body.appendChild(monthBars(list,f,color));
      body.appendChild(el('p','hint','Click a month to narrow to it.'))}
    else if(f.m&&!f.d){body.appendChild(el('h3',null,'By day'));body.appendChild(dayBars(list,f,f.m,color))}
    if(!f.c)body.appendChild(breakdown(list,'cat',f,'By category'));
    else if(!f.mer)body.appendChild(breakdown(list,'mer',f,'By merchant'));
    body.appendChild(el('h3',null,'Transactions'));
    body.appendChild(txTable(list,300));
    if(!f.mer&&!f.g&&!f.k&&!f.rev&&!f.d&&$('txns')){
      var go=el('button','btn ghost sm','Show in All transactions');go.type='button';
      go.addEventListener('click',function(){var c=$('catf'),mo=$('monf'),q=$('q');if(q)q.value='';
        if(c){c.value=f.c||'';c.dispatchEvent(new Event('change'))}if(mo){mo.value=f.m||'';mo.dispatchEvent(new Event('change'))}
        close();if(!(window.showSection&&window.showSection('all')))$('all').scrollIntoView()});
      body.appendChild(go);
    }
  }
  function renderTxn(t){
    if(!t){$('dr-title').textContent='Not found';return}
    $('dr-title').textContent=t.desc;
    body.appendChild(el('p','dr-sub muted',dl(t.date)));
    var facts=el('dl','facts');
    function fact(k,v,f){facts.appendChild(el('dt',null,k));var dd=el('dd');
      if(f){var b=el('button','link',v);b.type='button';drillAttr(b,f);dd.appendChild(b)}else dd.textContent=v;facts.appendChild(dd)}
    var x=t.x;
    fact('Amount',money(t.amt));
    if(x.so){var par=BYID[x.so];fact('Part of',(par?money(par.amt)+' purchase on '+dl(par.date):'a purchase')+', share '+x.sh,{id:x.so})}
    if(x.pair&&BYID[x.pair]){var pr=BYID[x.pair];fact(t.amt>0?'Refunded':'Refund of',(t.amt>0?'on ':'')+dl(pr.date)+' ('+money(Math.abs(pr.amt))+')',{id:pr.id})}
    if(t.kind==='spread'&&x.tr)fact('Counted as',money(t.amt/x.tr.months)+' a month for '+x.tr.months+' months; '+money(x.counted||0)+' counted so far',null);
    if(t.kind==='onetime')fact('Paid from',x.fund+' (not in averages or budgets)',{k:'onetime'});
    if(x.re)fact('Paid back separately',(x.re>=t.amt-0.005?'in full':money(x.re))+(x.rn?' \u2014 '+x.rn:''),null);
    if(x.rb)fact('Paid back for',BYID[x.rb]?BYID[x.rb].desc:'a purchase',{id:x.rb});
    fact('Category',t.cat,SPEND[t.kind]?{c:t.cat}:null);
    fact('Counts as',KIND[t.kind]||t.kind);
    fact('Merchant',titleCase(t.mer),{mer:t.mer});
    fact('Month',ml(t.m),{m:t.m});
    if(t.why)fact('Category set by',t.why);
    fact('Statement file',t.src);
    if(t.rev)fact('Note',t.rev);
    body.appendChild(facts);
    if(D.live&&window.budgetPost&&!x.so&&t.amt>0&&(t.kind==='charge'||t.kind==='spread'||t.kind==='onetime'||(t.kind==='refunded'&&x.re)))body.appendChild(reimbBox(t));
    if(D.live&&window.budgetPost&&!x.so&&t.amt>0&&(t.kind==='charge'||t.kind==='spread'||t.kind==='onetime'))body.appendChild(treatBox(t));
    var row=document.querySelector('#txns tr[data-id="'+(window.CSS&&CSS.escape?CSS.escape(t.id):t.id)+'"] [data-edit]');
    if(row){var ch=el('button','btn sm','Change category');ch.type='button';ch.addEventListener('click',function(){row.click()});body.appendChild(ch)}
    var sim=TX.filter(function(x){return x.mer===t.mer&&x.id!==t.id&&SPEND[x.kind]}).sort(function(a,b){return a.date<b.date?1:-1});
    if(sim.length){body.appendChild(el('h3',null,'Other transactions from '+titleCase(t.mer)+' ('+sim.length+')'));body.appendChild(txTable(sim,10))}
  }
  function reimbBox(t){
    var x=t.x,box=el('div','treat');box.appendChild(el('h3',null,'Paid back outside your card'));
    if(x.pair){box.appendChild(el('p','muted','Already refunded on your card, so nothing to add here.'));return box}
    var full=x.re&&x.re>=t.amt-0.005,cur=!x.re?'none':full?'full':'part';
    function opt(v,label){var l=el('label','tr-opt'),r=el('input');r.type='radio';r.name='rb';r.value=v;r.checked=cur===v;
      l.appendChild(r);l.appendChild(document.createTextNode(' '+label));box.appendChild(l);return l}
    opt('none','Not paid back');opt('full','Paid back in full ('+money(t.amt)+')');
    var lp=opt('part','Paid back in part: $'),ai=el('input');ai.type='text';ai.inputMode='decimal';ai.className='tr-num';
    ai.value=(x.re&&!full)?x.re.toFixed(2):'';ai.placeholder='0.00';lp.appendChild(ai);
    var ln=el('label','tr-opt'),ni=el('input');ni.type='text';ni.className='tr-fund';ni.placeholder='e.g. Venmo from Alex';ni.value=x.rn||'';
    ln.appendChild(document.createTextNode('Note (optional) '));ln.appendChild(ni);box.appendChild(ln);
    ai.addEventListener('focus',function(){box.querySelector('input[name=rb][value=part]').checked=true});
    box.appendChild(el('p','hint','Counted in '+ml(t.m)+', the month of the purchase.'));
    var err=el('p','err'),save=el('button','btn sm','Save');save.type='button';
    save.addEventListener('click',function(){
      var mode=box.querySelector('input[name=rb]:checked').value,amt=ai.value.trim().replace(/[$,]/g,'');
      if(mode==='part'&&!(parseFloat(amt)>0&&parseFloat(amt)<t.amt)){err.textContent='Enter an amount between $0 and '+money(t.amt)+'.';ai.focus();return}
      save.disabled=true;try{sessionStorage.setItem('budget-open',JSON.stringify({id:t.id}))}catch(e){}
      window.budgetPost('/api/reimburse',{id:t.id,mode:mode,amount:amt,note:ni.value.trim()})
        .then(window.budgetReload,function(e){save.disabled=false;err.textContent=e.message});
    });
    box.appendChild(save);box.appendChild(err);return box;
  }
  function treatBox(t){
    var cur=t.x.tr||{type:'regular'},box=el('div','treat');box.appendChild(el('h3',null,'How this purchase counts'));
    function opt(v,label){var l=el('label','tr-opt'),r=el('input');r.type='radio';r.name='tr';r.value=v;r.checked=cur.type===v;
      l.appendChild(r);l.appendChild(document.createTextNode(' '+label));box.appendChild(l);return l}
    opt('regular','Regular spending in the month it was charged');
    var ls=opt('spread','Spread over '),mi=el('input');mi.type='number';mi.min='2';mi.max='120';mi.value=cur.months||12;mi.className='tr-num';
    ls.appendChild(mi);ls.appendChild(document.createTextNode(' months, e.g. a yearly membership ('+money((t.amt-(t.x.re||0))/12)+' a month over 12'+(t.x.re?', after what was paid back':'')+')'));
    var lo=opt('onetime','One-time, paid from savings or a sinking fund: '),fi=el('input');fi.type='text';fi.className='tr-fund';
    fi.value=cur.fund||'';fi.placeholder='Fund name, e.g. Education';fi.setAttribute('list','fund-list');lo.appendChild(fi);
    var funds={};TX.forEach(function(o){if(o.x.fund)funds[o.x.fund]=1});
    var dlst=el('datalist');dlst.id='fund-list';Object.keys(funds).forEach(function(f){var o=el('option');o.value=f;dlst.appendChild(o)});box.appendChild(dlst);
    [[mi,'spread'],[fi,'onetime']].forEach(function(p){p[0].addEventListener('focus',function(){box.querySelector('input[value='+p[1]+']').checked=true})});
    function fw(m){return m.split(' ')[0]}
    function sameMer(a,b){if(a===b)return true;var x=fw(a),y=fw(b);return Math.min(x.length,y.length)>=6&&(x.indexOf(y)===0||y.indexOf(x)===0)}
    var sib=TX.filter(function(o){return sameMer(o.mer,t.mer)&&o.m===t.m&&o.id!==t.id&&!o.x.so&&o.amt>0&&(o.kind==='charge'||o.kind==='spread'||o.kind==='onetime')});
    var also=null;
    if(sib.length){var la=el('label','tr-also');also=el('input');also.type='checkbox';la.appendChild(also);
      la.appendChild(document.createTextNode(' Also apply to the other '+sib.length+' charge(s) from '+titleCase(fw(t.mer))+' in '+ml(t.m)+' ('+money(sum(sib))+')'));box.appendChild(la)}
    var err=el('p','err'),save=el('button','btn sm','Save');save.type='button';
    save.addEventListener('click',function(){
      var type=box.querySelector('input[name=tr]:checked').value,months=parseInt(mi.value,10),fund=fi.value.trim();
      if(type==='spread'&&!(months>=2&&months<=120)){err.textContent='Spread over 2 to 120 months.';return}
      if(type==='onetime'&&!fund){err.textContent='Name the fund, e.g. Education.';fi.focus();return}
      save.disabled=true;
      try{sessionStorage.setItem('budget-open',JSON.stringify({id:t.id}))}catch(e){}
      window.budgetPost('/api/treatment',{id:t.id,type:type,months:months,fund:fund,also:also&&also.checked?sib.map(function(o){return o.id}):[]})
        .then(window.budgetReload,function(e){save.disabled=false;err.textContent=e.message});
    });
    box.appendChild(save);box.appendChild(err);return box;
  }
  function open(f){
    if(dr.hidden){stack=[];lastFocus=document.activeElement}else if(cur)stack.push(cur);
    cur=f;render(f);dr.hidden=false;$('dr-scrim').hidden=false;$('dr-back').hidden=!stack.length;
    if(window.hideTip)window.hideTip();$('dr-title').focus();
  }
  function close(){dr.hidden=true;$('dr-scrim').hidden=true;stack=[];cur=null;if(lastFocus&&lastFocus.focus)lastFocus.focus()}
  $('dr-close').addEventListener('click',close);$('dr-scrim').addEventListener('click',close);
  $('dr-back').addEventListener('click',function(){cur=stack.pop();render(cur);$('dr-back').hidden=!stack.length;$('dr-title').focus()});
  function target(e){var t=e.target;if(!t||!t.closest)return null;
    if(t.closest('[data-edit],a[href],input,select,textarea,label'))return null;return t.closest('[data-drill],[data-goto]')}
  function activate(elm){
    if(elm.dataset.goto){if(!(window.showSection&&window.showSection(elm.dataset.goto))){var g=$(elm.dataset.goto);if(g)g.scrollIntoView()}return}
    try{open(JSON.parse(elm.dataset.drill))}catch(err){}
  }
  document.addEventListener('click',function(e){var t=target(e);if(t)activate(t)});
  try{var reopen=sessionStorage.getItem('budget-open');if(reopen){sessionStorage.removeItem('budget-open');setTimeout(function(){open(JSON.parse(reopen))},0)}}catch(e){}
  document.addEventListener('keydown',function(e){
    if(e.key==='Escape'&&!dr.hidden&&!document.querySelector('dialog[open]')){close();return}
    if((e.key==='Enter'||e.key===' ')&&e.target.tagName!=='BUTTON'){var t=target(e);if(t){e.preventDefault();activate(t)}}
  });

  // ---- month review ----
  var sel=$('mr-sel');if(!sel)return;
  D.months.slice().reverse().forEach(function(m){sel.add(new Option(ml(m)+(FULL[m]?'':' (partial)'),m))});
  var start=D.full.length?D.full[D.full.length-1]:D.months[D.months.length-1];
  try{var saved=sessionStorage.getItem('budget-mrev');if(saved&&D.months.indexOf(saved)>=0)start=saved}catch(e){}
  function card(k,v,d,f,cls){var c=el('div','card'+(f?' click':''));c.appendChild(el('div','k',k));var vv=el('div','v',v);c.appendChild(vv);
    if(d){var dd=el('div','d'+(cls?' '+cls:''),d);c.appendChild(dd)}if(f){if(f.goto){c.setAttribute('data-goto',f.goto);c.setAttribute('role','button');c.setAttribute('tabindex','0')}else drillAttr(c,f)}return c}
  function renderMonth(m){
    sel.value=m;try{sessionStorage.setItem('budget-mrev',m)}catch(e){}
    var i=D.months.indexOf(m);$('mr-prev').disabled=i<=0;$('mr-next').disabled=i>=D.months.length-1;
    var out=$('mr-body');out.textContent='';
    var list=match({m:m}),total=sum(list),pm=prevMonth(m),prevList=pm?match({m:pm}):[],prev=sum(prevList);
    var typ=D.medTotal,dt=delta(total,typ),dp=delta(total,prev);
    if(!FULL[m])out.appendChild(el('p','note','Partial month: the statements cover only part of '+ml(m)+', so totals are lower than a full month.'));
    var cats={};list.forEach(function(t){cats[t.cat]=(cats[t.cat]||0)+t.amt});
    var topCat=Object.keys(cats).sort(function(a,b){return cats[b]-cats[a]})[0];
    var seen={};TX.forEach(function(t){if(SPEND[t.kind]&&t.m<m)seen[t.mer]=1});
    var newMer={};list.forEach(function(t){if(!seen[t.mer]&&t.amt>0)newMer[t.mer]=(newMer[t.mer]||0)+t.amt});
    var firstMonth=i===0;
    var cards=el('div','cards');
    cards.appendChild(card('Spent',money(total),'vs typical month '+dt.t,{m:m},dt.cls));
    if(pm)cards.appendChild(card('vs '+ml(pm),dp.t,money(prev,false)+' in '+ml(pm),{m:pm},dp.cls));
    cards.appendChild(card('Transactions',String(list.length),list.length?'avg '+money(total/list.length)+' each':'',{m:m}));
    if(topCat)cards.appendChild(card('Biggest category',topCat,money(cats[topCat],false)+' · '+(100*cats[topCat]/Math.max(1,total)).toFixed(0)+'% of the month',{c:topCat,m:m}));
    var ot=match({k:'onetime',m:m});if(ot.length)cards.appendChild(card('One-time purchases',money(sum(ot)),'from '+Object.keys(ot.reduce(function(a,t){a[t.x.fund]=1;return a},{})).join(', ')+'; not in this month\'s total',{k:'onetime',m:m}));
    var fees=sum(match({k:'fee',m:m}));if(fees)cards.appendChild(card('Fees & interest',money(fees),'this month',{k:'fee',m:m},'up'));
    if(!firstMonth)cards.appendChild(card('New merchants',String(Object.keys(newMer).length),'first time in your statements',{goto:'mr-new'}));
    out.appendChild(cards);
    if(list.length){out.appendChild(el('h3',null,'Spending by day'));out.appendChild(dayBars(list,{m:m},m,'var(--s1)',true))}
    // category table
    var allCats={};Object.keys(cats).forEach(function(c){allCats[c]=1});
    var typC={};Object.keys(D.cats).forEach(function(c){var t=typical(match({c:c}));typC[c]=t;if(t>0.5)allCats[c]=1});
    var prevC={};prevList.forEach(function(t){prevC[t.cat]=(prevC[t.cat]||0)+t.amt});
    var hasBud=Object.keys(D.cats).some(function(c){return D.cats[c].b});
    var keys=Object.keys(allCats).sort(function(a,b){return (cats[b]||0)-(cats[a]||0)});
    out.appendChild(el('h3',null,'Categories this month'));
    var w=el('div','tw'),tb=el('table'),hd=el('thead'),hr=el('tr');
    var cols=['Category','This month','Typical month','vs typical',pm?ml(pm,true):'Last month'].concat(hasBud?['Budget']:[]);
    cols.forEach(function(c,k){hr.appendChild(el('th',k?'n':null,c))});hd.appendChild(hr);tb.appendChild(hd);var bd=el('tbody');
    keys.forEach(function(c){
      var r=el('tr');drillAttr(r,{c:c,m:m});var v=cats[c]||0,d=delta(v,typC[c]||0);
      r.appendChild(el('td',null,c));r.appendChild(el('td','n',money(v,false)));r.appendChild(el('td','n',money(typC[c]||0,false)));
      var dd=el('td','n '+d.cls,d.t);r.appendChild(dd);r.appendChild(el('td','n',money(prevC[c]||0,false)));
      if(hasBud){var b=(D.cats[c]||{}).b;var bt=b?(v>b+0.5?'▲ over by '+money(v-b,false):money(b-v,false)+' left'):'';r.appendChild(el('td','n'+(b&&v>b+0.5?' up':''),bt))}
      bd.appendChild(r);
    });
    tb.appendChild(bd);w.appendChild(tb);out.appendChild(w);
    out.appendChild(el('p','muted','Typical month is the median of your full months. ▲ means more spending than typical.'));
    // merchants, new merchants, largest
    var grid=el('div','mr-grid');
    var mer={},mc={};list.forEach(function(t){mer[t.mer]=(mer[t.mer]||0)+t.amt;mc[t.mer]=(mc[t.mer]||0)+1});
    function listBox(titleText,id,items){var b=el('div','mr-box');if(id)b.id=id;b.appendChild(el('h3',null,titleText));
      if(!items.length)b.appendChild(el('p','muted','None.'));
      items.forEach(function(it){var r=el('div','mr-row');drillAttr(r,it.f);r.appendChild(el('span',null,it.l));r.appendChild(el('span','n',it.v));b.appendChild(r)});return b}
    grid.appendChild(listBox('Top merchants',null,Object.keys(mer).sort(function(a,b){return mer[b]-mer[a]}).slice(0,8).map(function(k){
      return {l:titleCase(k)+(mc[k]>1?' ×'+mc[k]:''),v:money(mer[k],false),f:{mer:k,m:m}}})));
    if(!firstMonth)grid.appendChild(listBox('New merchants','mr-new',Object.keys(newMer).sort(function(a,b){return newMer[b]-newMer[a]}).slice(0,12).map(function(k){
      return {l:titleCase(k),v:money(newMer[k],false),f:{mer:k}}})));
    grid.appendChild(listBox('Largest transactions',null,list.slice().sort(function(a,b){return b.amt-a.amt}).slice(0,6).map(function(t){
      return {l:t.desc,v:money(t.amt,false),f:{id:t.id}}})));
    out.appendChild(grid);
    var all=el('button','btn ghost','All '+list.length+' transactions in '+ml(m));all.type='button';drillAttr(all,{m:m});out.appendChild(all);
  }
  sel.addEventListener('change',function(){renderMonth(sel.value)});
  $('mr-prev').addEventListener('click',function(){var i=D.months.indexOf(sel.value);if(i>0)renderMonth(D.months[i-1])});
  $('mr-next').addEventListener('click',function(){var i=D.months.indexOf(sel.value);if(i<D.months.length-1)renderMonth(D.months[i+1])});
  renderMonth(start);
})();
"""


def row_attrs(t):
    return (' data-id="%s" data-key="%s" data-desc="%s" data-why="%s" data-cat="%s"'
            % (esc(t["id"]), esc(learn_key(t["desc"])), esc(t["desc"]), esc(t.get("why", "")), esc(t["category"]))
            + drill(id=t["id"]))


def cat_cell(t, live):
    if not live or t["kind"] == "payment" or t["category"] == "Balance transfer" or t.get("spread_of") or t.get("reimb_of"):
        return esc(t["category"])
    return '<button type="button" class="chip" data-edit title="Change category">%s</button>' % esc(t["category"])


def rules_section(txns, live):
    L = live["learned"]

    def shown(c):
        return L["renames"].get(c, c)
    out = ['<h2 id="rules">Rules and saved choices</h2>',
           '<p class="muted">Which wins, from strongest: a choice for one transaction, a choice for a description, '
           'a rule, then the built-in guesses. Everything here is saved in <code>%s</code>.</p>' % esc(live["learned_path"]),
           '<form id="rule-form" class="controls rule-form"><input id="rule-match" placeholder="Description contains…" '
           'size="28" autocomplete="off"><select id="rule-cat" aria-label="Category"></select>'
           '<input id="rule-new" placeholder="New category name" hidden><button type="submit" class="btn">Add rule</button>'
           '<span id="rule-n" class="muted"></span></form><p id="rule-err" class="err"></p>'
           '<p class="muted">Matching ignores capitals. Start with <code>re:</code> for a regular expression. Adding a rule '
           'with the same text replaces the old one.</p>']
    applied = Counter(t["rule"] for t in txns if t.get("rule") and t["why"].startswith("rule"))
    descs = [norm_desc(t["desc"]) for t in txns]
    if L["rules"]:
        rows = [[esc(m), esc(shown(c)), str(sum(1 for d in descs if pat_match(m, d))), str(applied.get(m, 0)),
                 '<button type="button" class="link" data-del="rule" data-key="%s">Remove</button>' % esc(m)]
                for m, c in L["rules"]]
        out.append(html_table(["Description contains", "Category", "Matching", "Applied", ""], rows, num_cols={2, 3}))
        out.append('<p class="muted">Applied is lower than Matching when a stronger choice already sets those transactions.</p>')
    else:
        out.append('<p class="muted">No rules yet.</p>')
    if live["file_rules"]:
        out.append("<h3>From your rules file (edit that file to change these)</h3>")
        out.append(html_table(["Description contains", "Category", "Applied"],
                              [[esc(m), esc(c), str(applied.get(m, 0))] for m, c in live["file_rules"]], num_cols={2}))
    if L["renames"]:
        rows = [[esc(old), esc(new),
                 '<button type="button" class="link" data-del="rename" data-key="%s">Undo</button>' % esc(old)]
                for old, new in sorted(L["renames"].items())]
        out.append("<h3>Renamed or merged categories</h3>")
        out.append(html_table(["Original name", "Shown as", ""], rows))
    by_key = Counter(learn_key(t["desc"]) for t in txns)
    if L["descriptions"]:
        rows = [[esc(k), esc(shown(c)), str(by_key.get(k, 0)),
                 '<button type="button" class="link" data-del="description" data-key="%s">Remove</button>' % esc(k)]
                for k, c in sorted(L["descriptions"].items())]
        out.append('<details><summary>Choices for descriptions (%d)</summary>%s</details>'
                   % (len(rows), html_table(["Description", "Category", "Transactions", ""], rows, num_cols={2}, sortable=True)))
    by_id = {t["id"]: t for t in txns}
    if L["transactions"]:
        rows = []
        for i, c in sorted(L["transactions"].items()):
            t = by_id.get(i)
            rows.append([t["date"].isoformat() if t else "", esc(t["desc"]) if t else "(not in these statements)",
                         (money(t["amount"]), t["amount"]) if t else "", esc(shown(c)),
                         '<button type="button" class="link" data-del="transaction" data-key="%s">Remove</button>' % esc(i)])
        out.append('<details><summary>Choices for single transactions (%d)</summary>%s</details>'
                   % (len(rows), html_table(["Date", "Description", "Amount", "Category", ""], rows, num_cols={2})))
    return "".join(out)


EDIT_DIALOG = """
<dialog id="edit"><form method="dialog" class="dlg">
<h3>Change category</h3><p id="ed-desc" class="ed-desc"></p><p id="ed-why" class="muted"></p>
<label class="fld">Category <select id="ed-cat"></select></label>
<input id="ed-new" placeholder="New category name" hidden>
<fieldset><legend>Apply to</legend>
<label><input type="radio" name="scope" value="description" checked> All <span id="ed-n"></span> transaction(s) with this description, now and in future statements</label>
<label><input type="radio" name="scope" value="one"> Only this transaction</label></fieldset>
<p id="ed-err" class="err"></p>
<div class="btns"><button type="button" class="btn ghost" id="ed-cancel">Cancel</button><button type="submit" class="btn" id="ed-save">Save</button></div>
</form></dialog>
"""


def large_section(R, txns, live):
    full_tot = [R["month_total"].get(m, 0.0) for m in R["full"]]
    big = max(300.0, 0.25 * statistics.median(full_tot)) if full_tot else 300.0
    onetime = [t for t in txns if t["kind"] == "onetime"]
    spread = [t for t in txns if t["kind"] == "spread"]
    cands = sorted((t for t in txns if t["kind"] == "charge" and not t.get("spread_of") and t["amount"] >= big),
                   key=lambda t: -t["amount"])
    out = ['<h2 id="large">Large and one-time purchases</h2>',
           '<p class="muted">A big purchase can be <b>spread</b> over the months it covers (a yearly membership counted '
           'a month at a time), or set aside as <b>one-time</b>: paid from savings or a sinking fund, and kept out of '
           'averages, budgets and month totals. %s</p>' % ("Click a purchase to choose." if live else
                                                           "Choose this in the app (run budget.py without --static).")]
    if onetime:
        funds = defaultdict(list)
        for t in onetime:
            funds[t["fund"]].append(t)
        out.append("<h3>One-time purchases by fund</h3>")
        out.append(html_table(["Fund", "Purchases", "Total"],
                              [[esc(f), str(len(l)), (money(sum(t["amount"] for t in l)), sum(t["amount"] for t in l))]
                               for f, l in sorted(funds.items())], num_cols={1, 2}))
        out.append(html_table(["Date", "Description", "Category", "Fund", "Amount (paid back shown as minus)"],
                              [{"attrs": drill(id=t["id"]), "cells": [t["date"].isoformat(), esc(t["desc"]), esc(t["category"]),
                                                                      esc(t["fund"]), (money(t["amount"]), t["amount"])]}
                               for t in onetime], num_cols={4}))
    if spread:
        out.append("<h3>Spread over several months</h3>")
        out.append(html_table(["Date", "Description", "Category", "Amount", "Months", "Per month", "Counted so far",
                               "Still to come"],
                              [{"attrs": drill(id=t["id"]),
                                "cells": [t["date"].isoformat(), esc(t["desc"]), esc(t["category"]), (money(t["amount"]), t["amount"]),
                                          str(t["treat"]["months"]),
                                          money((t["amount"] - t.get("reimbursed", 0)) / t["treat"]["months"]),
                                          (money(t["counted"]), t["counted"]),
                                          (money(t["amount"] - t.get("reimbursed", 0) - t["counted"]),
                                           t["amount"] - t.get("reimbursed", 0) - t["counted"])]}
                               for t in spread], num_cols={3, 4, 5, 6, 7}))
        out.append('<p class="muted">Still to come: the months after your latest statement. They are not counted yet. '
                   'Money paid back separately is taken off before spreading.</p>')
    out.append("<h3>Large purchases counted as regular spending (%s or more)</h3>" % money(big, False))
    if cands:
        out.append(html_table(["Date", "Description", "Category", "Amount"],
                              [{"attrs": drill(id=t["id"]), "cells": [t["date"].isoformat(), esc(t["desc"]), esc(t["category"]),
                                                                      (money(t["amount"]), t["amount"])]} for t in cands],
                              num_cols={3}, sortable=True))
    else:
        out.append('<p class="muted">None.</p>')
    return "".join(out)


def refunds_section(txns, meta, live):
    charges = [t for t in txns if t.get("pair") and t["amount"] > 0 and not t.get("spread_of")]
    by_id = {t["id"]: t for t in txns}
    hide = meta.get("hide_refunded", True)
    out = ['<h2 id="refunds">Refunded and paid-back purchases</h2>']
    total = sum(t["amount"] for t in charges)
    if live:
        out.append('<label class="toggle"><input type="checkbox" id="hide-ref"%s> Hide purchases that were fully '
                   'refunded or paid back</label>' % (" checked" if hide else ""))
    back = [t for t in txns if t.get("reimbursed") and not t.get("spread_of")]
    if back:
        tot = sum(t["reimbursed"] for t in back)
        out.append("<h3>Paid back outside your card</h3>")
        out.append('<p class="muted">%d purchase(s), %s paid back in total, counted in each purchase\'s month. %s</p>'
                   % (len(back), money(tot), "Open a purchase to change this." if live else ""))
        out.append(html_table(["Date", "Description", "Category", "Amount", "Paid back", "Note"],
                              [{"attrs": drill(id=t["id"]),
                                "cells": [t["date"].isoformat(), esc(t["desc"]), esc(t["category"]), (money(t["amount"]), t["amount"]),
                                          (("in full" if t["reimbursed"] >= t["amount"] - 0.005 else money(t["reimbursed"])),
                                           t["reimbursed"]), esc(t.get("reimb_note", ""))]} for t in back],
                              num_cols={3, 4}, sortable=True))
    elif live:
        out.append('<p class="muted">Paid back by someone outside your card (Venmo, cash, an employer)? Open the purchase '
                   'and use <b>Paid back outside your card</b>.</p>')
    if not charges:
        out.append('<p class="muted">No purchase was refunded in full on your card. (A refund is matched to an earlier '
                   'purchase of exactly the same amount from the same merchant, within %d days.)</p>' % REFUND_WINDOW_DAYS)
        return "".join(out)
    out.append("<h3>Refunded on your card</h3>")
    out.append('<p class="muted">%d purchase(s) totaling %s were refunded in full. %s A refund is matched to an '
               'earlier purchase of exactly the same amount from the same merchant, within %d days. Partial refunds '
               'stay in spending.</p>'
               % (len(charges), money(total),
                  "They and their refunds are hidden from spending, charts and the transaction list." if hide else
                  "They are shown as a charge and a refund, which cancel out.", REFUND_WINDOW_DAYS))
    rows = []
    for t in sorted(charges, key=lambda t: t["date"]):
        r = by_id.get(t["pair"])
        rows.append({"attrs": drill(id=t["id"]),
                     "cells": [t["date"].isoformat(), esc(t["desc"]), esc(t["category"]), (money(t["amount"]), t["amount"]),
                               r["date"].isoformat() if r else ""]})
    out.append('<details><summary>Show the %d refunded purchases</summary>%s</details>'
               % (len(rows), html_table(["Purchased", "Description", "Category", "Amount", "Refunded on"], rows,
                                        num_cols={3}, sortable=True)))
    return "".join(out)


def build_report(res, txns, file_notes, skipped, warnings, meta, live=None):
    R = res
    full_set = set(R["full"])
    bufs, cur = defaultdict(list), ["head"]  # each section is written into its tab's buffer, then assembled in order

    def A(x):
        bufs[cur[0]].append(x)

    def tab(key):
        cur[0] = key

    A("<!DOCTYPE html><html lang=\"en\"><head><meta charset=\"utf-8\">")
    A("<meta http-equiv=\"Content-Security-Policy\" content=\"default-src 'none'; style-src 'unsafe-inline'; "
      "script-src 'unsafe-inline'; img-src data:%s\">" % ("; connect-src 'self'" if live else ""))
    A("<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\"><title>Spending summary</title>")
    A("<style>%s</style></head><body><main>" % CSS)
    sub = ("%s to %s &middot; %d statement file(s) &middot; generated %s on this computer, offline"
           % (R["first"].strftime("%b %d, %Y"), R["last"].strftime("%b %d, %Y"),
              sum(1 for f in file_notes if f["rows"]), dt.datetime.now().strftime("%b %d, %Y %H:%M")))
    tab("overview")
    if live:
        A("<p class=\"note live\">Click any category in <a href=\"#review\">Needs review</a> or "
          "<a href=\"#all\">All transactions</a> to change it, or add rules under <a href=\"#rules\">Rules</a>. "
          "Changes save immediately.</p>")
    unc = sum(1 for t in txns if t["category"] == "Uncategorized")
    if unc:
        A("<p class=\"note\">%d transaction(s) have no category. They are listed under <a href=\"#review\">Needs review</a>.</p>" % unc)

    review_n = sum(1 for t in txns if t["review"] and t["kind"] in ("charge", "refund", "fee"))
    cards = [
        ("Total spending", money(R["total"]), "net of refunds, %d months" % len(R["months"]), drill()),
        ("Average month", money(R["avg_month"], False), "over %d full month(s)" % len(R["full"]), drill()),
        ("Recurring charges", money(R["recurring_monthly"], False) + "/mo", "%d detected" % len(R["recurring"]),
         ' data-goto="rec" role="button" tabindex="0"'),
        ("Fees &amp; interest", money(R["fees_total"]), "%d charge(s)" % len(R["fees"]), drill(k="fee")),
        ("Refunds &amp; credits", money(R["refunds_total"]), "already subtracted", drill(k="refund")),
        ("Needs review", str(review_n), "transactions to confirm", drill(rev=1)),
    ]
    onetime_total = sum(t["amount"] for t in txns if t["kind"] == "onetime")
    if onetime_total:
        cards[0] = ("Total spending", money(R["total"]), "net of refunds, %d months; one-time purchases not included"
                    % len(R["months"]), drill())
        cards.insert(1, ("One-time purchases", money(onetime_total), "from sinking funds; not in averages", drill(k="onetime")))
    if R["income"]:
        rem = R["income"] - R["avg_month"]
        cards.insert(2, ("Share of income", pct(R["avg_month"] / R["income"]),
                         "%s/mo left after card spending" % money(rem, False), ""))
    A("<div class=\"cards\">")
    for k, v, d, attrs in cards:
        A("<div class=\"card%s\"%s><div class=\"k\">%s</div><div class=\"v\">%s</div><div class=\"d\">%s</div></div>"
          % (" click" if attrs else "", attrs, k, v, esc(d)))
    A("</div>")
    A("<p class=\"hint-click\">Click any card, bar, chart segment or table row to see the transactions behind it.</p>")

    # Month review (filled in by REPORT_JS from the embedded data)
    tab("month")
    A("<h2 id=\"mrev\">Month review</h2><div class=\"controls mr-controls\"><button type=\"button\" class=\"btn ghost\" "
      "id=\"mr-prev\" aria-label=\"Previous month\">\u2039</button><select id=\"mr-sel\" aria-label=\"Month\"></select>"
      "<button type=\"button\" class=\"btn ghost\" id=\"mr-next\" aria-label=\"Next month\">\u203a</button></div>"
      "<div id=\"mr-body\"><p class=\"muted\">Loading\u2026</p></div>")
    tab("overview")
    if R["income"]:
        A("<p class=\"note\">Income-based figures only count card spending. Rent, loans, transfers and anything paid "
          "from checking or cash is not included, so the amount left over is <b>not</b> your savings.</p>")

    # Budget
    budgeted = [r for r in R["cat_rows"] if r["budget"]]
    if budgeted or live:
        A("<h2 id=\"budget\">Budget: %s</h2>" % month_label(R["last_full"]))
    if budgeted:
        A(html_budget(budgeted, R["last_full"]))
        tb, ta = sum(r["budget"] for r in budgeted), sum(r["last"] for r in budgeted)
        A("<p class=\"muted\">%s, the latest full month: %s spent of %s budgeted across %d %s. "
          "Averages per month are in the category table below.</p>"
          % (month_label(R["last_full"]), money(ta, False), money(tb, False), len(budgeted),
             "category" if len(budgeted) == 1 else "categories"))
    elif live:
        A("<p class=\"muted\">No budgets yet. Set a monthly budget for any category under "
          "<a href=\"#catset\">Categories and budgets</a>.</p>")

    # Categories
    colors = cat_colors(R)
    A("<h2 id=\"cat\">Spending by category</h2>")
    A(html_hbar([(r["category"], r["avg"],
                  "%s: average per full month (%s total, %d transactions). Click for details." % (r["category"], money(r["total"]), r["count"]),
                  r["category"]) for r in sorted(R["cat_rows"], key=lambda r: -r["avg"]) if r["avg"] > 0][:16]))
    A("<p class=\"muted\">Bars show the average per full month. Click a bar for its trend, merchants and transactions. The <b>budget baseline</b> is your typical (median) "
      "month rounded up to $10. It describes what you already spend, not a target. Lower it where you want to cut back.</p>")
    hdr = ["Category", "Group", "Total", "Share", "Avg / month", "Typical month", "Budget baseline", "Txns"]
    if budgeted:
        hdr.insert(7, "Your budget")
    if R["income"]:
        hdr.append("% of income")
    rows = []
    for r in R["cat_rows"]:
        row = [esc(r["category"]), '<span class="tag">%s</span>' % r["group"],
               (money(r["total"]), r["total"]), (pct(r["share"]), r["share"]),
               (money(r["avg"]), r["avg"]), (money(r["median"]), r["median"]),
               (money(r["baseline"], False), r["baseline"]), (str(r["count"]), r["count"])]
        if budgeted:
            row.insert(7, (money(r["budget"], False), r["budget"]) if r["budget"] else ("", 0))
        if R["income"]:
            row.append((pct(r["pct_income"]), r["pct_income"]))
        rows.append({"attrs": drill(c=r["category"]), "cells": row})
    A(html_table(hdr, rows, num_cols=set(range(2, len(hdr))), sortable=True))
    g = R["groups"]
    gt = sum(g.values()) or 1
    A("<h3>Essential vs discretionary (average month)</h3>")
    A(html_split([(k, g.get(k, 0.0), c) for k, c in
                  (("Essential", "var(--s1)"), ("Discretionary", "var(--s2)"), ("Other", "var(--sother)"))]))
    A(html_table(["Group", "Avg / month", "Share"],
                 [{"attrs": drill(g=k), "cells": [k, (money(g.get(k, 0)), g.get(k, 0)), (pct(g.get(k, 0) / gt), g.get(k, 0) / gt)]}
                  for k in ("Essential", "Discretionary", "Other")], num_cols={1, 2}))
    A("<p class=\"muted\">Essential: %s. Discretionary: %s. Other: %s. %s</p>"
      % tuple([esc(", ".join(r["category"] for r in R["cat_rows"] if r["group"] == gname) or "none")
               for gname in GROUPS] +
              ["Change a category's group under <a href=\"#catset\">Categories and budgets</a>." if live else
               "Change groups in the app (run budget.py without --static)."]))
    fixed = R["recurring_monthly"]
    A("<p>Fixed (recurring) charges: about <b>%s/month</b>; everything else (variable): about <b>%s/month</b>.</p>"
      % (money(fixed, False), money(max(0.0, R["avg_month"] - fixed), False)))

    # Months
    tab("trends")
    A("<h2 id=\"month\">Month by month</h2>")
    A(svg_stacked_months(R, colors))
    A("<p class=\"muted\">Each column stacks that month's spending by category; the number on top is the month's total "
      "after refunds. Hover for amounts; click a color or a column for details.%s</p>"
      % (" * Faded columns are partial months, left out of averages." if R["partial"] else ""))
    A("<h3>Category by month</h3><p class=\"muted\">Darker cells mean more spending in that category that month.</p>")
    top_cats = [c for c in R["cats"]][:12]
    cell_max = max([R["cat_month"][c].get(m, 0.0) for c in top_cats for m in R["months"]] + [1.0])
    out = ['<div class="tw"><table><thead><tr><th>Category</th>']
    out += ['<th class="n"><span%s>%s%s</span></th>' % (drill(m=m), month_label(m, True), "*" if m not in full_set else "")
            for m in R["months"]]
    out.append("</tr></thead><tbody>")
    for c in top_cats:
        out.append('<tr><td%s>%s</td>' % (tip_attrs(money(sum(R["cat_month"][c].values())),
                                                    "%s, all months. Click for details." % c, c), esc(c)))
        for m in R["months"]:
            v = R["cat_month"][c].get(m, 0.0)
            a = 0.06 + 0.84 * v / cell_max if v > 0 else 0.0
            out.append('<td class="n hm" style="--a:%.2f"%s>%s</td>' % (a, drill(c=c, m=m), money(v, False)))
        out.append("</tr>")
    out.append("<tr><td><b>Total</b></td>%s</tr></tbody></table></div>"
               % "".join('<td class="n"%s><b>%s</b></td>' % (drill(m=m), money(R["month_total"].get(m, 0.0), False))
                         for m in R["months"]))
    A("".join(out))

    # Recurring
    A("<h2 id=\"rec\">Recurring charges and subscriptions</h2>")
    if R["recurring"]:
        rows = []
        for r in R["recurring"]:
            ch = ""
            if r["change"]:
                ch = '<span class="up">up from %s to %s</span>' % (money(r["change"][0]), money(r["change"][1]))
            rows.append({"attrs": drill(mer=r["merchant"]),
                         "cells": [esc(r["merchant"].title()), esc(r["category"]), r["frequency"],
                                   (money(r["typical"]), r["typical"]), (money(r["monthly"]), r["monthly"]),
                                   (money(r["annual"], False), r["annual"]), (str(r["count"]), r["count"]),
                                   r["last"].isoformat(), ch]})
        A(html_table(["Merchant", "Category", "Frequency", "Typical charge", "Per month", "Per year",
                      "Times seen", "Last charged", "Price change"], rows, num_cols={3, 4, 5, 6}, sortable=True))
        A("<p class=\"muted\">Detected from charges that repeat at a regular interval with a similar amount. "
          "Subscriptions billed through Apple, Google or PayPal may show up under those names.</p>")
    else:
        A("<p class=\"muted\">No regular repeating charges found. You need at least 2 to 3 months of data.</p>")

    # Merchants
    A("<h2 id=\"merch\">Top merchants</h2><h3>By amount</h3>")
    A(html_hbar([(r["merchant"].title(), r["total"],
                  "%s: total over the period, %d purchase(s), mostly %s. Click for details."
                  % (r["merchant"].title(), r["count"], r["category"]),
                  {"mer": r["merchant"]}) for r in R["top_total"] if r["total"] > 0]))
    A(html_table(["Merchant", "Category", "Total", "Purchases", "Avg purchase"],
                 [{"attrs": drill(mer=r["merchant"]),
                   "cells": [esc(r["merchant"].title()), esc(r["category"]), (money(r["total"]), r["total"]),
                             (str(r["count"]), r["count"]),
                             (money(r["total"] / r["count"]) if r["count"] else "-", (r["total"] / r["count"]) if r["count"] else 0)]}
                  for r in R["top_total"]], num_cols={2, 3, 4}, sortable=True))
    A("<h3>By number of visits</h3>")
    A(html_table(["Merchant", "Category", "Purchases", "Total"],
                 [{"attrs": drill(mer=r["merchant"]),
                   "cells": [esc(r["merchant"].title()), esc(r["category"]), (str(r["count"]), r["count"]),
                             (money(r["total"]), r["total"])]} for r in R["top_count"]], num_cols={2, 3}, sortable=True))

    # Fees
    tab("checks")
    A("<h2 id=\"fees\">Fees and interest</h2>")
    if R["fees"]:
        A(html_table(["Date", "Description", "Amount", "File"],
                     [{"attrs": drill(id=t["id"]),
                       "cells": [t["date"].isoformat(), esc(t["desc"]), (money(t["amount"]), t["amount"]), esc(t["source"])]}
                      for t in R["fees"]], num_cols={2}))
        A("<p><b>Total: %s.</b> Interest charges mean a balance was carried over from a previous month.</p>" % money(R["fees_total"]))
    else:
        A("<p>No interest or card fees found.</p>")

    # Checks
    tab("adjust")
    A(large_section(R, txns, live))
    A(refunds_section(txns, meta, live))
    tab("checks")

    A("<h2 id=\"check\">Things to check</h2>")
    if R["dups"]:
        A("<h3>Possible duplicate charges</h3><p class=\"muted\">Same merchant, same amount, same day, same file. "
          "Some are legitimate (two separate purchases).</p>")
        rows = []
        for grp in R["dups"]:
            t = grp[0]
            rows.append({"attrs": drill(mer=t["merchant"], m=ym(t["date"])),
                         "cells": [t["date"].isoformat(), esc(t["desc"]), (money(t["amount"]), t["amount"]), str(len(grp)),
                                   esc(t["source"])]})
        A(html_table(["Date", "Description", "Amount", "Times", "File"], rows, num_cols={2, 3}))
    if R["spikes"]:
        A("<h3>Unusual months</h3><ul>%s</ul>" % "".join("<li>%s</li>" % esc(s) for s in R["spikes"]))
    A("<h3>Largest single charges</h3>")
    A(html_table(["Date", "Description", "Category", "Amount"],
                 [{"attrs": drill(id=t["id"]),
                   "cells": [t["date"].isoformat(), esc(t["desc"]), esc(t["category"]), (money(t["amount"]), t["amount"])]}
                  for t in R["largest"]], num_cols={3}))

    # Review
    tab("tx")
    A("<h2 id=\"review\">Needs review</h2>")
    rv = [t for t in txns if t["review"] and t["kind"] in ("charge", "refund", "fee")]
    if rv:
        A("<p class=\"muted\">These are guessed or uncategorized. They are also saved in <code>review.csv</code>. %s</p>"
          % ("Click a category to confirm or change it." if live else "Fix them as described under Data notes."))
        A(html_table(["Date", "Description", "Amount", "Category (guess)", "Why"],
                     [{"attrs": row_attrs(t),
                       "cells": [t["date"].isoformat(), esc(t["desc"]), (money(t["amount"]), t["amount"]),
                                 cat_cell(t, live), esc(t["review"])]}
                      for t in sorted(rv, key=lambda t: -abs(t["amount"]))], num_cols={2}, sortable=True))
    else:
        A("<p>Nothing flagged.</p>")

    # All transactions
    A("<h2 id=\"all\">All transactions</h2>")
    cats_all = sorted({t["category"] for t in txns})
    A("<div class=\"controls\"><input id=\"q\" placeholder=\"Search description\" size=\"30\">"
      "<select id=\"catf\"><option value=\"\">All categories</option>%s</select>"
      "<select id=\"monf\"><option value=\"\">All months</option>%s</select><span id=\"vis\" class=\"muted\"></span></div>"
      % ("".join('<option value="%s">%s</option>' % (esc(c), esc(c)) for c in cats_all),
         "".join('<option value="%s">%s</option>' % (m, month_label(m)) for m in reversed(R["months"]))))
    rows = []
    for t in txns:
        if t["kind"] == "refunded":
            continue  # fully refunded purchases (and their refunds) are hidden; see Refunded purchases
        sp = "1" if t["kind"] in ("charge", "refund", "fee") else "0"
        rows.append({"attrs": row_attrs(t) + ' data-spend="%s" data-amt="%.2f" data-month="%s"' % (sp, t["amount"], ym(t["date"])),
                     "cells": [(t["date"].isoformat(), t["date"].isoformat()), esc(t["desc"]), cat_cell(t, live),
                               (money(t["amount"]), t["amount"]),
                               esc("share " + t["share"] if t.get("spread_of") else t["kind"]), esc(t["source"])]})
    A(html_table(["Date", "Description", "Category", "Amount", "Kind", "File"], rows, num_cols={3}, sortable=True, tid="txns"))
    A("<p class=\"muted\">Kind: charge, refund, fee and share (a month's part of a spread purchase) count as spending. "
      "Payment (paying the card), spread (the original purchase), one-time and excluded rows do not.%s</p>" % ("" if live else " To change categories or add rules from this page, run budget.py with "
                              "<code>--serve</code>."))
    if live:
        tab("settings")
        A(categories_section(R))
        A(rules_section(txns, live))

    # Data notes
    tab("checks")
    A("<h2 id=\"data\">Data notes</h2>")
    for w in warnings:
        A("<div class=\"note\">%s</div>" % esc(w))
    A(html_table(["File", "Format", "Rows", "From", "To", "Notes"],
                 [[esc(f["file"]), esc(f["format"]), str(f["rows"]), f["first"].isoformat() if f["first"] else "",
                   f["last"].isoformat() if f["last"] else "", esc(f["note"])] for f in file_notes], num_cols={2}))
    for p, why in skipped:
        A("<div class=\"note\">Skipped %s: %s</div>" % (esc(p.name), esc(why)))
    A("<ul><li>%d card payments (%s) were left out so the same money isn't counted twice.</li>"
      % (meta["payments_n"], money(meta["payments_total"])))
    A("<li>%d duplicate rows from overlapping files were removed.</li>" % meta["dupes_removed"])
    if meta["overrides_n"]:
        A("<li>%d categories were set from your overrides file.</li>" % meta["overrides_n"])
    A("<li>Categories are guessed from merchant names. Check the review list before relying on any one category.</li></ul>")
    A("<h3>Fixing categories</h3><p>%s</p>"
      % ("Click any category in this page to change it, add rules under <a href=\"#rules\">Rules</a>, and rename, "
         "group or budget categories under <a href=\"#catset\">Categories and budgets</a>." if live else
         "Open this folder in the app (run <code>python3 budget.py</code> without <code>--static</code>) to change "
         "categories, add rules and set budgets."))
    A("<p class=\"muted\">budget.py v%s. This page loads nothing from the internet.</p>" % VERSION)
    tab("tail")
    A("</main>")
    A(DRAWER_HTML)
    A('<script type="application/json" id="report-data">%s</script>'
      % json.dumps(report_data(R, txns, colors, live), separators=(",", ":")).replace("</", "<\\/"))
    if live:
        cfg = json.dumps({"token": live["token"], "cats": live["cats"]}).replace("</", "<\\/")
        A(EDIT_DIALOG)
        A('<script type="application/json" id="live-cfg">%s</script>' % cfg)
        A("<script>%s%s%s</script></body></html>" % (JS, REPORT_JS, LIVE_JS))
    else:
        A("<script>%s%s</script></body></html>" % (JS, REPORT_JS))

    tabs = [("overview", "Overview"), ("month", "Month review"), ("trends", "Trends"), ("tx", "Transactions"),
            ("adjust", "Big purchases &amp; refunds"), ("checks", "Checks &amp; notes")]
    if live:
        tabs.append(("settings", "Settings"))
    review_badge = ' <span class="badge">%d</span>' % review_n if review_n else ""
    bar = ['<header class="topbar"><div class="tb-row"><div class="tb-title"><h1>Spending summary</h1>'
           '<span class="sub">%s</span></div>%s</div>'
           '<nav class="tabs" role="tablist" aria-label="Sections">' % (sub, '<a class="tb-link" href="/?pick=1">Open another folder</a>' if live else "")]
    for key, label in tabs:
        bar.append('<button type="button" role="tab" id="tabbtn-%s" aria-controls="tab-%s" aria-selected="false" '
                   'tabindex="-1" data-tab="%s">%s%s</button>' % (key, key, key, label, review_badge if key == "tx" else ""))
    bar.append('</nav><div class="subnav" id="subnav" aria-label="On this page"></div></header>')
    out = bufs["head"] + bar
    for key, _ in tabs:
        out.append('<section class="tab" id="tab-%s" role="tabpanel" aria-labelledby="tabbtn-%s">' % (key, key))
        out += bufs[key]
        out.append("</section>")
    return "".join(out + bufs["tail"])


def safe_cell(v):
    """Stop spreadsheet apps from running text as a formula (=, +, -, @ at the start)."""
    v = str(v)
    return "'" + v if v[:1] in ("=", "+", "-", "@", "\t", "\r") else v


def write_csvs(out_dir, txns, res):
    cols = ["id", "date", "description", "merchant", "amount", "category", "auto_category", "kind",
            "needs_review", "source_file"]

    def row(t):
        return [t["id"], t["date"].isoformat(), safe_cell(t["desc"]), safe_cell(t["merchant"].title()),
                "%.2f" % t["amount"], safe_cell(t["category"]), safe_cell(t["auto_category"]), t["kind"],
                t["review"], safe_cell(t["source"])]

    with open(out_dir / "transactions.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(cols)
        for t in txns:
            w.writerow(row(t))
    with open(out_dir / "review.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(cols)
        for t in txns:
            if t["review"] and t["kind"] in ("charge", "refund", "fee"):
                w.writerow(row(t))
    with open(out_dir / "monthly_by_category.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["category"] + res["months"] + ["total", "avg_per_full_month", "budget_baseline"])
        for r in res["cat_rows"]:
            c = r["category"]
            w.writerow([safe_cell(c)] + ["%.2f" % res["cat_month"][c].get(m, 0.0) for m in res["months"]]
                       + ["%.2f" % r["total"], "%.2f" % r["avg"], "%d" % r["baseline"]])
        w.writerow(["TOTAL"] + ["%.2f" % res["month_total"].get(m, 0.0) for m in res["months"]]
                   + ["%.2f" % res["total"], "%.2f" % res["avg_month"], ""])


RULES_TEMPLATE = {
    "_help": [
        "rules: checked before the built-in categories. 'match' is case-insensitive text found in the",
        "  description; start it with 're:' to use a regular expression. Category can be any name you like,",
        "  or EXCLUDE to leave matching rows out entirely.",
        "exclude: descriptions to leave out (for example reimbursed work expenses).",
        "essential_categories: which categories count as Essential in the report.",
    ],
    "rules": [
        {"match": "TRADER JOE", "category": "Groceries"},
        {"match": "re:^SQ \\*BLUE BOTTLE", "category": "Dining"},
        {"match": "EXAMPLE LANDLORD LLC", "category": "Housing"},
    ],
    "exclude": ["EXAMPLE WORK CONFERENCE (REIMBURSED)"],
    "essential_categories": DEFAULT_ESSENTIALS + ["Housing"],
}


class BudgetError(Exception):
    """A problem to show the person (in the page, or in the terminal with --static)."""


def uncategorized_groups(txns):
    """Descriptions still needing a category, most transactions first: [(key, [txns])]."""
    groups = defaultdict(list)
    for t in txns:
        if t["category"] == "Uncategorized":
            groups[learn_key(t["desc"])].append(t)
    for lst in groups.values():
        lst.sort(key=lambda t: t["date"])
    return sorted(groups.items(), key=lambda kv: (-len(kv[1]), -sum(abs(t["amount"]) for t in kv[1]), kv[0]))


def load_folder(folder, args, income, user_rules, excludes, essentials, learned_path, quiet=True):
    """Read every statement in folder and categorize it. Returns (ctx, overrides_n)."""
    if not folder.is_dir():
        raise BudgetError("Folder not found: %s" % folder)
    out_dir = Path(args.out).expanduser() if args.out else folder / OUTPUT_DIR_NAME
    check_out_dir(out_dir, folder)
    try:
        learned = load_learned(learned_path)
    except (OSError, ValueError, AttributeError) as e:
        raise BudgetError("Could not read learned categories file %s: %s" % (learned_path, e))
    files, skipped = collect_files(folder, out_dir)
    if not files:
        raise BudgetError("No .csv, .ofx, .qfx or .pdf statement files found in %s" % folder)
    if not quiet:
        print("Reading %d file(s) from %s" % (len(files), folder))
    per_file, file_notes = load_all(files, folder, args)
    if not quiet:
        for f in file_notes:
            print("  %-40s %5d rows  %s" % (f["file"][:40], f["rows"], f["note"]))
        for p, why in skipped:
            print("  %-40s skipped: %s" % (p.name[:40], why))
    if not per_file:
        raise BudgetError("No transactions could be read from %s. CSV exports from the card issuer's website "
                          "work best." % folder)
    txns, dupes_removed = dedupe(per_file)
    for t in txns:
        t["merchant"] = merchant_key(t["desc"])
    txns.sort(key=lambda t: (t["date"], norm_desc(t["desc"]), t["amount"]))
    assign_ids(txns)
    file_overrides = {}
    if args.overrides:
        try:
            file_overrides = load_overrides(args.overrides)
        except OSError as e:
            raise BudgetError("Could not read overrides file: %s" % e)
    overrides_n = categorize(txns, user_rules, excludes, learned, file_overrides)
    ctx = {"folder": folder, "txns": txns, "file_notes": file_notes, "skipped": skipped, "income": income,
           "user_rules": user_rules, "excludes": excludes, "essentials": essentials, "learned": learned,
           "learned_path": learned_path, "file_overrides": file_overrides, "dupes_removed": dupes_removed,
           "out_dir": out_dir}
    return ctx, overrides_n


def main(argv=None):
    ap = argparse.ArgumentParser(
        prog="budget.py",
        description="Summarize credit card statements into a local spending report. Runs on this computer only.",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="Examples:\n  python3 budget.py                         (opens the app; pick a folder there)\n"
               "  python3 budget.py ~/Documents/Statements   (opens the app on that folder)\n"
               "  python3 budget.py ~/Documents/Statements --static   (write report files only)\n"
               "  python3 budget.py --init-rules rules.json")
    ap.add_argument("folder", nargs="?", help="folder containing statement files (.csv, .ofx, .qfx, .pdf)")
    ap.add_argument("--out", help="output folder (default: <folder>/%s); must be new, empty, or this "
                                  "folder's own earlier report" % OUTPUT_DIR_NAME)
    ap.add_argument("--income", type=float, help="monthly take-home pay, for %% of income figures")
    ap.add_argument("--rules", help="JSON rules file (create one with --init-rules)")
    ap.add_argument("--overrides", help="edited transactions.csv whose category column should win")
    ap.add_argument("--learned", help="JSON file of your category choices and rules "
                                      "(default: %s next to budget.py)" % LEARNED_FILE_NAME)
    ap.add_argument("--purchases-sign", choices=["auto", "positive", "negative"], default="auto",
                    help="how purchases appear in single-amount CSV/OFX files (default: auto-detect per file)")
    ap.add_argument("--dayfirst", action="store_true", help="dates are DD/MM/YYYY instead of MM/DD/YYYY")
    ap.add_argument("--init-rules", metavar="PATH", help="write a starter rules file and exit")
    ap.add_argument("--static", action="store_true",
                    help="no app: just write the report files (stops if any description still needs a category)")
    ap.add_argument("--open", action="store_true", help="with --static, open report.html when done")
    ap.add_argument("--serve", action="store_true", help=argparse.SUPPRESS)  # the app is now the default
    ap.add_argument("--port", type=int, default=8765, help="port for the app (default 8765)")
    ap.add_argument("--no-browser", action="store_true", help="don't open a browser window for the app")
    ap.add_argument("--version", action="version", version="%(prog)s " + VERSION)
    args = ap.parse_args(argv)

    if args.init_rules:
        p = Path(args.init_rules).expanduser()
        if p.exists():
            sys.exit("Not overwriting existing file: %s" % p)
        p.write_text(json.dumps(RULES_TEMPLATE, indent=2), encoding="utf-8")
        print("Wrote starter rules file: %s" % p)
        return 0

    user_rules, excludes, essentials = [], [], set(DEFAULT_ESSENTIALS)
    if args.rules:
        try:
            user_rules, excludes, essentials = load_rules(args.rules)
        except (OSError, ValueError, KeyError) as e:
            sys.exit("Could not read rules file: %s" % e)
    learned_path = (Path(args.learned).expanduser() if args.learned
                    else Path(__file__).resolve().with_name(LEARNED_FILE_NAME))
    folder = Path(args.folder.strip().strip("'\"")).expanduser() if args.folder else None
    rules_cfg = (user_rules, excludes, essentials, learned_path)

    if not args.static:
        app = App(args, rules_cfg)
        if folder:
            try:
                app.open_folder(str(folder), args.income)
            except BudgetError as e:
                app.error = str(e)
        return serve(app, args.port, open_browser=not args.no_browser)

    if not folder:
        ap.print_help()
        return 1
    try:
        ctx, overrides_n = load_folder(folder, args, args.income, *rules_cfg, quiet=False)
    except BudgetError as e:
        sys.exit(str(e))
    groups = uncategorized_groups(ctx["txns"])
    if groups:
        sys.exit("%d description(s) still need a category. Run without --static to answer them in the browser."
                 % len(groups))
    res, warnings, meta = summarize(ctx, overrides_n)
    if res is None:
        sys.exit("No spending transactions found (only payments or excluded rows).")
    try:
        report = write_outputs(ctx, res, warnings, meta)
    except BudgetError as e:
        sys.exit(str(e))

    txns = ctx["view"]
    payments = [t for t in txns if t["kind"] == "payment"]
    review_n = sum(1 for t in txns if t["review"] and t["kind"] in ("charge", "refund", "fee"))
    print()
    print("Period:            %s to %s (%d full month(s) used for averages)"
          % (res["first"], res["last"], len(res["full"])))
    print("Total spending:    %s   average month: %s" % (money(res["total"]), money(res["avg_month"])))
    print("Recurring:         %s/month across %d charges" % (money(res["recurring_monthly"]), len(res["recurring"])))
    print("Fees & interest:   %s" % money(res["fees_total"]))
    print("Payments skipped:  %d   duplicate rows removed: %d   needs review: %d"
          % (len(payments), ctx["dupes_removed"], review_n))
    for w in warnings:
        print("Note: " + w)
    print()
    print("Report: %s" % report)
    print("Also:   transactions.csv, review.csv, monthly_by_category.csv in %s" % ctx["out_dir"])
    if args.open:
        webbrowser.open(report.resolve().as_uri())
    return 0


def summarize(ctx, overrides_n):
    ctx["view"] = apply_adjustments(ctx["txns"], ctx["learned"])
    txns, file_notes = ctx["view"], ctx["file_notes"]
    res = analyze(txns, ctx["income"], ctx["essentials"], ctx["learned"]["categories"])
    if res is None:
        return None, [], {}
    warnings = mixed_format_overlap(file_notes)
    if res["missing"]:
        warnings.append("No transactions in: %s. A statement may be missing; these months are left out of averages."
                        % ", ".join(month_label(m) for m in res["missing"]))
    if res["partial"]:
        warnings.append("Partial month(s) left out of averages: %s." % ", ".join(month_label(m) for m in res["partial"]))
    if len(res["full"]) < 3:
        warnings.append("Less than 3 full months of data. Averages and recurring-charge detection are less reliable.")
    if any(f["format"] == "PDF" and f["rows"] for f in file_notes):
        warnings.append("PDF statements are read on a best-effort basis. Compare each PDF's row count and total "
                        "with the statement itself. CSV exports are more reliable.")
    bad = [f["file"] for f in file_notes if "WARNING" in f["note"]]
    if bad:
        warnings.append("What was read from %s does not match the statement's own totals (see the file notes "
                        "below). Totals for those months may be wrong; use CSV exports for them if possible."
                        % ", ".join(bad))
    warnings += statement_gaps(file_notes)
    if any("guessed from most rows" in f["note"] for f in file_notes):
        warnings.append("For at least one file, whether purchases are positive or negative was guessed. If its totals "
                        "look inverted, re-run with --purchases-sign positive or --purchases-sign negative.")

    payments = [t for t in txns if t["kind"] == "payment"]
    meta = {"payments_n": len(payments), "payments_total": -sum(t["amount"] for t in payments),
            "dupes_removed": ctx["dupes_removed"], "overrides_n": overrides_n, "essentials": ctx["essentials"],
            "hide_refunded": ctx["learned"]["settings"].get("hide_refunded", True)}
    return res, warnings, meta


def statement_gaps(file_notes):
    """Monthly PDF statements more than ~6 weeks apart mean one is probably missing."""
    closings = sorted({f["closing"] for f in file_notes if f.get("closing") and f["rows"]})
    out = []
    for a, b in zip(closings, closings[1:]):
        if (b - a).days > 45:
            out.append("A statement may be missing: one closed %s and the next %s, %d days later. Spending in "
                       "between is not counted." % (a.strftime("%b %d, %Y"), b.strftime("%b %d, %Y"), (b - a).days))
    return out


def check_out_dir(out_dir, folder):
    """Refuse to write into a folder that holds another statements folder's report (or other files)."""
    if not out_dir.exists():
        return
    if not out_dir.is_dir():
        raise BudgetError("Output path exists and is not a folder: %s" % out_dir)
    marker = out_dir / REPORT_MARKER
    src = None
    if marker.is_file():
        try:
            src = json.loads(marker.read_text(encoding="utf-8")).get("statements_folder")
        except (OSError, ValueError, AttributeError):
            src = None
    if src == str(folder.resolve()):
        return
    if src is None and out_dir.resolve() == (folder / OUTPUT_DIR_NAME).resolve():
        return  # this folder's own report from before markers existed
    if src is None and not any(out_dir.iterdir()):
        return  # empty folder
    raise BudgetError("Not writing to %s: it already holds %s. Pick a different --out folder, or delete that "
                      "folder first if you no longer need it."
                      % (out_dir, "the report for %s" % src if src else "other files"))


def write_outputs(ctx, res, warnings, meta):
    out_dir = ctx["out_dir"]
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / REPORT_MARKER).write_text(json.dumps({"statements_folder": str(ctx["folder"].resolve()),
                                                     "budget_py": VERSION}, indent=2), encoding="utf-8")
    report = out_dir / "report.html"
    report.write_text(build_report(res, ctx["view"], ctx["file_notes"], ctx["skipped"], warnings, meta), encoding="utf-8")
    write_csvs(out_dir, ctx["view"], res)
    return report


SETTINGS_FILE_NAME = "budget_settings.json"
STATEMENT_EXTS = (".csv", ".ofx", ".qfx", ".pdf")


def app_shell(title, body, cfg, script):
    return ("<!DOCTYPE html><html lang=\"en\"><head><meta charset=\"utf-8\">"
            "<meta http-equiv=\"Content-Security-Policy\" content=\"default-src 'none'; style-src 'unsafe-inline'; "
            "script-src 'unsafe-inline'; connect-src 'self'\">"
            "<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\"><title>%s</title>"
            "<style>%s%s</style></head><body>%s<script type=\"application/json\" id=\"app-cfg\">%s</script>"
            "<script>%s%s</script></body></html>"
            % (esc(title), CSS, APP_CSS, body, json.dumps(cfg).replace("</", "<\\/"), APP_JS_COMMON, script))


APP_CSS = """
.app{max-width:720px;margin:0 auto;padding:32px 20px 80px}.app h1{font-size:22px;margin:0 0 18px}
.panel{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:20px 22px;margin:0 0 16px}
.panel h2{border:0;margin:0 0 6px;padding:0;font-size:19px}.fld{display:block;margin:14px 0 4px;font-size:14px;color:var(--muted)}
.app input[type=text]{font:inherit;width:100%;padding:8px 10px;border:1px solid var(--line);border-radius:8px;background:var(--bg);color:var(--fg)}
.row{display:flex;gap:10px;align-items:center;flex-wrap:wrap;margin-top:14px}.grow{flex:1}
.dirs{list-style:none;margin:8px 0 0;padding:0;max-height:260px;overflow:auto;border:1px solid var(--line);border-radius:8px}
.dirs li{border-bottom:1px solid var(--line)}.dirs li:last-child{border-bottom:0}
.dirs button{all:unset;box-sizing:border-box;display:flex;justify-content:space-between;width:100%;padding:7px 12px;cursor:pointer;font-size:14px}
.dirs button:hover,.dirs button:focus-visible{background:var(--line)}.here{font-size:13px;color:var(--muted);overflow-wrap:anywhere;margin-top:12px}
.recent button{margin:4px 6px 0 0}.busy{opacity:.6;pointer-events:none}
.top{display:flex;justify-content:space-between;font-size:13px;color:var(--muted);margin-bottom:6px}
.progress{height:6px;border-radius:3px;background:var(--line);overflow:hidden;margin-bottom:18px}.progress i{display:block;height:100%;background:var(--bar);border-radius:3px}
.qdesc{font-size:20px;font-weight:600;margin:2px 0 4px;overflow-wrap:anywhere}.k{font-size:12px;color:var(--muted);text-transform:uppercase;letter-spacing:.04em}
.ex{width:100%;font-size:13px;margin:12px 0 4px}.ex td{padding:4px 0;border-bottom:1px solid var(--line)}.ex td.n{text-align:right}
.opts{display:flex;flex-wrap:wrap;gap:8px;margin:12px 0}.opt{font:inherit;font-size:14px;padding:7px 12px;border-radius:18px;border:1px solid var(--line);background:var(--bg);color:var(--fg);cursor:pointer}
.opt:hover,.opt:focus-visible{border-color:var(--bar);outline:none}.opt.first{border-color:var(--bar)}.opt.excl{border-style:dashed;color:var(--muted)}
.opt.new{border-color:var(--bar);color:var(--bar)}.opt.suggest{font-weight:600}.hint{font-size:13px;color:var(--muted);margin:8px 0 0}
kbd{font:12px ui-monospace,monospace;border:1px solid var(--line);border-radius:4px;padding:0 4px}
"""

APP_JS_COMMON = """
var CFG=JSON.parse(document.getElementById('app-cfg').textContent);
function $(id){return document.getElementById(id)}
function api(path,body){
  return fetch(path,{method:'POST',headers:{'Content-Type':'application/json','X-Token':CFG.token},body:JSON.stringify(body||{})})
    .then(function(r){return r.json().catch(function(){return {}}).then(function(j){if(!r.ok)throw new Error(j.error||'Something went wrong.');return j})},
          function(){throw new Error('Could not reach budget.py. Is it still running?')});
}
"""

PICKER_JS = """
var cur=CFG.start;
function setBusy(b){$('open-form').classList.toggle('busy',b);$('open-btn').textContent=b?'Reading statements\\u2026':'Open'}
function browse(p,fillField){
  api('/api/dirs',{path:p}).then(function(j){
    cur=j.path;if(fillField)$('f-path').value=j.path;$('here').textContent=j.path+(j.statements?' \\u2014 '+j.statements+' statement file(s) here':'');
    var ul=$('dirs');ul.textContent='';
    if(j.parent){j.dirs.unshift({name:'\\u2190 Up',path:j.parent,up:true})}
    j.dirs.forEach(function(d){
      var li=document.createElement('li'),b=document.createElement('button');b.type='button';
      var a=document.createElement('span');a.textContent=d.name;b.appendChild(a);
      if(d.statements){var c=document.createElement('span');c.className='muted';c.textContent=d.statements+' statement file(s)';b.appendChild(c)}
      b.addEventListener('click',function(){browse(d.path,true)});li.appendChild(b);ul.appendChild(li);
    });
  },function(e){$('here').textContent=e.message});
}
Array.prototype.forEach.call(document.querySelectorAll('[data-recent]'),function(b){
  b.addEventListener('click',function(){$('f-path').value=b.dataset.recent;$('f-income').value=b.dataset.income||'';$('open-form').requestSubmit()});
});
$('open-form').addEventListener('submit',function(e){
  e.preventDefault();$('err').textContent='';
  var p=$('f-path').value.trim();if(!p){$('err').textContent='Choose a folder.';return}
  setBusy(true);
  api('/api/open',{folder:p,income:$('f-income').value.trim()}).then(function(){location.href='/'},
    function(er){setBusy(false);$('err').textContent=er.message});
});
browse(cur,!$('f-path').value);
"""

QUESTION_JS = """
var chips=Array.prototype.slice.call(document.querySelectorAll('.opt[data-cat]')),f=$('qfilter'),nb=$('qnew');
function answer(cat){
  if(!cat)return;document.body.classList.add('busy');
  api('/api/answer',{key:CFG.key,category:cat}).then(function(){
    try{var h=JSON.parse(sessionStorage.getItem('budget-answered')||'[]');h.push(CFG.key);sessionStorage.setItem('budget-answered',JSON.stringify(h))}catch(e){}
    location.reload();
  },function(er){document.body.classList.remove('busy');$('err').textContent=er.message});
}
function refresh(){
  var v=f.value.trim().toLowerCase(),first=null,exact=false;
  chips.forEach(function(c){
    var name=c.dataset.cat.toLowerCase(),show=!v||name.indexOf(v)>=0||c.dataset.cat==='EXCLUDE'&&'exclude'.indexOf(v)===0;
    c.hidden=!show;c.classList.remove('first');if(show&&!first)first=c;if(name===v)exact=true;
  });
  if(!v){first=document.querySelector('.opt.suggest')}
  if(first)first.classList.add('first');
  nb.hidden=!v||exact;nb.textContent='Create \\u201c'+f.value.trim()+'\\u201d';
}
chips.forEach(function(c){c.addEventListener('click',function(){answer(c.dataset.cat)})});
nb.addEventListener('click',function(){answer(f.value.trim())});
f.addEventListener('input',refresh);
f.addEventListener('keydown',function(e){
  if(e.key!=='Enter')return;e.preventDefault();
  var first=document.querySelector('.opt.first:not([hidden])');
  if(first)answer(first.dataset.cat);else if(f.value.trim())answer(f.value.trim());
});
var hist=[];try{hist=CFG.index===1?[]:JSON.parse(sessionStorage.getItem('budget-answered')||'[]');sessionStorage.setItem('budget-answered',JSON.stringify(hist))}catch(e){}
$('qback').hidden=!hist.length;
$('qback').addEventListener('click',function(){
  var k=hist.pop();if(!k)return;
  api('/api/remove',{kind:'description',key:k}).then(function(){
    try{sessionStorage.setItem('budget-answered',JSON.stringify(hist))}catch(e){}location.reload();
  },function(er){$('err').textContent=er.message});
});
f.focus();refresh();
"""


def load_settings(path):
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        return data if isinstance(data, dict) else {}
    except (OSError, ValueError):
        return {}


def count_statements(d):
    try:
        return sum(1 for p in d.iterdir() if p.is_file() and p.suffix.lower() in STATEMENT_EXTS)
    except OSError:
        return 0


class LiveSession:
    """One opened statements folder: every change is saved to the learned file, then everything is rebuilt."""

    def __init__(self, ctx, token):
        self.ctx = ctx
        self.token = token
        self.by_id = {t["id"]: t for t in ctx["txns"]}
        self.page = ""
        self.questions = []
        self.rebuild()

    def rebuild(self):
        c = self.ctx
        n = categorize(c["txns"], c["user_rules"], c["excludes"], c["learned"], c["file_overrides"])
        self.questions = uncategorized_groups(c["txns"])
        if self.questions:  # the report is built once every description has a category
            self.page = ""
            return
        res, warnings, meta = summarize(c, n)
        live = {"token": self.token, "learned": c["learned"], "file_rules": c["user_rules"],
                "learned_path": str(c["learned_path"].resolve()),
                "cats": self.cats()}
        if res is None:
            self.page = ("<!DOCTYPE html><html lang=\"en\"><head><meta charset=\"utf-8\"><meta http-equiv=\"Content-Security-Policy\" "
                         "content=\"default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'; connect-src 'self'\">"
                         "<title>Spending summary</title><style>%s</style></head><body><main><h1>Spending summary</h1>"
                         "<p class=\"note\">Every transaction is now excluded or a payment. Remove a rule or choice below, "
                         "or <a href=\"/?pick=1\">open another folder</a>.</p>"
                         "<div hidden><input id=\"q\"><select id=\"catf\"></select><table id=\"txns\"><tbody>%s</tbody></table></div>"
                         "%s</main>%s<script type=\"application/json\" id=\"live-cfg\">%s</script><script>%s</script></body></html>"
                         % (CSS, "".join("<tr%s></tr>" % row_attrs(t) for t in c["txns"]), rules_section(c["txns"], live),
                            EDIT_DIALOG, json.dumps({"token": self.token, "cats": live["cats"]}).replace("</", "<\\/"), LIVE_JS))
            return
        write_outputs(c, res, warnings, meta)
        self.page = build_report(res, c["view"], c["file_notes"], c["skipped"], warnings, meta, live=live)

    def cats(self):
        c = self.ctx
        return category_choices(c["txns"], c["user_rules"] + c["learned"]["rules"], c["learned"])

    def question_page(self):
        key, lst = self.questions[0]
        answered = getattr(self, "_answered", 0)  # answered since this folder was opened
        index = answered + 1
        of = answered + len(self.questions)
        first, last = lst[0]["date"], lst[-1]["date"]
        span = first.strftime("%b %d, %Y") if first == last else "%s – %s" % (first.strftime("%b %d, %Y"),
                                                                                 last.strftime("%b %d, %Y"))
        ex = "".join('<tr><td>%s</td><td>%s</td><td class="n">%s</td></tr>'
                     % (t["date"].strftime("%b %d, %Y"), esc(t["desc"]), money(t["amount"])) for t in lst[:4])
        more = '<p class="hint">…and %d more.</p>' % (len(lst) - 4) if len(lst) > 4 else ""
        sugg, why = self.suggest(lst)
        cats = self.cats()
        if sugg in cats:
            cats = [sugg] + [c for c in cats if c != sugg]
        opts = "".join('<button type="button" class="opt%s" data-cat="%s">%s%s</button>'
                       % (" suggest" if c == sugg else "", esc(c), "\u2605 " if c == sugg else "", esc(c)) for c in cats)
        sugg_note = ('<p class="hint">\u2605 Suggested: <b>%s</b>, %s.</p>' % (esc(sugg), esc(why)) if sugg else "")
        body = ('<main class="app"><div class="top"><span>New transactions to categorize</span><span>%d of %d</span></div>'
                '<div class="progress"><i style="width:%.1f%%"></i></div>'
                '<div class="panel"><div class="k">Description</div><p class="qdesc">%s</p>'
                '<p class="muted">%d transaction(s) · %s total · %s</p>'
                '<table class="ex">%s</table>%s'
                '<label class="fld" for="qfilter">Pick a category, or type to find or create one</label>'
                '<input type="text" id="qfilter" autocomplete="off" placeholder="Type a category name">'
                '%s<div class="opts">%s<button type="button" class="opt excl" data-cat="EXCLUDE">Exclude from spending</button>'
                '<button type="button" class="opt new" id="qnew" hidden></button></div>'
                '<p id="err" class="err"></p>'
                '<div class="row"><button type="button" class="btn ghost" id="qback" hidden>Back</button>'
                '<p class="hint grow">Applies to every transaction with this description, now and in future statements. '
                'Press <kbd>Enter</kbd> to pick the highlighted category.</p></div></div>'
                '<p class="hint">Folder: %s · <a href="/?pick=1">Open another folder</a></p></main>'
                % (index, of, 100.0 * (index - 1) / max(1, of), esc(lst[0]["desc"]), len(lst),
                   money(sum(t["amount"] for t in lst)), span, ex, more, sugg_note, opts, esc(self.ctx["folder"])))
        return app_shell("Categorize transactions", body, {"token": self.token, "key": key, "index": index},
                         QUESTION_JS)

    def suggest(self, lst):
        """Most common category among other transactions from the same merchant, if any."""
        m = lst[0]["merchant"]
        short = " ".join(m.split()[:2])  # merchant names often end in a city: also try the first two words
        known = [t for t in self.ctx["txns"] if t["category"] not in NON_SPEND_CATS and t["kind"] != "payment"]
        for match, label in ((lambda x: x == m, m), (lambda x: len(short) >= 6 and x.startswith(short), short)):
            votes = Counter(t["category"] for t in known if match(t["merchant"]))
            if votes:
                cat, n = votes.most_common(1)[0]
                return cat, "used for %d other transaction(s) from %s" % (n, label.title())
        return None, ""

    def handle(self, path, d):
        # Re-read first: another run (another folder's app) may have saved since.
        L = load_learned(self.ctx["learned_path"])
        self.ctx["learned"].clear()
        self.ctx["learned"].update(L)
        L = self.ctx["learned"]
        if path == "/api/answer":
            key = d.get("key")
            if not any(k == key for k, _ in self.questions):
                raise ValueError("That question was already answered. Reload the page.")
            L["descriptions"][key] = clean_category(d.get("category"))
            self._answered = getattr(self, "_answered", 0) + 1
        elif path == "/api/categorize":
            t = self.by_id.get(d.get("id"))
            if not t:
                raise ValueError("That transaction was not found. Reload the page.")
            cat = clean_category(d.get("category"))
            if d.get("scope") == "description":
                key = learn_key(t["desc"])
                L["descriptions"][key] = cat
                for x in self.ctx["txns"]:  # "all with this description" must not be undercut by older one-off choices
                    if learn_key(x["desc"]) == key:
                        L["transactions"].pop(x["id"], None)
            else:
                L["transactions"][t["id"]] = cat
        elif path == "/api/category":
            name = d.get("name") or ""
            new = clean_category(d.get("new_name") or name)
            if new == "EXCLUDE" or name in NON_SPEND_CATS:
                raise ValueError("That category can't be renamed to that.")
            group = d.get("group")
            if group not in GROUPS:
                raise ValueError("Unknown group.")
            budget = str(d.get("budget") or "").replace(",", "").replace("$", "").strip()
            try:
                budget = float(budget) if budget else None
            except ValueError:
                raise ValueError("Budget should be a number, like 400.")
            if budget is not None and budget < 0:
                raise ValueError("Budget can't be negative.")
            existing = next((c for c in self.cats() if c.lower() == new.lower() and c != name), None)
            if existing:  # merge: the target keeps its own group and budget
                rename_category(L, name, existing)
                save_learned(self.ctx["learned_path"], L)
                self.rebuild()
                return
            if new != name:
                rename_category(L, name, new)
            s = L["categories"].setdefault(new, {"group": None, "budget": None})
            s["group"] = group if group != group_of(new, self.ctx["essentials"], {}) else None
            s["budget"] = budget if budget else None
            if not s["group"] and not s["budget"]:
                L["categories"].pop(new, None)
        elif path == "/api/treatment":
            ids = [d.get("id")] + [i for i in (d.get("also") or []) if isinstance(i, str)]
            if not all(i in self.by_id for i in ids):
                raise ValueError("That transaction was not found. Reload the page.")
            kind = d.get("type")
            if kind == "spread":
                try:
                    months = int(d.get("months"))
                except (TypeError, ValueError):
                    months = 0
                if not 2 <= months <= 120:
                    raise ValueError("Spread over 2 to 120 months.")
                tr = {"type": "spread", "months": months}
            elif kind == "onetime":
                fund = " ".join(str(d.get("fund") or "").split())[:60]
                if not fund:
                    raise ValueError("Name the fund, e.g. Education.")
                tr = {"type": "onetime", "fund": fund}
            elif kind == "regular":
                tr = None
            else:
                raise ValueError("Unknown choice.")
            for i in ids:
                if tr:
                    L["treatments"][i] = dict(tr)
                else:
                    L["treatments"].pop(i, None)
        elif path == "/api/reimburse":
            t = self.by_id.get(d.get("id"))
            if not t or t["amount"] <= 0:
                raise ValueError("That purchase was not found. Reload the page.")
            mode = d.get("mode")
            if mode == "none":
                L["reimbursements"].pop(t["id"], None)
            else:
                if mode == "full":
                    amt = t["amount"]
                else:
                    try:
                        amt = round(float(str(d.get("amount") or "").replace(",", "").replace("$", "")), 2)
                    except ValueError:
                        raise ValueError("Enter the amount paid back, like 25.00.")
                    if not 0 < amt < t["amount"]:
                        raise ValueError("A partial amount must be more than $0 and less than %s." % money(t["amount"]))
                L["reimbursements"][t["id"]] = {"amount": amt, "note": " ".join(str(d.get("note") or "").split())[:80]}
        elif path == "/api/setting":
            L["settings"]["hide_refunded"] = bool(d.get("hide_refunded"))
        elif path == "/api/rules/add":
            match = " ".join(str(d.get("match") or "").split())
            if not match:
                raise ValueError("Enter text to match.")
            if match.startswith("re:"):
                try:
                    re.compile(match[3:])
                except re.error as e:
                    raise ValueError("That regular expression is not valid: %s" % e)
            cat = clean_category(d.get("category"))
            L["rules"] = [r for r in L["rules"] if r[0].upper() != match.upper()] + [[match, cat]]
        elif path == "/api/remove":
            kind, key = d.get("kind"), d.get("key")
            if kind == "rule":
                L["rules"] = [r for r in L["rules"] if r[0] != key]
            elif kind == "description":
                if L["descriptions"].pop(key, None) is not None and getattr(self, "_answered", 0):
                    self._answered -= 1
            elif kind == "transaction":
                L["transactions"].pop(key, None)
            elif kind == "rename":
                L["renames"].pop(key, None)
            else:
                raise ValueError("Unknown item.")
        else:
            raise LookupError(path)
        save_learned(self.ctx["learned_path"], L)
        self.rebuild()


class App:
    """The browser app: pick a folder, answer category questions, then the live report."""

    def __init__(self, args, rules_cfg):
        self.args = args
        self.rules_cfg = rules_cfg
        self.token = secrets.token_urlsafe(24)
        self.lock = threading.Lock()
        self.session = None
        self.error = None
        self.settings_path = rules_cfg[3].resolve().with_name(SETTINGS_FILE_NAME)  # beside the learned file

    def open_folder(self, folder_str, income):
        folder = Path(str(folder_str).strip().strip("'\"")).expanduser()
        if income in (None, ""):
            income = None
        else:
            try:
                income = float(str(income).replace(",", "").replace("$", ""))
            except ValueError:
                raise BudgetError("Monthly take-home pay should be a number, like 6500.")
        ctx, _ = load_folder(folder, self.args, income, *self.rules_cfg)
        self.session = LiveSession(ctx, self.token)
        self.error = None
        s = load_settings(self.settings_path)
        recent = [r for r in s.get("recent", []) if r.get("folder") != str(folder.resolve())]
        s["recent"] = ([{"folder": str(folder.resolve()), "income": income}] + recent)[:8]
        try:
            self.settings_path.write_text(json.dumps(s, indent=2), encoding="utf-8")
        except OSError:
            pass

    def page(self, query):
        if self.session is None or "pick=1" in query:
            return self.picker_page()
        if self.session.questions:
            return self.session.question_page()
        return self.session.page

    def picker_page(self):
        s = load_settings(self.settings_path)
        recent = [r for r in s.get("recent", []) if Path(r.get("folder", "")).is_dir()]
        start = (str(self.session.ctx["folder"]) if self.session else
                 recent[0]["folder"] if recent else str(Path.home() / "Documents"))
        rec = "".join('<button type="button" class="btn ghost" data-recent="%s" data-income="%s">%s</button>'
                      % (esc(r["folder"]), esc("%g" % r["income"] if r.get("income") else ""), esc(Path(r["folder"]).name))
                      for r in recent)
        body = ('<main class="app"><h1>Spending summary</h1>%s'
                '<form class="panel" id="open-form"><h2>Choose a statements folder</h2>'
                '<p class="muted">The folder with your .csv, .ofx, .qfx or .pdf statements. Subfolders are included. '
                'Each folder gets its own report.</p>%s'
                '<label class="fld" for="f-path">Folder (type a path, or click through the folders below)</label><input type="text" id="f-path" value="%s" autocomplete="off">'
                '<div class="here" id="here"></div><ul class="dirs" id="dirs" aria-label="Folders"></ul>'
                '<label class="fld" for="f-income">Monthly take-home pay (optional, for %% of income)</label>'
                '<input type="text" id="f-income" inputmode="decimal" placeholder="e.g. 6500" value="%s">'
                '<p id="err" class="err"></p><div class="row"><button type="submit" class="btn" id="open-btn">Open</button>'
                '%s</div></form></main>'
                % ('<p class="note">%s</p>' % esc(self.error) if self.error else "",
                   '<div class="recent"><div class="fld">Recent</div>%s</div>' % rec if rec else "",
                   esc(start if self.session or recent else ""),
                   esc("%g" % self.session.ctx["income"] if self.session and self.session.ctx["income"] else
                       ("%g" % recent[0]["income"] if recent and recent[0].get("income") else "")),
                   '<a href="/">Back to the report</a>' if self.session else ""))
        return app_shell("Choose a folder", body, {"token": self.token, "start": start}, PICKER_JS)

    def handle(self, path, d):
        if path == "/api/open":
            self.open_folder(d.get("folder") or "", d.get("income"))
            return {"ok": True}
        if path == "/api/dirs":
            p = Path(str(d.get("path") or "~").strip()).expanduser()
            if not p.is_dir():
                p = Path.home()
            p = p.resolve()
            try:
                subs = sorted((x for x in p.iterdir() if x.is_dir() and not x.name.startswith(".")),
                              key=lambda x: x.name.lower())
            except OSError:
                subs = []
            return {"path": str(p), "parent": str(p.parent) if p.parent != p else None,
                    "statements": count_statements(p),
                    "dirs": [{"name": x.name, "path": str(x), "statements": count_statements(x)} for x in subs[:300]]}
        if self.session is None:
            raise ValueError("Open a statements folder first.")
        self.session.handle(path, d)
        return {"ok": True}


LOCKED_PAGE = ("<!DOCTYPE html><html lang=\"en\"><head><meta charset=\"utf-8\"><title>Budget app</title></head>"
               "<body style=\"font:16px system-ui,sans-serif;max-width:560px;margin:60px auto;padding:0 16px\">"
               "<h1 style=\"font-size:20px\">Open the link from the terminal</h1><p>For privacy, this page only opens "
               "from the link budget.py printed when it started (it includes a private key). Copy that link from the "
               "terminal window, or quit budget.py and start it again.</p></body></html>")


def serve(app, port, open_browser=True):
    from http.server import BaseHTTPRequestHandler, HTTPServer

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *a):
            pass

        def _send(self, code, body, ctype):
            data = body.encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(data)

        def _allowed(self):
            # Only this computer's browser on this exact address (blocks other sites and DNS rebinding).
            host_ok = self.headers.get("Host") in hosts
            origin = self.headers.get("Origin")
            return host_ok and (origin is None or origin in origins)

        def _has_key(self):
            for part in (self.headers.get("Cookie") or "").split(";"):
                k, _, v = part.strip().partition("=")
                if k == cookie_name and secrets.compare_digest(v, app.token):
                    return True
            return False

        def do_GET(self):
            if not self._allowed():
                return self._send(403, "Forbidden", "text/plain")
            path, _, query = self.path.partition("?")
            params = [x for x in query.split("&") if x]
            key = next((x[2:] for x in params if x.startswith("t=")), None)
            if key is not None:  # first visit from the link budget.py opened: remember the key, then drop it from the URL
                if not secrets.compare_digest(key, app.token):
                    return self._send(403, LOCKED_PAGE, "text/html; charset=utf-8")
                rest = "&".join(x for x in params if not x.startswith("t="))
                self.send_response(303)
                self.send_header("Set-Cookie", "%s=%s; Path=/; HttpOnly; SameSite=Strict" % (cookie_name, app.token))
                self.send_header("Location", path + ("?" + rest if rest else ""))
                self.send_header("Content-Length", "0")
                self.end_headers()
                return
            if not self._has_key():
                return self._send(403, LOCKED_PAGE, "text/html; charset=utf-8")
            if path in ("/", "/index.html"):
                try:
                    with app.lock:
                        page = app.page(query)
                except Exception as e:  # noqa: BLE001
                    return self._send(500, "Something went wrong building this page: %s" % e, "text/plain")
                return self._send(200, page, "text/html; charset=utf-8")
            self._send(404, "Not found", "text/plain")

        def do_POST(self):
            if not self._allowed() or not self._has_key() or self.headers.get("X-Token") != app.token:
                return self._send(403, json.dumps({"error": "Not allowed. Reload the page."}), "application/json")
            try:
                n = int(self.headers.get("Content-Length") or 0)
                data = json.loads(self.rfile.read(min(n, 100000)) or b"{}")
                with app.lock:
                    out = app.handle(self.path, data)
                self._send(200, json.dumps(out), "application/json")
            except LookupError:
                self._send(404, json.dumps({"error": "Unknown action."}), "application/json")
            except (ValueError, BudgetError) as e:
                self._send(400, json.dumps({"error": str(e)}), "application/json")
            except Exception as e:  # noqa: BLE001
                self._send(500, json.dumps({"error": "Something went wrong: %s" % e}), "application/json")

    server = None
    for p in range(port, port + 20):
        try:
            server = HTTPServer(("127.0.0.1", p), Handler)
            break
        except OSError:
            continue
    if server is None:
        sys.exit("Could not start on ports %d-%d. Is budget.py already running?" % (port, port + 19))
    p = server.server_address[1]
    hosts = {"127.0.0.1:%d" % p, "localhost:%d" % p}
    origins = {"http://" + h for h in hosts}
    cookie_name = "budget_key_%d" % p  # cookies ignore ports, so two running apps need different names
    url = "http://127.0.0.1:%d/?t=%s" % (p, app.token)
    print("Budget app: %s" % url)
    print("It opens in your browser and is only reachable from this computer. The link includes a private key;")
    print("if you close the browser, open this exact link again.")
    print("Keep this window open while you use it. Press Ctrl+C to quit.", flush=True)
    if open_browser:
        webbrowser.open(url)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nStopped.")
    finally:
        server.server_close()
    return 0


if __name__ == "__main__":
    sys.exit(main())
