# Budgeting App

A local credit card spending summary. `budget.py` reads card statements from a folder, sorts each transaction into a category, and produces an HTML report with monthly totals, category breakdowns and budgets.

It runs only on your computer. It uses only the Python standard library, makes no network connections, and the report it writes blocks all outside requests.

## Requirements

- Python 3.9 or later
- Optional, for PDF statements: `pdfplumber` or `pypdf`

```sh
pip install pdfplumber   # only needed for PDF statements
```

## Supported statement files

Put statements in one folder. Subfolders are scanned too.

| Format | Notes |
|---|---|
| `.csv` | Exports from the card issuer's website. Most reliable. |
| `.ofx` / `.qfx` | Quicken / Money exports. |
| `.pdf` | Text-based statements. Best effort; needs `pdfplumber` or `pypdf`. |

## Quick start

```sh
python3 budget.py
```

This opens the app in your browser. The app is served only to this computer (`127.0.0.1`). Keep the terminal window open while using it; press Ctrl+C to quit.

1. Choose a statements folder. Recent folders are remembered.
2. Answer a question for each description that no rule can place. Each answer applies to every transaction with that description, now and later.
3. Read the report. Click any category to change it, and add or remove rules under "Rules". Changes save immediately.

Other ways to run it:

```sh
python3 budget.py ~/Documents/Statements            # open the app on that folder
python3 budget.py ~/Documents/Statements --static   # write report files only, no app
```

`--static` stops if any description still needs a category.

## Outputs

Written to `<statements folder>/budget_report/` by default:

| File | Contents |
|---|---|
| `report.html` | The summary. Open it in any browser. |
| `transactions.csv` | Every transaction with its category. |
| `review.csv` | Transactions that need a human decision. |
| `monthly_by_category.csv` | Month × category totals. |

Each statements folder gets its own report folder. Running on one folder never touches another folder's report. Re-running the same folder replaces that folder's report.

## Categories

Built-in rules place common merchants into these categories:

Rewards & Credits, Transfers & P2P, Subscriptions & Streaming, Groceries, Dining, Utilities & Phone, Transport, Travel, Health, Fitness, Pets, Home, Insurance, Personal Care, Education, Charity & Gifts, Entertainment, Shopping, Cash & ATM.

Card payments, balance transfers, interest and fees are detected separately. A category can also be set to `EXCLUDE` to drop a transaction.

### Changing categories

- **In the app:** click a category in the report, or edit rules under "Rules".
- **With an edited CSV:** edit the `category` column in `transactions.csv`, save it outside the report folder, then run:
  ```sh
  python3 budget.py ~/Documents/Statements --overrides path/to/edited_transactions.csv
  ```
- **With a rules file:**
  ```sh
  python3 budget.py --init-rules my_rules.json    # write a starter file, then edit it
  python3 budget.py ~/Documents/Statements --rules my_rules.json
  ```

## Where your data is saved

These files are created next to `budget.py` on first use. They contain personal spending information and are excluded from git by `.gitignore`.

| File | Contents |
|---|---|
| `learned_categories.json` | Your category answers, rules, budgets and renames. Change the location with `--learned`. |
| `category_backups/` | One daily copy of `learned_categories.json`. |
| `budget_settings.json` | Recently used statement folders. |

## Command-line options

| Option | Purpose |
|---|---|
| `folder` | Folder containing statement files. |
| `--out OUT` | Output folder. Must be new, empty, or this folder's own earlier report. |
| `--income INCOME` | Monthly take-home pay, for % of income figures. |
| `--rules RULES` | JSON rules file (create one with `--init-rules`). |
| `--overrides OVERRIDES` | Edited `transactions.csv` whose category column wins. |
| `--learned LEARNED` | JSON file of category choices and rules. |
| `--purchases-sign {auto,positive,negative}` | How purchases appear in single-amount CSV/OFX files. Default: auto-detect per file. |
| `--dayfirst` | Dates are DD/MM/YYYY instead of MM/DD/YYYY. |
| `--init-rules PATH` | Write a starter rules file and exit. |
| `--static` | Write report files only; no app. |
| `--open` | With `--static`, open `report.html` when done. |
| `--port PORT` | Port for the app. Default 8765. |
| `--no-browser` | Don't open a browser window for the app. |
| `--version` | Show the version. |

Run `python3 budget.py --help` for the full list.

## Tests

```sh
python3 -m unittest discover tests
```
