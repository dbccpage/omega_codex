--- yaml
title: readme
file_name: README.md
file_location: ~/anomalon_kernel/docs/research/lambdas/archive/purdue_lambda/v002_purdue_applies_sot_to_a_central_contradiction_in_diabetic_tendon_pathology/python/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: d46766b8cba2a2cf0bad3f5c643d6c0fdd30e0cdf3424456c9690d5a00005275
version: 1
---
# Purdue-002 Crystal: SOT Dose-Response Analysis -- Diabetic Tendinopathy

Computational model formalizing Carroll Lab (Purdue University) findings on AGE-RAGE
signaling vs. cross-linking in diabetic tendon pathology. Uses Single Obstruction Theory
(SOT) with Hill-equation dose-response curves across 8 AGE concentrations, testing the
falsifiable prediction of obstruction ratio invariance.

## Files

| File | Purpose |
|------|---------|
| `purdue_002_crystal.py` | Main module: SOT analyzer, Hill model, obstruction computation, report generator |
| `test_purdue_002_crystal.py` | 52 tests covering all code paths (100% coverage) |

## Dependencies

This module requires `numpy`, `pandas`, and `tabulate` (plus `pytest` and `pytest-cov` for testing).

Install them with:

```
pip install numpy pandas tabulate pytest pytest-cov
```

## Running the Tests

### Option A: On Your Computer (Windows Command Line)

You need Python 3.10+ installed. If you don't have it:

1. Download Python from <https://www.python.org/downloads/> (click the big yellow button)
2. **During install, check "Add Python to PATH"** -- this is important
3. Open a terminal (press `Win+R`, type `cmd`, press Enter)

Install dependencies once:

```
pip install numpy pandas tabulate pytest pytest-cov
```

Navigate to this folder and run the tests:

```
cd C:\Users\a343o\source\repos\anomalon\anomalon_kernel\docs\research\lambdas\purdue_lambda\python
pytest test_purdue_002_crystal.py -v
```

To see the coverage report (which lines are tested):

```
pytest test_purdue_002_crystal.py -v --cov=purdue_002_crystal --cov-report=term-missing
```

You should see:

```
Name                    Stmts   Miss  Cover   Missing
-----------------------------------------------------
purdue_002_crystal.py      88      0   100%
-----------------------------------------------------
TOTAL                      88      0   100%
======================= 52 passed =========================
```

To generate an HTML coverage report you can open in a browser:

```
pytest test_purdue_002_crystal.py --cov=purdue_002_crystal --cov-report=html
```

Then open `htmlcov/index.html` -- it highlights every line green (covered) or red (missed).

### Option B: In VSCode (Recommended for Beginners)

1. Install [Visual Studio Code](https://code.visualstudio.com/)
2. Install the **Python extension** (click Extensions icon on the left sidebar, search "Python", install the one by Microsoft)
3. Open this folder in VSCode: `File > Open Folder` and navigate to:
   ```
   C:\Users\a343o\source\repos\anomalon\anomalon_kernel\docs\research\lambdas\purdue_lambda\python
   ```
4. Open the built-in terminal: `Terminal > New Terminal` (or press `` Ctrl+` ``)
5. Install dependencies in the terminal:
   ```
   pip install numpy pandas tabulate pytest pytest-cov
   ```
6. **Run tests from the Testing panel:**
   - Click the beaker icon in the left sidebar (Testing)
   - Click "Configure Python Tests"
   - Select "pytest"
   - Select the current folder (`.`)
   - Green play buttons will appear next to each test -- click to run individually or click "Run All Tests" at the top

7. **Run tests from the terminal** (same commands as Option A):
   ```
   pytest test_purdue_002_crystal.py -v --cov=purdue_002_crystal --cov-report=term-missing
   ```

### Option C: Online (No Install Required)

If you cannot install Python locally, use a free online environment:

**Google Colab:**
1. Go to [Google Colab](https://colab.research.google.com/)
2. Create a new notebook
3. Upload both `.py` files: click the folder icon on the left, then the upload button
4. In a code cell, run:
   ```python
   !pip install pytest pytest-cov
   !cd /content && pytest test_purdue_002_crystal.py -v --cov=purdue_002_crystal --cov-report=term-missing
   ```

**Replit:**
1. Go to [Replit](https://replit.com/) and create a new Python Repl
2. Upload both `.py` files
3. In the Shell tab, run the same pytest command

## Running the Main Script

To generate the SOT analysis report (separate from tests):

```
python purdue_002_crystal.py
```

Or specify a custom output path:

```
python purdue_002_crystal.py -o my_report.md
```

Default output: `output/example_4_tendon_biology.md`

## What the Tests Cover

| Test Class | Tests | What It Verifies |
|------------|-------|------------------|
| `TestInit` | 4 | Constructor: Hill params, cell-tissue map, dose array |
| `TestRMolCell` | 5 | Hill equation: zero dose, EC50 midpoint, saturation, monotonicity |
| `TestRCellTissue` | 4 | Linear map: healthy/zero/midpoint proliferation, slope verification |
| `TestPredictionsXL` | 2 | Cross-linking model always predicts healthy cells (1.0) |
| `TestPredictionsRAGE` | 3 | Signaling model matches ground truth restriction map |
| `TestCalculateObstructions` | 7 | Full obstruction calc: zero/nonzero dose, ratio=2.0, all keys |
| `TestRunSimulation` | 4 | Simulation returns correct length/types/doses |
| `TestGetResultsDataframe` | 3 | Pandas Styler: shape, caption, return type |
| `TestRatioInvarianceCheck` | 5 | Invariance: constant ratio, tampered data, empty doses |
| `TestGenerateMarkdownReport` | 6 | File creation, nested dirs, table/verdict/conclusion in output |
| `TestMain` | 7 | CLI entry: argparse, file write, IPython/fallback display paths |
| `TestClassAttributes` | 1 | Column name constants |
| `TestMainGuard` | 1 | `if __name__ == '__main__'` block execution |

**Total: 52 tests, 100% line coverage (88/88 statements)**
