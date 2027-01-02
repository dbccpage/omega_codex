# {{PAPER_TITLE}}

**Author:** Jeremy H. Carroll  
**License:** Creative Commons Attribution 4.0 International (text; `LICENSE`) and PolyForm Noncommercial 1.0.0 (code; `LICENSE-CODE`)  
**AuthorityEffect:** None.  

This package contains the complete self-contained research monograph, mechanized Lean 4 formalization, Python property test suite, and companion reproduction scripts for {{PAPER_TITLE}}.

## Cold Reproduction Instructions

This package is completely isolated and self-contained. It requires zero monorepo dependencies.

### 1. Python Environment Setup
```bash
python -m venv .venv
source .venv/bin/activate  # On Windows: .venv\Scripts\activate
python -m pip install --upgrade pip
python -m pip install -e ".[dev]"
```

### 2. Verify Deposit & Run Test Suite
```bash
# Verify checksums and run pytest test suite
python verify_deposit.py

# Run specific test suites
pytest code/tests/ -v
```

### 3. Lean 4 Formalization Verification
Requires [Lean 4](https://leanprover.github.io/) (`elan` and `lake`):
```bash
cd lean4
lake build
lake env lean Census.lean
cd ..
python verify_deposit.py --lean
```

### 4. Headless Figure & Artifact Generation
```bash
python code/generate_figures.py
```
Output figures are saved in `public_export/`.

### 5. Checksum & Release Validation
```bash
python tools/rebuild_release.py --check
```
