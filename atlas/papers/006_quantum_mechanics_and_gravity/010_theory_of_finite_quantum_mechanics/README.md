# Theory of Finite Quantum Mechanics

**Author:** Jeremy H. Carroll  
**Edition:** 1.1.0 (2026-12-07)  
**License:** Creative Commons Attribution 4.0 International (manuscript and documentation; `LICENSE`) and PolyForm-Noncommercial-1.0.0 (source code, Lean formalizations, and release tooling; `LICENSE-CODE`)  
**AuthorityEffect:** None.

This package contains the consolidated **Theory of Finite Quantum Mechanics (TFQM)** monograph (`paper.md`), claim ledger (`paper_claim_ledger.md`), provenance log (`paper_change_log.md`), equation spine (`paper_math_spine.md`, `paper_math_spine.json`), companion expositions and integrated `docs/sources/` reading chains, standalone Lean 4.35.0 kernel (`lean4/finite_qm_core/FiniteQM.lean`), standalone Rust verification crate (`code/rust/finite_qm/`), standalone exact-integer Rust controls (`code/rust/review_controls.rs`, `code/rust/sign_controls.rs`), and relocated Python controls (`code/python/`).

## Scope and Limitations

Passing package checks establishes byte integrity and exact finite algebraic consistency on the declared discrete cases and mechanized Lean declarations. It does not establish continuum Hilbert space, continuum QED/QCD, continuum quantum gravity, or unstated physical interpretations. Where results depend on external terms (such as Born uniqueness, Gleason continuity, CPTP lifting, or product-rule derivations), those terms and scope fences are named explicitly in `paper.md` and `paper_claim_ledger.md`.

## Directory Layout

- `paper.md` — Consolidated TFQM monograph (Version 1.1.0, `[TFQM-01]`–`[TFQM-61]`).
- `paper_claim_ledger.md` — Claim ledger (Part 1: `[TFQM-01]`–`[TFQM-61]`; Part 2: 36-stage DAG census; Part 3: `QM-207`–`QM-231` crosswalk; Part 4: refuted claims and open obligations).
- `paper_change_log.md` — Relocation, integration, and verification provenance log.
- `paper_math_spine.md`, `paper_math_spine.json` — Canonical equation spine extracted via Pandoc AST.
- `docs/` — Companion expositions (`finite_carriers_to_born.md`, `finite_dynamics_and_action.md`, `finite_quantum_mechanics.md`), frozen v0.55.0 historical ledger (`finite_quantum_mechanics_claim_ledger.md`), metadata sheets (`descriptions.md`, `keywords.md`, `references.md`, `fsp_references.md`, `claim_code_map.yaml`, `lean_claim_map.md`), and integrated reading chains/sources (`docs/sources/`).
- `lean4/` — Standalone Lean 4.35.0 `FiniteQM` kernel (`FiniteQM.lean`, `FiniteQM/Witnesses.lean`, `FiniteQM/Fences.lean`, `claim_join.json`, `Census.lean`, `axiom_report.txt`).
- `code/rust/finite_qm/` — Standalone stdlib Rust verification crate (`finite_qm_witness`, `dag_check`, `lean_join_check`).
- `code/rust/` — Standalone exact-integer controls (`review_controls.rs`, `sign_controls.rs`).
- `code/python/` — 19 relocated Python controls (6 stdlib-only runnable scripts plus 13 `finite_qm`-dependent scripts).
- `code/deposit_paths.py` — Shared deposit path, exclusion, and manifest helpers.
- `code/tests/` — Package test suite (`test_finite_qm_package.py`).
- `scripts/` — `paper_spine.py`, `obstruction-preamble.tex`, `regen_sha256sums.py`, `build_deposit_zip.py`, `build_pdf.py`.
- `tools/` — `replay_lean_axiom_census.py`.
- `verify_deposit.py`, `MANIFEST.sha256`, `SHA256SUMS`, `pyproject.toml`, `zenodo_metadata.json`, `LICENSE`, `LICENSE-CODE`.

## Verification Commands

Run all commands from the package directory (`atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics`) or with repository-relative paths.

### 1. Deposit, Spine, and Preflight Verification

Requires Python 3.12+ and Pandoc on `PATH`:

```powershell
py -3.12 scripts/paper_spine.py check
py -3.12 scripts/regen_sha256sums.py --check
py -3.12 verify_deposit.py --lean
```

When package tests exist in `code/tests/` (requires `pytest`):

```powershell
py -3.12 -m pytest code/tests -q
py -3.12 verify_deposit.py --lean --test code/tests/test_finite_qm_package.py
```

### 2. Lean 4 Build and Axiom Census Replay

Requires Lean 4.35.0 (`lean4/finite_qm_core/lean-toolchain`) and `lake`:

```powershell
lake -d lean4 build
py -3.12 tools/replay_lean_axiom_census.py --replay .
```

### 3. Rust Verification (`code/rust/finite_qm` and Standalone Controls)

Requires `cargo` / `rustc`:

```powershell
cargo test --offline --locked --manifest-path code/rust/finite_qm/Cargo.toml
cargo run --offline --locked --manifest-path code/rust/finite_qm/Cargo.toml --bin finite_qm_witness
cargo run --offline --locked --manifest-path code/rust/finite_qm/Cargo.toml --bin dag_check -- docs/sources/fq_derivation_dag.json docs/sources/finite_qm_monograph_fq.md
cargo run --offline --locked --manifest-path code/rust/finite_qm/Cargo.toml --bin lean_join_check -- lean4/finite_qm_core/claim_join.json lean4/FiniteQM docs/sources/finite_qm_monograph_fq.md
```

Standalone exact controls (compile to a temporary directory outside the package):

```powershell
rustc --edition 2021 -O code/rust/sign_controls.rs -o $env:TEMP\sign_controls.exe; & $env:TEMP\sign_controls.exe
rustc --edition 2021 -O code/rust/review_controls.rs -o $env:TEMP\review_controls.exe; & $env:TEMP\review_controls.exe ../../../../fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean
```

### 4. Python Controls

```powershell
py -3.12 -B -m py_compile code/python/*.py
py -3.12 -B code/python/electroweak_dfm_weinberg_control.py
py -3.12 -B code/python/finite_qm_expressibility_and_measurement_control.py
py -3.12 -B code/python/four_wall_reconstruction_and_operad_control.py
py -3.12 -B code/python/nonabelian_dfm_control.py
py -3.12 -B code/python/pauli_spin_statistics_graph_control.py
py -3.12 -B code/python/symanzik_two_forest_bphz_control.py
```

### 5. PDF Rendering and Release Archive

Rendering `paper.tex` and `paper.pdf` via `py -3.12 scripts/build_pdf.py` requires `pandoc`, `xelatex` (with Latin Modern fonts), and `pdftotext` on `PATH`. On hosts without `xelatex`, `build_pdf.py` exits with a non-zero status and reports the missing external binary; unbuilt PDFs are excluded from `MANIFEST.sha256` and `SHA256SUMS`.

To assemble the deterministic release archive from `SHA256SUMS`:

```powershell
py -3.12 scripts/build_deposit_zip.py
```
