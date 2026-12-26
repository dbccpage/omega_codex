# Theory of Finite Quantum Mechanics

Read the [integrated section](paper.md#which-records-survive-composition), the [Two Ships crosswalk](../000_general_relativity/docs/two_ships/consolidation_crosswalk.md) and the [finite QM and computing replay](ALEPH_PHYSICS.md).

**Author:** Jeremy H. Carroll  
**Edition:** 1.2.0 (2026-12-09)  
**License:** Creative Commons Attribution 4.0 International (manuscript and documentation; `LICENSE`) and PolyForm-Noncommercial-1.0.0 (source code, Lean formalizations, and release tooling; `LICENSE-CODE`)  
**AuthorityEffect:** None.

This package contains the consolidated **Theory of Finite Quantum Mechanics (TFQM)** monograph (`paper.md`), claim ledger (`paper_claim_ledger.md`), provenance log (`paper_change_log.md`), equation spine (`paper_math_spine.md`, `paper_math_spine.json`), companion expositions and integrated `docs/sources/` reading chains, standalone Lean 4.35.0 kernel (`lean4/finite_qm_core/FiniteQM.lean`), standalone Rust verification crate (`code/rust/finite_qm/`), standalone exact-integer Rust controls (`code/rust/review_controls.rs`, `code/rust/sign_controls.rs`), and relocated Python controls (`code/python/`).

## Formalization

The [standalone FiniteQM package](lean4/finite_qm_core/FiniteQM.lean) includes [ExternalGates](lean4/finite_qm_core/FiniteQM/ExternalGates.lean), an integer-amplitude reconstruction of two preparation circuits. The recorded axiom census is contributor-reported evidence, not an independent replay on this review revision. Open obligations remain open.

## Scope and Limitations

Passing package checks establishes byte integrity and exact finite algebraic consistency on the declared discrete cases and mechanized Lean declarations. It does not establish continuum Hilbert space, continuum QED/QCD, continuum quantum gravity, or unstated physical interpretations. Where results depend on external terms (such as Born uniqueness, Gleason continuity, CPTP lifting, or product-rule derivations), those terms and scope fences are named explicitly in `paper.md` and `paper_claim_ledger.md`.

## Reading the original alongside this edition

The preceding v1.0.2 consolidated paper, the retained v0.55 manuscript, and the 32-node FQ companion have different coverage. The nine numbered chapters and all 53 earlier TFQM claim IDs carry into this edition. The original v0.55 text gives the longer constructions and the record of withdrawn inferences.

| Subject | Where to read the argument |
| --- | --- |
| Finite presentations, evidence, and continuity boundaries | Original §§1–7 and consolidated §§1–4, 7, 9 |
| Public corrections, conductor bounds, and the Tiles mixed state | Original §§8–10 and consolidated §§5.1, 9.1 |
| Six principal results, from zero-sensitive descent to the rational power test | Original §11 and consolidated §§2.3, 3.2, 4.1–4.3, 5.2 |
| Reproduction, conditional updates, record erasure, and classical-storage limits | Original §§12–13 and consolidated §§5.3, 7–8 |

The FQ companion distinguishes a Born value for specified weights from uniqueness of that rule. Its all-triples third-order law remains a supplied term. Of the 32 FQ bindings, 13 refer to theorems. The remaining bindings locate a representation or record the status of a claim. The separate 80-row TFQM ledger covers a broader body of work. [Original v0.55 paper](docs/finite_quantum_mechanics.md) · [Earlier consolidated paper](https://github.com/dbccpage/omega_codex/blob/aa43d02f5264403da4ac2e6a4ebeeef5954127f1/atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/paper.md) · [FQ companion](docs/sources/finite_qm_monograph_fq.md) · [Observer-QM companion](docs/observer_qm_l1_l2_regimes.md) · [Everettian chain](docs/sources/u0_to_everettian_qm.md) · [Current claim ledger](paper_claim_ledger.md)

## Directory Layout

- `paper.md` — Consolidated TFQM monograph (Version 1.2.0, `[TFQM-01]`–`[TFQM-80]`).
- `paper_claim_ledger.md` — Claim ledger (Part 1: `[TFQM-01]`–`[TFQM-80]`; Part 2: 36-stage DAG census; Part 3: `QM-207`–`QM-231` crosswalk; Part 4: refuted claims and open obligations).
- `paper_change_log.md` — Relocation, integration, and verification provenance log.
- `paper_math_spine.md`, `paper_math_spine.json` — Canonical equation spine extracted via Pandoc AST.
- `docs/` — Companion expositions (`finite_carriers_to_born.md`, `finite_dynamics_and_action.md`, `finite_quantum_mechanics.md`, `observer_qm_l1_l2_regimes.md`), frozen v0.55.0 historical ledger (`finite_quantum_mechanics_claim_ledger.md`), metadata sheets (`descriptions.md`, `keywords.md`, `references.md`, `fsp_references.md`, `claim_code_map.yaml`, `lean_claim_map.md`), and integrated reading chains/sources (`docs/sources/`).
- `lean4/finite_qm_core/` — Standalone Lean 4.35.0 `FiniteQM` kernel (`FiniteQM.lean`, `FiniteQM/Witnesses.lean`, `FiniteQM/Fences.lean`, `FiniteQM/ObserverQM.lean`, `FiniteQM/EverettAndSlit.lean`, `FiniteQM/ExternalGates.lean`, `claim_join.json`, `Census.lean`, `axiom_report.txt`).
- `code/rust/finite_qm/` — Standalone stdlib Rust verification crate (`finite_qm_witness`, `dag_check`, `lean_join_check`).
- `code/rust/` — Standalone exact-integer controls (`review_controls.rs`, `sign_controls.rs`).
- `code/python/` — 24 Python modules (10 stdlib-only runnable scripts, including `observer_qm_witness.py`, `everettian_deutsch_wallace_control.py`, `double_slit_complementarity_control.py`, and `wdp_generator_crosswalk_control.py`, plus 13 `finite_qm`-dependent scripts and the library `exact_carriers.py`).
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
lake -d lean4/finite_qm_core build
py -3.12 tools/replay_lean_axiom_census.py --replay .
```

### 3. Rust Verification (`code/rust/finite_qm` and Standalone Controls)

Requires `cargo` / `rustc`:

```powershell
cargo test --offline --locked --manifest-path code/rust/finite_qm/Cargo.toml
cargo run --offline --locked --manifest-path code/rust/finite_qm/Cargo.toml --bin finite_qm_witness
cargo run --offline --locked --manifest-path code/rust/finite_qm/Cargo.toml --bin dag_check -- docs/sources/fq_derivation_dag.json docs/sources/finite_qm_monograph_fq.md
cargo run --offline --locked --manifest-path code/rust/finite_qm/Cargo.toml --bin lean_join_check -- lean4/finite_qm_core/claim_join.json lean4/finite_qm_core/FiniteQM docs/sources/finite_qm_monograph_fq.md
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
py -3.12 -B code/python/observer_qm_witness.py
py -3.12 -B code/python/pauli_spin_statistics_graph_control.py
py -3.12 -B code/python/symanzik_two_forest_bphz_control.py
```

### 5. PDF Rendering and Release Archive

Rendering `paper.tex` and `paper.pdf` via `py -3.12 scripts/build_pdf.py` requires `pandoc`, `xelatex` (with Latin Modern and DejaVu Sans Mono fonts), and `pdftotext` on `PATH`. On hosts without `xelatex`, `build_pdf.py` exits with a non-zero status and reports the missing external binary; unbuilt PDFs are excluded from `MANIFEST.sha256` and `SHA256SUMS`.

To assemble the deterministic release archive from `SHA256SUMS`:

```powershell
py -3.12 scripts/build_deposit_zip.py
```
