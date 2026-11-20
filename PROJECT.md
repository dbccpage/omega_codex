# Project: Omega Codex Restructuring & Tri-Modal Derivation Integration

## Architecture
The Omega Codex is an axiomatic, constructive mathematics and theoretical physics repository formalizing the Witnessed Difference Programme (WDP) and Projection Obstruction Theory.
Every mathematical derivation admitted into the codex is governed by a **Tri-Modal Architecture (The Three Pillars)**:
1. **Pillar 1 (Lean 4 Formalization)**: Formalized in `lean4/` compiling cleanly with zero `sorry` and standard classical axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Pillar 2 (Mathematical Prose)**: Authored in `dag/derivations/` adhering strictly to Claim Hygiene (zero forbidden hype words), constructive valuation, explicit boundary fences, and derivation DAG linkages.
3. **Pillar 3 (Executable Code & Tests)**: Mechanized in Rust in `code/rust/` (the repository is Rust and Lean only; the former `code/python/` was ported to `code/rust/src/` on 2026-11-12) and validated by test suites segregated across four explicit tiers:
   - `unit/`: Local invariant checks, isolated algebraic identities, zero external I/O.
   - `integration/`: Cross-module pipelines, cross-language parity, Lean theorem receipt replay.
   - `e2e/`: End-to-end scenarios covering progressive feature tiers (T1 feature coverage, T2 boundaries, T3 pairwise combinations, T4 real-world workloads).
   - `mutation/`: Adversarial fault injection, mutated certificate rejection, fail-closed assertions.

## Feature Inventory
| # | Feature | Description | Milestone | Source |
|---|---------|-------------|-----------|--------|
| F01 | Lean Directory Renaming | Rename `lean/` to `lean4/` across the repository | M1 | R1, Survey 1 |
| F02 | Lake Build Configuration | Update `lakefile.toml` with 11 `srcDir = "lean4"` entries; verify `lake build` passes | M1 | R1, Survey 1 |
| F03 | Build/Validation Script Sync | Update hardcoded `lean/` references in `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g03/src/bin/validate_derivation_dag.rs`, `code/rust/src/checks/checks_g07/src/bin/check_admission_replay.rs`, `code/rust/src/checks/checks_g05/src/bin/generate_test_gap_catalog.rs`, `dag/derivation_dag.json`, `dag/tripartite_correspondence_audit.json`, and `docs/*_verification.json` | M1 | R1, Survey 1 |
| F04 | Derivations Directory Hierarchy | Create `dag/derivations/` with stage subdirectories (`01_pregenesis/`, `03_finite_obstruction/`, `06_wdp/`) matching reference conventions | M1 | R1, Survey 1, Survey 3 |
| F05 | Code & 4-Tier Test Scaffolding | Create `code/python/`, `code/rust/`, and test tiers `e2e/`, `unit/`, `integration/`, `mutation/` for both Python and Rust | M1 | R1, Survey 1, Survey 3 |
| F06 | WDP Wave 1 Prerequisite Zero | Port `WitnessedDifference.Core` and `WitnessedDifference.Difference` into `lean4/WitnessedDifference/` | M2 | R3, Survey 2 |
| F07 | WDP Wave 1 Batches 2–3 | Port `WdpBatch2.lean`, `WdpBatch3.lean`, `*Rep.lean` (Core DAG nodes TFQ-0536, 0547, 0549, 0571..0575, 0579) | M2 | R2, R3, Survey 2 |
| F08 | WDP Wave 1 Batches 4–6 | Port `WdpBatch4.lean`, `WdpBatch5.lean`, `WdpBatch6.lean`, `*Rep.lean` (Core DAG nodes TFQ-0580, 0544, 0556, 0543, 0555, 0558, 0581, 0585, 0586, 0566, 0568, and witnesses for 0567, 0570; plus algebraic bridges TFQ-1026, TFQ-0293) | M2 | R2, R3, Survey 2 |
| F09 | WDP Wave 1 Batches 7–8 | Port `WdpBatch7.lean`, `WdpBatch8.lean`, `*Rep.lean` (10 upstream Genesis and $S(n)$ closure nodes) | M2 | R2, R3, Survey 2 |
| F10 | WDP Wave 1 Prose Authoring | Author English & mathematical derivation papers in `dag/derivations/06_wdp/` for all 22 core DAG nodes + bridges | M2 | R2, Survey 2, Survey 3 |
| F11 | WDP Wave 1 Code & 4-Tier Tests | Implement Python/Rust solvers in `code/` with 4-tier test coverage (`unit/`, `integration/`, `e2e/`, `mutation/`) for Wave 1 nodes | M2 | R2, Survey 2, Survey 3 |
| F12 | WDP Wave 2 Canonical Chapters | Port 22 unported Canonical Chapter Lean modules (Ch 1–22) into `lean4/WitnessedDifference/` | M3 | R3, Survey 2 |
| F13 | WDP Wave 2 Prose & Code | Author prose in `dag/derivations/06_wdp/` and mechanize Python code with 4-tier tests for Chapters 1–22 | M3 | R2, Survey 2 |
| F14 | Gauge Selection Family (GS-000..GS-003) | Port Lean modules (`PaperGS001`, `PaperGS003`, etc.), author prose in `dag/derivations/03_finite_obstruction/` or `07_l1_emergence/`, and mechanize Python/Rust dual certifiers with 4-tier tests | M4 | R2, R3, Survey 3 |
| F15 | Projection Obstruction Family (PO-000..PO-035) | Port Lean modules (`HigherCell`, `CAQD`, etc.), author prose in `dag/derivations/`, and mechanize Python/Rust dynamics with 4-tier tests | M4 | R2, R3, Survey 3 |
| F16 | WDP Wave 3 Quantum Supplements | Port 11 Quantum Supplement Lean modules, author prose, and mechanize 4-tier tests | M5 | R3, Survey 2 |
| F17 | WDP Wave 4 Genesis Bridges | Port 22 Genesis Bridge modules, author prose, and mechanize 4-tier tests | M5 | R3, Survey 2 |
| F18 | WDP Wave 5 Standalone Calculi | Port 31 Standalone Calculi/Axiom modules, author prose, and mechanize 4-tier tests | M5 | R3, Survey 2 |
| F19 | Master E2E Validation & Adversarial Hardening | Verify 100% test pass on `lake build`, `pytest`, `cargo test`, `check_primitive_difference.py`, `validate_derivation_dag.py --run-checks`, followed by adversarial coverage hardening | M6 | Acceptance Criteria, Survey 1, Survey 3 |

## Milestones
| # | Name | Scope | Dependencies | Status |
|---|------|-------|-------------|--------|
| M1 | Repository & Directory Restructuring | F01, F02, F03, F04, F05: Rename `lean/` to `lean4/`, update `lakefile.toml` and scripts, scaffold `dag/derivations/` and `code/{python,rust}/tests/{e2e,unit,integration,mutation}` | none | IN_PROGRESS |
| M2 | WDP Wave 1 Integration (Core 22 DAG Nodes) | F06, F07, F08, F09, F10, F11: Prerequisites `Core`/`Difference`, Batches 2–8 Lean modules, prose in `dag/derivations/06_wdp/`, Python/Rust mechanization with 4-tier tests | M1 | PLANNED |
| M3 | WDP Wave 2 Integration (Canonical Chapters 1–22) | F12, F13: Chapters 1–22 across Lean 4, prose, and Python code/tests | M2 | PLANNED |
| M4 | Projection Obstruction & Gauge Selection Integration | F14, F15: GS-000..GS-003 and PO-000..PO-035 across Lean 4, prose, and code/tests | M2 | PLANNED |
| M5 | Remaining WDP Modules (Supplements & Genesis Bridges) | F16, F17, F18: Quantum Supplements, Genesis Bridges, Standalone Calculi | M3, M4 | PLANNED |
| M6 | Capstone E2E Verification & Adversarial Hardening | F19: 100% pass across Lake, pytest, cargo, DAG scripts, and Tier 5 adversarial hardening | M1, M2, M3, M4, M5 | PLANNED |

## Interface Contracts
### `lakefile.toml` ↔ Lean 4 Toolchain & Modules
- Root package `omega_codex` targets `srcDir = "lean4"`.
- Logical imports inside `.lean` files (e.g. `import WitnessedDifference.Core`, `import PrimitiveDifference`) remain purely namespace-qualified and do not contain filesystem directory prefixes.

### Verification Scripts ↔ Repository Structure
- `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`:
  - `source_path` must resolve to `ROOT / "lean4" / "PrimitiveDifference.lean"`.
- `code/rust/src/checks/checks_g03/src/bin/validate_derivation_dag.rs`:
  - `expected_src_rel` must resolve to `lean4/{mod.replace('.', '/')}.lean`.
  - Node metadata in `dag/derivation_dag.json` must record `"lean4/..."`.
- `code/rust/src/checks/checks_g07/src/bin/check_admission_replay.rs`:
  - Source path references must resolve under `lean4/`.

### Derivations Prose ↔ DAG Ledger & Code
- Derivations papers live in `dag/derivations/<stage_folder>/tfq_<NNNN>_<slug>.md`.
- Frontmatter must contain `Stage`, `Status`, `UUID`, `DAG node`, `Ledger rows`.
- Strict Claim Hygiene: barred words (`proves`, `guarantees`, `mathematically verifies`, `fundamentally`, `true intelligence`, `impossible`, `universal`, `flawless`, `perfectly`, `clearly`, `obviously`, `simply`, `merely`, `weaponized`).

### Mechanized Code ↔ Four-Tier Test Harnesses
- Rust kernel code resides in `code/rust/src/`; the repository checks are the crates in `code/rust/src/checks/` (one Cargo workspace).
- Test suites reside in `code/rust/tests/` (and `code/rust/tests/port/` for the port of the former Python suites):
  - `unit/`: Invariant testing, isolated algorithms, zero I/O.
  - `integration/`: Multi-module pipelines, Lean JSON receipt verification.
  - `e2e/`: Full multi-step scenario workflows.
  - `mutation/`: Adversarial fault injection and fail-closed certificate rejection.

## Code Layout
- `lean4/`: Root Lean 4 formalization directory (`AdmissionReplay.lean`, `PrimitiveDifference.lean`, `WitnessedDifference/`, etc.).
- `dag/derivations/`: Structured prose derivation papers categorized by stage directories (`01_pregenesis/`, `03_finite_obstruction/`, `06_wdp/`, etc.).
- `code/rust/`: the Rust workspace: the kernel crate (`src/`, `tests/{e2e,unit,integration,mutation,port}/`) and the check crates (`checks/`).
- `ci/`: the local gate catalog and retired container runner (`operations/cicd/local_ci/`); the verification and audit automation is in `code/rust/src/checks/`.
- `atlas/`: Source deposits (`finite_obstruction_calculus/`, `projection_obstruction/`).
