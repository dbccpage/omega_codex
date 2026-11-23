# Paper Change Log: Witnessed-Difference Erasure

## v0.1 — 2026-11-22 (Initial Construction, Verification, and DAG Integration)

- **Worktree & base revision:** `feat/witnessed-difference-erasure` branched cleanly from `88071094e379586a2707d34142caa96729ffabad` (`origin/codex/packet-first-derivations`).
- **Workflow discipline:** Read-only planning -> Atlas packet selection (`packets/owe_51_packet.json`, `packets/owe_4264_auth_packet.json`) -> incremental core-only Lean 4.33.0 slices -> exact integer Python census -> offline Rust test verification -> single-writer DAG and Atlas integration. The Boost runner was held out of the workflow.
- **Seed preservation:** Saved author-supplied `WitnessedDifferenceErasure.lean` verbatim to `sources/WitnessedDifferenceErasure_seed.lean` and preserved all seed theorems with 0 axioms inside `lean4/Computation/WitnessedDifferenceErasure.lean`.
- **Lean 4.33.0 slices landed (`98` public theorems total, zero `sorryAx`, zero `Classical.choice`, zero Mathlib, all strictly within `[propext, Quot.sound]`):**
  - `DER-44977`: `lean4/Computation/WitnessedDifferenceErasure.lean` (27 public theorems, 10 with 0 axioms).
  - `DER-44978`: `lean4/Computation/DifferencePatchAlgebra.lean` (15 public theorems, 4 with 0 axioms).
  - `DER-44979`: `lean4/Computation/LocalReplacementObstructions.lean` (17 public theorems, 7 with 0 axioms).
  - `DER-44980`: `lean4/Computation/ErasureCountingAndBarriers.lean` (16 public theorems, 1 with 0 axioms).
  - `DER-44981`: `lean4/Computation/CostModelIndependence.lean` (23 public theorems, 0 with 0 axioms).
- **Exact integer census:** Wrote `code/erasure_census.py` (stdlib only, zero floats) and emitted verified `evidence/erasure_census.json`.
- **`29_computation` & `C:\.ana\authorization_an_incompleteness_theory` reconciliation:** Completed 42-file LF-SHA-256 audit (`evidence/auth_incompleteness_audit.json`), repaired `code/rust/src/auth_incompleteness/` archive paths and restored LF `evidence/reconstructed/lean-toolchain` (SHA-256 `2bdc48adfa58d0017e538a0ad117c5d73d35deec879978f909406a80c8037273`), passing `32/32` offline tests in `tfqm_auth_incompleteness`. Documented audit on `OWE-4264` while preserving its open status under `validate.rs:860`.
- **Manuscript & ledger:** Authored `README.md`, `paper.md`, `paper_claim_ledger.md`, and updated `experiments/README.md`.
