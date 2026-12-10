Status: CONSOLIDATED INTO 010_theory_of_finite_quantum_mechanics

# Change Log — U0 to Everettian Quantum Mechanics (`ana_001_to_everettian_qm`)

**AuthorityEffect:** None.

---

## 2026-12-08 — Initial Paper Package Scaffolding

- Added standard package directories [`code/`](code/.gitkeep), [`code/tests/`](code/tests/.gitkeep), [`lean4/`](lean4/.gitkeep), and [`docs/`](docs/.gitkeep) with `.gitkeep` placeholders.
- Authored [`paper.md`](paper.md), [`paper_claim_ledger.md`](paper_claim_ledger.md) (`EVE-01`–`EVE-07`), and this `paper_change_log.md` synthesized from [`ana_001_to_everettian_qm.md`](ana_001_to_everettian_qm.md), [`README.md`](README.md), [`everett_from_weights_math_only.md`](everett_from_weights_math_only.md), [`everett_draft_audit.md`](everett_draft_audit.md), [`where_to_contest_multiverse_realism.md`](where_to_contest_multiverse_realism.md), [`refuting_everett_assessment.md`](refuting_everett_assessment.md), and the existing computational scripts.
- Preserved all pre-existing scripts, reviews, PDFs, PNGs, and notes in place without alteration.

## 2026-12-08 — Python-Only S0–S5 Derivation Package & Integration of Dynamics + Double-Slit

- Added modular Python-only package [`code/everettian_derivation/`](code/everettian_derivation/__init__.py) (`cross_references.py`, `exact_fields.py`, `stages.py`) implementing stages `S0`–`S5` from `'<>'` and `U0` comparison (importing [`../../../../../../../experiments/ana_001_to_dynamics/code/dynamics_derivation/`](../../../../../../../experiments/ana_001_to_dynamics/code/dynamics_derivation/__init__.py) and integrating [`../ana_001_to_double_slit/check_math.py`](../ana_001_to_double_slit/check_math.py) identities) with verified Rust cross-references in `code/rust/genesis_tm/`, `code/rust/math/`, `code/rust/sciences/physics/`, and `code/rust/tests/tfqm_everett/`.
- Added unit tests and negative controls in [`code/tests/test_everettian_derivation.py`](code/tests/test_everettian_derivation.py) verifying `S0`–`S5` and disk/symbol presence for every Rust cross-reference.
- Extended [`paper.md`](paper.md) and [`paper_claim_ledger.md`](paper_claim_ledger.md) (`EVE-00`–`EVE-07`) to cover the full `'<>'` to Everettian QM derivation chain and double-slit non-establishments (`DS-05`–`DS-07`) while preserving all existing root scripts and scope fences.

