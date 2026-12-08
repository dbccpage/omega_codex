---
id: "TFQ-0685"
code: "PO-HIGHER-CELL-THEOREM42-ISOLATION"
title: "higher-cell-tangent-isolation-and-local-projector-support"
stage: "03_finite_obstruction"
status: "DERIVED"
uuid: "70ccf2ec-779e-5af4-9316-5857b3930fe9"
parents:
  - "TFQ-0684"
children: []
ledger_rows:
  - "PO-EXT-07"
lean_module: "ProjectionObstruction.HigherCell.Theorem42_Isolation"
lean_theorems:
  - "sumTangent_iota_ge"
  - "sumTangent_iota_lt"
  - "theorem42_P_sigma_one_local"
  - "theorem42_one_local_isolation"
  - "theorem42_tangent_isolation"
  - "theorem42_tangent_fixed"
rust_oracle: "code/rust/src/po/higher_cell.rs"
test_tiers:
  unit: "code/rust/tests/port/po/unit.rs"
  integration: "code/rust/tests/port/po/integration.rs"
  e2e: "code/rust/tests/port/po/e2e.rs"
  mutation: "code/rust/tests/port/po/mutation.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0685: Higher Cell Tangent Isolation And Local Projector Support

- **Statement** On finite cellular complexes, degree-`k` tangent spaces obey exact local support bounds (`sumTangent_iota_ge`, `sumTangent_iota_lt`), single-local projector isolation (`theorem42_P_sigma_one_local`, `theorem42_one_local_isolation`), full tangent isolation (`theorem42_tangent_isolation`), and tangent fixed-point invariance (`theorem42_tangent_fixed`).

- **Holds On (Terms)** Registered term is `S0_lean_core_host` (`OWE-01`), extending `TFQ-0684`. Holds on finite cellular complexes with exact integer/rational cochain arithmetic in `ProjectionObstruction.HigherCell.Theorem42_Isolation`.

- **Discharges / Extends** Completes degree-`k` higher-cell projector isolation constructively in Lean 4 (`Theorem42Isolation`) and Rust (`higher_cell.rs`).

- **Counterexamples / Excluded Scope** Non-local operators mixing tangent components outside the declared local cell neighborhood violate `theorem42_one_local_isolation` and `theorem42_tangent_fixed`.

- **Lean / Rust / Receipt Pointers** [Theorem42Isolation Lean](../../../fm/lean/Math/ProjectionObstruction/HigherCell/Theorem42Isolation.lean) · [Lean receipt](evidence/lean_receipts/po_higher_cell_theorem42_isolation_verification.json) · [Rust PO higher cell](../../../code/rust/po/higher_cell.rs) · [Rust PO tests](../../../code/rust/tests/port/po/unit.rs)

countermodel: A projector whose support spreads outside the incident higher-cell star violates `theorem42_P_sigma_one_local` and fails to preserve tangent components (`theorem42_tangent_fixed`).

obstructs: Global non-local linear maps cannot preserve degree-`k` cellular tangent isolation without respecting local incidence support.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0685` (`PO-HIGHER-CELL-THEOREM42-ISOLATION`) within stage `03_finite_obstruction`.

### 1.2 Formal Mathematical Statement
Higher-cell tangent isolation and support locality of degree-k cochain projectors on finite cellular complexes. Constructively formalized in Lean 4.33.0 module ProjectionObstruction.HigherCell.Theorem42_Isolation across 6 checked declaration(s): sumTangent_iota_ge, sumTangent_iota_lt, theorem42_P_sigma_one_local, theorem42_one_local_isolation, theorem42_tangent_isolation, theorem42_tangent_fixed.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `ProjectionObstruction.HigherCell.Theorem42_Isolation`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `ProjectionObstruction.HigherCell.Theorem42_Isolation` (`lean4/ProjectionObstruction/HigherCell/Theorem42Isolation.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/po/higher_cell.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `ProjectionObstruction.HigherCell.Theorem42_Isolation` (`6` checked declaration(s)) and the executable checks in `code/python/src/po/higher_cell.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.HigherCell.Theorem42_Isolation`
- **Source File**: `lean4/ProjectionObstruction/HigherCell/Theorem42Isolation.lean`
- **Verification Receipt**: `dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_higher_cell_theorem42_isolation_verification.json`

### 2.2 Primary Declarations & Theorems
- `sumTangent_iota_ge`
- `sumTangent_iota_lt`
- `theorem42_P_sigma_one_local`
- `theorem42_one_local_isolation`
- `theorem42_tangent_isolation`
- `theorem42_tangent_fixed`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `ProjectionObstruction.HigherCell.Theorem42_Isolation` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/po/higher_cell.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `ProjectionObstruction.HigherCell.Theorem42_Isolation` for which the target invariant fails in `code/python/src/po/higher_cell.py`, or by a receipt hash mismatch in `dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_higher_cell_theorem42_isolation_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_po_higher_cell_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_cross_language_parity.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_po000_full_lifecycle.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `TFQ-0684`
- **Downstream Children**: Terminal / leaf verification node in stage.
