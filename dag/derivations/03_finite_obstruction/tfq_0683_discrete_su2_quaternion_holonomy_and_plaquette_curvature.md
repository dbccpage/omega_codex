---
id: "TFQ-0683"
code: "PO-CURVATURE-SU2-CURVATURE"
title: "discrete-su2-quaternion-holonomy-and-plaquette-curvature"
stage: "03_finite_obstruction"
status: "DERIVED"
uuid: "c3210fdc-f699-5071-930f-4e2e5fc61288"
parents:
  - "TFQ-0682"
children:
  - "TFQ-0684"
ledger_rows:
  - "PO-EXT-05"
lean_module: "ProjectionObstruction.Curvature.SU2Curvature"
lean_theorems:
  - "mul_one"
  - "one_mul"
  - "re_mul_comm"
  - "tr_mul_comm"
  - "conj_conj"
  - "conj_one"
  - "qi_is_unit"
  - "qj_is_unit"
  - "qk_is_unit"
  - "qi_mul_qj"
  - "qj_mul_qi"
  - "non_abelian_witness"
  - "flatness_of_one"
  - "flat_unit_q0"
  - "commutator_is_neg_one"
  - "non_abelian_curvature_defect"
  - "gauge_conjugation_re"
  - "curvature_gauge_invariance"
  - "total_curvature_additive"
rust_oracle: "code/rust/src/po/relational_spacetime.rs"
test_tiers:
  unit: "code/rust/tests/port/po/unit.rs"
  integration: "code/rust/tests/port/po/integration.rs"
  e2e: "code/rust/tests/port/po/e2e.rs"
  mutation: "code/rust/tests/port/po/mutation.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0683: Discrete Su2 Quaternion Holonomy And Plaquette Curvature

- **Statement** Formalizes unit quaternion `SU(2)` algebra (`qi_is_unit`, `qj_is_unit`, `qk_is_unit`), non-abelian commutator defect (`qi_mul_qj`, `qj_mul_qi`, `non_abelian_witness`, `non_abelian_curvature_defect`), gauge-conjugation invariance of scalar trace/curvature (`gauge_conjugation_re`, `curvature_gauge_invariance`), and additivity of total curvature (`total_curvature_additive`).

- **Holds On (Terms)** Registered term is `S0_lean_core_host` (`OWE-01`), extending `TFQ-0682`. Holds over finite exact quaternion/rational arithmetic in `ProjectionObstruction.Curvature.SU2Curvature`.

- **Discharges / Extends** Grounds non-abelian plaquette curvature defects rigorously in exact arithmetic without floats, feeding authorization/factorization boundary separation in `TFQ-0684`.

- **Counterexamples / Excluded Scope** Abelian commutator assumptions fail outright on basis quaternions (`qi * qj != qj * qi`, `commutator_is_neg_one`), and gauge-invariant trace traces cannot recover non-abelian generator ordering without explicit holonomy tracking.

- **Lean / Rust / Receipt Pointers** [SU2Curvature Lean](../../../fm/lean/Math/ProjectionObstruction/Curvature/SU2Curvature.lean) · [Lean receipt](evidence/lean_receipts/po_curvature_su2_curvature_verification.json) · [Rust PO relational spacetime](../../../code/rust/po/relational_spacetime.rs) · [Rust PO tests](../../../code/rust/tests/port/po/unit.rs)

countermodel: Orthogonal unit quaternions `qi` and `qj` have `qi * qj = -qj * qi` (`non_abelian_witness`) and nontrivial plaquette commutator `-1` (`commutator_is_neg_one`, `non_abelian_curvature_defect`).

obstructs: Abelian additive holonomy approximations fail to capture discrete `SU(2)` plaquette curvature whenever non-commuting link quaternions compose around a loop.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0683` (`PO-CURVATURE-SU2-CURVATURE`) within stage `03_finite_obstruction`.

### 1.2 Formal Mathematical Statement
Discrete quaternion group algebra and gauge-invariant trace of oriented plaquette holonomy loops. Constructively formalized in Lean 4.33.0 module ProjectionObstruction.Curvature.SU2Curvature across 19 checked declaration(s): mul_one, one_mul, re_mul_comm, tr_mul_comm, conj_conj, conj_one....

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `ProjectionObstruction.Curvature.SU2Curvature`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `ProjectionObstruction.Curvature.SU2Curvature` (`lean4/ProjectionObstruction/Curvature/SU2Curvature.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/po/relational_spacetime.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `ProjectionObstruction.Curvature.SU2Curvature` (`19` checked declaration(s)) and the executable checks in `code/python/src/po/relational_spacetime.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Curvature.SU2Curvature`
- **Source File**: `lean4/ProjectionObstruction/Curvature/SU2Curvature.lean`
- **Verification Receipt**: `dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_curvature_su2_curvature_verification.json`

### 2.2 Primary Declarations & Theorems
- `mul_one`
- `one_mul`
- `re_mul_comm`
- `tr_mul_comm`
- `conj_conj`
- `conj_one`
- `qi_is_unit`
- `qj_is_unit`
- `qk_is_unit`
- `qi_mul_qj`
- `qj_mul_qi`
- `non_abelian_witness`
- `flatness_of_one`
- `flat_unit_q0`
- `commutator_is_neg_one`
- `non_abelian_curvature_defect`
- `gauge_conjugation_re`
- `curvature_gauge_invariance`
- `total_curvature_additive`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `ProjectionObstruction.Curvature.SU2Curvature` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/po/relational_spacetime.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `ProjectionObstruction.Curvature.SU2Curvature` for which the target invariant fails in `code/python/src/po/relational_spacetime.py`, or by a receipt hash mismatch in `dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_curvature_su2_curvature_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_po_relational_spacetime_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_cross_language_parity.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_po000_full_lifecycle.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `TFQ-0682`
- **Downstream Children**: `TFQ-0684`
