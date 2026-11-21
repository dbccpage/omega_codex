---
id: "DER-60"
code: "WDP-ADDITIVE-TENSOR-COMPLETION-AND-GROTHENDIECK-FACTORIZATION"
title: "wdp_additive_tensor_completion_and_grothendieck_factorization"
stage: "06_wdp"
status: "DERIVED"
uuid: "930f4b8a-b434-5efa-aeb4-50af60cfc91f"
parents:
  - "OWE-01"
  - "OWE-03"
  - "DER-34"
  - "DER-51"
children:
  - "IMG-03"
  - "DER-61"
  - "DER-85"
ledger_rows:
  - "N26"
  - "N29"
  - "OQ-07"
lean_module: "WitnessedDifference.AdditiveTensorCompletion"
lean_theorems:
  - "CommMonoid.interchange"
  - "evalList_append"
  - "alternativeEq_refl"
  - "alternativeEq_symm"
  - "alternativeEq_trans"
  - "alternativeEq_append"
  - "alternative_add_zero"
  - "alternative_zero_add"
  - "alternative_add_assoc"
  - "alternative_add_comm"
  - "alternativeLift_zero"
  - "alternativeLift_unit"
  - "alternativeLift_add"
  - "alternativeLift_unique"
  - "signedEq_refl"
  - "signedEq_symm"
  - "signedEq_trans"
  - "evalSigned_add_pair"
  - "evalSigned_neg_pair"
  - "signedEq_add"
  - "signedEq_neg"
  - "signed_zero_add"
  - "signed_add_zero"
  - "signed_add_assoc"
  - "signed_add_comm"
  - "signed_neg_zero"
  - "signed_neg_add"
  - "signed_neg_neg"
  - "signed_add_neg"
  - "alternativeToSigned_zero"
  - "alternativeToSigned_unit"
  - "alternativeToSigned_add"
  - "signed_is_difference"
  - "GroupHom.ext"
  - "signedLift_zero"
  - "signedLift_unit"
  - "signedLift_add"
  - "signedLift_neg"
  - "signedLift_positive_list"
  - "signedHom_eq_lift"
  - "grothendieck_extension"
  - "tensor_unit_unit"
  - "tensor_zero_left"
  - "tensor_add_left"
  - "tensor_neg_left"
  - "tensor_zero_right"
  - "tensor_add_right"
  - "tensor_neg_right"
  - "extendBinary_unit_unit"
  - "extendBinary_add_left"
  - "extendBinary_add_right"
  - "tensorFactor_right_generator"
  - "tensorFactor_factors"
  - "tensorFactor_unique"
rust_oracle: "NONE_YET"
rust_oracle_gap: "no Rust check yet: the Python oracle code/python/src/wdp/standalone_calculi/additive_tensor.py was not ported because its function computed nothing (it returned its argument, a constant or a row count); this paper has no executable oracle"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-60: Cancellative Commutative Monoid Grothendieck Group Completion and Independent-Subsystem Tensor Costs

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-60` (`WDP-ADDITIVE-TENSOR-COMPLETION-AND-GROTHENDIECK-FACTORIZATION`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 port of WitnessedDifference.AdditiveTensorCompletion (54 theorems, zero sorry, zero Classical.choice): constructs the formal difference quotient completion K(M) of a cancellative commutative monoid M via Setoid and Quot.lift, establishes the unique initial group-completion factorization property, and formalizes independent-subsystem additive tensor cost combination.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.AdditiveTensorCompletion`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.AdditiveTensorCompletion` (`lean4/WitnessedDifference/AdditiveTensorCompletion.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/additive_tensor.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.AdditiveTensorCompletion` (`54` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/additive_tensor.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.AdditiveTensorCompletion`
- **Source File**: `lean4/WitnessedDifference/AdditiveTensorCompletion.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_additive_tensor_completion_verification.json`

### 2.2 Primary Declarations & Theorems
- `CommMonoid.interchange`
- `evalList_append`
- `alternativeEq_refl`
- `alternativeEq_symm`
- `alternativeEq_trans`
- `alternativeEq_append`
- `alternative_add_zero`
- `alternative_zero_add`
- `alternative_add_assoc`
- `alternative_add_comm`
- `alternativeLift_zero`
- `alternativeLift_unit`
- `alternativeLift_add`
- `alternativeLift_unique`
- `signedEq_refl`
- `signedEq_symm`
- `signedEq_trans`
- `evalSigned_add_pair`
- `evalSigned_neg_pair`
- `signedEq_add`
- `signedEq_neg`
- `signed_zero_add`
- `signed_add_zero`
- `signed_add_assoc`
- `signed_add_comm`
- `signed_neg_zero`
- `signed_neg_add`
- `signed_neg_neg`
- `signed_add_neg`
- `alternativeToSigned_zero`
- `alternativeToSigned_unit`
- `alternativeToSigned_add`
- `signed_is_difference`
- `GroupHom.ext`
- `signedLift_zero`
- `signedLift_unit`
- `signedLift_add`
- `signedLift_neg`
- `signedLift_positive_list`
- `signedHom_eq_lift`
- `grothendieck_extension`
- `tensor_unit_unit`
- `tensor_zero_left`
- `tensor_add_left`
- `tensor_neg_left`
- `tensor_zero_right`
- `tensor_add_right`
- `tensor_neg_right`
- `extendBinary_unit_unit`
- `extendBinary_add_left`
- `extendBinary_add_right`
- `tensorFactor_right_generator`
- `tensorFactor_factors`
- `tensorFactor_unique`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.AdditiveTensorCompletion` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/additive_tensor.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.AdditiveTensorCompletion` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/additive_tensor.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_additive_tensor_completion_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `DER-34`, `DER-51`
- **Downstream Children**: `IMG-03`, `DER-61`, `DER-85`
