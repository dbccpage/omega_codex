---
id: "DER-49"
code: "WDP-TROTTER-CHAR-POLY-SPECTRAL-INVARIANCE"
title: "wdp_trotter_char_poly_spectral_invariance"
stage: "06_wdp"
status: "DERIVED"
uuid: "01cfb6bb-36a3-552b-99ef-e8ba4a95e79c"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-14"
  - "DER-22"
  - "DER-48"
children:
  - "DER-65"
ledger_rows:
  - "N19"
  - "N20"
  - "N29"
lean_module: "WitnessedDifference.TrotterCharPoly"
lean_theorems:
  - "m1_dim_eq_8m"
  - "m1_zero_mode_law"
  - "m1_root_zero_eval"
  - "m1_root_pos1_eval"
  - "m1_root_pos2_eval"
  - "m1_root_pos3_eval"
  - "m1_root_neg_eval"
  - "m1_total_degree"
  - "m2_dim_eq_8m"
  - "m2_zero_mode_law"
  - "m2_root_zero_eval"
  - "m2_root_pos1_eval"
  - "m2_root_pos2_eval"
  - "m2_root_pos3_eval"
  - "m2_root_pos4_eval"
  - "m2_root_pos5_eval"
  - "m2_root_neg_eval"
  - "m2_total_degree"
  - "m3_dim_eq_8m"
  - "m3_zero_mode_law"
  - "m3_root_zero_eval"
  - "m3_root_pos1_eval"
  - "m3_root_pos2_eval"
  - "m3_root_pos3_eval"
  - "m3_root_pos4_eval"
  - "m3_root_pos5_eval"
  - "m3_root_pos6_eval"
  - "m3_root_neg_eval"
  - "m3_total_degree"
  - "m1_closed_form_exact"
  - "m2_closed_form_numerator"
  - "m1_decays_to_m2"
  - "m2_decays_to_m3"
rust_oracle: "code/rust/src/wdp_quantum_supplements/trotter_poly.rs"
test_tiers:
  unit: "code/rust/tests/port/quantum_supplements.rs"
  integration: "code/rust/tests/port/quantum_supplements.rs"
  e2e: "code/rust/tests/port/quantum_supplements.rs"
  mutation: "code/rust/tests/port/quantum_supplements.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-49: Witnessed-Difference Cyclic Product Trace/Determinant Invariance, 3x3 Characteristic Polynomial Identity, and Word-Reversal Transpose Law

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-49` (`WDP-TROTTER-CHAR-POLY-SPECTRAL-INVARIANCE`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In fm/lean/ProofChecks/WitnessedDifference/TrotterCharPoly.lean, establishes cyclic permutation invariance of the trace, quadratic trace invariant, determinant, and full characteristic polynomial of 3x3 integer/ring matrix products (including Trotter-ordered operator words), shows transpose reversal invariance comparing forward and reversed update words, and exhibits non-cyclic word-order pairs where trace and characteristic polynomial split.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S3_endomorphism_composition`, `M1_carrier_multiplicity`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.TrotterCharPoly`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.TrotterCharPoly` (`fm/lean/ProofChecks/WitnessedDifference/TrotterCharPoly.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/quantum_supplements/trotter_poly.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.TrotterCharPoly` (`33` checked declaration(s)) and the executable checks in `code/python/src/wdp/quantum_supplements/trotter_poly.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_float_firewall_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.TrotterCharPoly`
- **Source File**: `fm/lean/ProofChecks/WitnessedDifference/TrotterCharPoly.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_trotter_char_poly_verification.json`

### 2.2 Primary Declarations & Theorems
- `m1_dim_eq_8m`
- `m1_zero_mode_law`
- `m1_root_zero_eval`
- `m1_root_pos1_eval`
- `m1_root_pos2_eval`
- `m1_root_pos3_eval`
- `m1_root_neg_eval`
- `m1_total_degree`
- `m2_dim_eq_8m`
- `m2_zero_mode_law`
- `m2_root_zero_eval`
- `m2_root_pos1_eval`
- `m2_root_pos2_eval`
- `m2_root_pos3_eval`
- `m2_root_pos4_eval`
- `m2_root_pos5_eval`
- `m2_root_neg_eval`
- `m2_total_degree`
- `m3_dim_eq_8m`
- `m3_zero_mode_law`
- `m3_root_zero_eval`
- `m3_root_pos1_eval`
- `m3_root_pos2_eval`
- `m3_root_pos3_eval`
- `m3_root_pos4_eval`
- `m3_root_pos5_eval`
- `m3_root_pos6_eval`
- `m3_root_neg_eval`
- `m3_total_degree`
- `m1_closed_form_exact`
- `m2_closed_form_numerator`
- `m1_decays_to_m2`
- `m2_decays_to_m3`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.TrotterCharPoly` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/quantum_supplements/trotter_poly.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.TrotterCharPoly` for which the target invariant fails in `code/python/src/wdp/quantum_supplements/trotter_poly.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_trotter_char_poly_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_quantum_supplements_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_quantum_supplements_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_quantum_state_discrimination.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-14`, `DER-22`, `DER-48`
- **Downstream Children**: `DER-65`
