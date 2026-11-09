---
id: "TFQ-0686"
code: "WDP-CH18-CLASSICAL-CORNER-KERNELS"
title: "classical-corner-stochastic-preservation-and-signed-witness"
stage: "06_wdp"
status: "DERIVED"
uuid: "d6b32075-8b4e-53ab-8d7b-91b60ca49683"
parents:
  - "TFQ-0678"
children:
  - "TFQ-0687"
ledger_rows:
  - "WDP-EXT-01"
lean_module: "WitnessedDifference.ClassicalCorner"
lean_theorems:
  - "mulVec_single_apply"
  - "stochastic_of_preservesStates"
  - "preservesStates_of_stochastic"
  - "preservesStates_iff_stochastic"
  - "column_eq_single_of_pos"
  - "permMatrix_isStochastic"
  - "perm_of_stochastic_inverse"
  - "reversible_iff_permutation"
  - "nonnegative_weights_force_permutations"
  - "permutation_update_relabels"
  - "permutation_isometry_int"
  - "signed_weights_break_the_corner"
  - "star_mul_self_eq_norm"
  - "int_sq_nonneg"
  - "gaussian_norm_nonneg"
  - "gaussian_unit_cases"
  - "unitary_column"
  - "gaussian_unitary_is_monomial"
  - "readout_of_monomial"
  - "gaussian_unitary_readout"
  - "gaussian_unitary_preserves_readout_fibres"
  - "unitary_package_is_classical"
  - "gaussian_run_readout"
  - "hadamard_similitude"
  - "hadamard_separates_fibre"
  - "hadamard_not_unitary"
  - "pythagorean_rotation_separates_fibre"
  - "half_mixer_separates_fibre"
  - "classical_corner_ends"
python_oracle: "code/python/src/wdp/chapters/ch18_quantum_audit.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0686: Classical Corner Stochastic Preservation And Signed Witness

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0686` (`WDP-CH18-CLASSICAL-CORNER-KERNELS`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Equivalence between column-stochastic matrices and probability simplex preservation, contrasted with signed quasi-bistochastic kernels. Constructively formalized in Lean 4.33.0 module WitnessedDifference.ClassicalCorner across 29 checked declaration(s): mulVec_single_apply, stochastic_of_preservesStates, preservesStates_of_stochastic, preservesStates_iff_stochastic, column_eq_single_of_pos, permMatrix_isStochastic....

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.ClassicalCorner`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.ClassicalCorner` (`lean4/WitnessedDifference/ClassicalCorner.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch18_quantum_audit.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.ClassicalCorner` (`29` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch18_quantum_audit.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.ClassicalCorner`
- **Source File**: `lean4/WitnessedDifference/ClassicalCorner.lean`
- **Verification Receipt**: `docs/wdp_classical_corner_verification.json`

### 2.2 Primary Declarations & Theorems
- `mulVec_single_apply`
- `stochastic_of_preservesStates`
- `preservesStates_of_stochastic`
- `preservesStates_iff_stochastic`
- `column_eq_single_of_pos`
- `permMatrix_isStochastic`
- `perm_of_stochastic_inverse`
- `reversible_iff_permutation`
- `nonnegative_weights_force_permutations`
- `permutation_update_relabels`
- `permutation_isometry_int`
- `signed_weights_break_the_corner`
- `star_mul_self_eq_norm`
- `int_sq_nonneg`
- `gaussian_norm_nonneg`
- `gaussian_unit_cases`
- `unitary_column`
- `gaussian_unitary_is_monomial`
- `readout_of_monomial`
- `gaussian_unitary_readout`
- `gaussian_unitary_preserves_readout_fibres`
- `unitary_package_is_classical`
- `gaussian_run_readout`
- `hadamard_similitude`
- `hadamard_separates_fibre`
- `hadamard_not_unitary`
- `pythagorean_rotation_separates_fibre`
- `half_mixer_separates_fibre`
- `classical_corner_ends`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.ClassicalCorner` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/chapters/ch18_quantum_audit.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.ClassicalCorner` for which the target invariant fails in `code/python/src/wdp/chapters/ch18_quantum_audit.py`, or by a receipt hash mismatch in `docs/wdp_classical_corner_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `TFQ-0678`
- **Downstream Children**: `TFQ-0687`
