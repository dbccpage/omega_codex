---
id: "DER-85"
code: "OWS-BRIDGE-PAIR-SCALARS-READOUT-NONSELECTION-AND-ONE-MECHANISM"
title: "ows_bridge_pair_scalars_readout_nonselection_and_one_mechanism"
stage: "06_wdp"
status: "DERIVED"
uuid: "29901aec-aefc-5e17-85e2-fb451eb3a6cd"
parents:
  - "DER-84"
  - "DER-62"
  - "DER-61"
  - "DER-60"
  - "DER-51"
  - "DER-50"
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
children:
  - "OWE-15"
  - "OWE-17"
  - "IMG-03"
  - "IMG-04"
ledger_rows:
  - "N20"
  - "N29"
  - "N30"
  - "N31"
lean_module: "OmegaCodex.Bridge"
lean_theorems:
  - "sqrt2_squares_to_two"
  - "conj_involutive"
  - "sqrt2_times"
  - "rt2double_add"
  - "quartic_rival_not_conserved"
  - "conjugate_state_divergence"
  - "conjugate_readout_reverses_order"
  - "cross_identity"
  - "quadratic_readout_conserves"
  - "quadratic_readout_sqrt2_homogeneous"
  - "quadratic_readout_conserves_normalized"
  - "quadratic_readout_is_sqrt2_homogeneous"
  - "conservation_on_grid"
  - "conjugate_sqrt2_homogeneous_on_grid"
  - "quadCapacity_conserves"
  - "quadCapacity_nonneg"
  - "quadCapacity_reciprocity"
  - "countCapacity_violates_law"
  - "polarization_identity"
  - "sum_sq_identity"
  - "gram_pairing_is_polarization"
  - "gram_capacity_conserves"
  - "no_integer_scalar_squares_to_two"
  - "shared_part_has_no_integer_normalizer"
  - "pairing_from_law"
  - "counting_third_order_sum_zero"
  - "indefinite_capacity_conserves"
  - "weak_positivity_does_not_give_pairing"
  - "no_counting_symmetry_mixes_sectors"
python_oracle: "code/python/src/wdp/chapters/ch22_synthesis_calculus.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-85: Pair Scalars a + b sqrt 2, Readout Non-Selection (Quartic and Conjugate Rivals, 625-Pair Grid), the Quadratic Capacity Law from the Two-Point Identity, the Gram Pairing as Polarization, the 2-Adic Normalizer Obstruction, and Finite Forms of Three Negative Boundaries

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-85` (`OWS-BRIDGE-PAIR-SCALARS-READOUT-NONSELECTION-AND-ONE-MECHANISM`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean/OmegaCodex/Bridge.lean, with the pair type Rt2 for a + b sqrt 2 (product, conjugation, decidable positivity; sqrt2_squares_to_two, conj_involutive, sqrt2_times, rt2double_add): on (3, 4, 0)/5 the quartic total moves from 337/625 = 1348/2500 to 9608/10000 = 2402/2500 under the two-sector comparison while the quadratic total stays 1 (quartic_rival_not_conserved); on the conjugate state (-(3 + 8 sqrt 2)/17, (12 - 2 sqrt 2)/17) the quadratic, conjugate, and midpoint readouts sum to 1 with sector weights (137 +- 48 sqrt 2)/289 and (152 -+ 48 sqrt 2)/289, the midpoint reads 1 + sqrt 2 to 3 and 3 + 2 sqrt 2 to 17 (conjugate_state_divergence), and the conjugate readout reverses the order declared by the cost on (sqrt 2 - 1, 1) (conjugate_readout_reverses_order); the quadratic readout conserves the comparison total on all pair scalars and is sqrt 2-homogeneous (cross_identity, quadratic_readout_conserves, quadratic_readout_sqrt2_homogeneous, quadratic_readout_conserves_normalized, quadratic_readout_is_sqrt2_homogeneous), and all three readouts conserve on the 625-pair grid (conservation_on_grid, conjugate_sqrt2_homogeneous_on_grid); the two-sector quadratic capacity satisfies the law as DER-62's two-point identity per sector, is nonnegative, and is reciprocal (quadCapacity_conserves, quadCapacity_nonneg, quadCapacity_reciprocity) while the counting capacity violates the law at (e1, e2) (countCapacity_violates_law); DER-61's pairing is the polarization of its own self-pairing and that self-pairing satisfies the law (polarization_identity, sum_sq_identity, gram_pairing_is_polarization, gram_capacity_conserves); no integer scalar squares to 2 and none normalizes the shared part of e1, e2 (no_integer_scalar_squares_to_two via DER-62's int_two_mul_sq_ne_sq, shared_part_has_no_integer_normalizer); under the law the polarized pairing exists with symmetry, additivity, integer homogeneity and pol u u = 4 cap u (pairing_from_law). Finite boundaries: the third-order sum of the counting cost vanishes on nonnegative stagings while the same cost reaches 4 (counting_third_order_sum_zero with DER-83's pr_account_reaches_four); an indefinite capacity satisfies the law and is nonnegative on e1, e2, e1 + e2 but negative on e1 - e2 (indefinite_capacity_conserves, weak_positivity_does_not_give_pairing); no cost-preserving symmetry of the counting account sends e1 to (1, 1) (no_counting_symmetry_mixes_sectors). Declared: the fixed embedding of pair scalars; the continuous statements of the boundaries stay Supplied.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `OmegaCodex.Bridge`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `OmegaCodex.Bridge` (`lean4/OmegaCodex/Bridge.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `OmegaCodex.Bridge` (`29` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch22_synthesis_calculus.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `OmegaCodex.Bridge`
- **Source File**: `lean4/OmegaCodex/Bridge.lean`
- **Verification Receipt**: `docs/omega_codex_bridge_verification.json`

### 2.2 Primary Declarations & Theorems
- `sqrt2_squares_to_two`
- `conj_involutive`
- `sqrt2_times`
- `rt2double_add`
- `quartic_rival_not_conserved`
- `conjugate_state_divergence`
- `conjugate_readout_reverses_order`
- `cross_identity`
- `quadratic_readout_conserves`
- `quadratic_readout_sqrt2_homogeneous`
- `quadratic_readout_conserves_normalized`
- `quadratic_readout_is_sqrt2_homogeneous`
- `conservation_on_grid`
- `conjugate_sqrt2_homogeneous_on_grid`
- `quadCapacity_conserves`
- `quadCapacity_nonneg`
- `quadCapacity_reciprocity`
- `countCapacity_violates_law`
- `polarization_identity`
- `sum_sq_identity`
- `gram_pairing_is_polarization`
- `gram_capacity_conserves`
- `no_integer_scalar_squares_to_two`
- `shared_part_has_no_integer_normalizer`
- `pairing_from_law`
- `counting_third_order_sum_zero`
- `indefinite_capacity_conserves`
- `weak_positivity_does_not_give_pairing`
- `no_counting_symmetry_mixes_sectors`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `OmegaCodex.Bridge` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `OmegaCodex.Bridge` for which the target invariant fails in `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`, or by a receipt hash mismatch in `docs/omega_codex_bridge_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `DER-84`, `DER-62`, `DER-61`, `DER-60`, `DER-51`, `DER-50`, `OWE-01`, `OWE-03`, `OWE-04`
- **Downstream Children**: `OWE-15`, `OWE-17`, `IMG-03`, `IMG-04`
