---
id: "DER-34"
code: "WDP-FINITE-DISTINCTION-HORIZON-AND-MINIMAL-QUOTIENT"
title: "wdp_finite_distinction_horizon_and_minimal_quotient"
stage: "06_wdp"
status: "DERIVED"
uuid: "cb89ce74-cc8b-5f3a-8484-a7ad8422cd1f"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-05"
  - "DER-06"
  - "DER-21"
  - "DER-26"
children:
  - "DER-39"
  - "DER-40"
  - "DER-41"
  - "DER-60"
ledger_rows:
  - "N14"
  - "N15"
  - "N16"
  - "N22"
lean_module: "WitnessedDifference.FiniteDistinction"
lean_theorems:
  - "list_all_true"
  - "nat_beq_self"
  - "related_refl"
  - "related_symm"
  - "related_trans"
  - "related_mono"
  - "list_all_congr"
  - "related_stable"
  - "sharp_m5_bound"
  - "wordInAlphabet_nil"
  - "wordInAlphabet_cons"
  - "word_kernel_agreement"
  - "polyRelated_observe"
  - "polyRelated_mono"
  - "poly_word_kernel_agreement"
  - "strict_refinement_count_lower_bound"
  - "stabilization_horizon_le_card_sub_b0"
  - "runWord_sharpUpdate_replicate"
  - "sharp_chain_general_witness"
  - "isUpdateCongruence_iff_r1_eq_r0"
  - "r1_eq_r0_iff_forall_rn_eq_r0"
  - "forall_rn_eq_r0_iff_no_separating_word"
  - "no_escape_equivalence"
  - "exists_of_list_all_eq_false"
  - "related_observe_eq"
  - "shortest_separating_word"
  - "factored_report_preserves_polyRelated"
  - "factored_report_preserves_related"
  - "unfactored_report_splits_r0"
  - "rInfinity_iff_word_kernel"
  - "rInfinity_coarsest_congruence"
  - "stabilized_polyRelated_iff_rInfinity"
  - "minimal_runWord"
  - "minimal_deterministic_quotient_factorization"
python_oracle: "code/python/src/wdp/sameness_and_refinement.py"
test_tiers:
  unit: "code/python/tests/unit/test_sameness_and_refinement_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-34: Witnessed-Difference Finite Horizon Relations, Stabilization Pigeonhole Bound, No-Escape Congruence, and Minimal Deterministic Quotient

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-34` (`WDP-FINITE-DISTINCTION-HORIZON-AND-MINIMAL-QUOTIENT`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean4/WitnessedDifference/FiniteDistinction.lean, establishes finite-horizon Moore-machine indistinguishability relations R_n and word-kernel agreement (related_refl, related_symm, related_trans, related_mono, related_stable, word_kernel_agreement, poly_word_kernel_agreement), the partition-cardinality pigeonhole bound N <= |S| - b_0 and sharp chain witness (strict_refinement_count_lower_bound, stabilization_horizon_le_card_sub_b0, sharp_m5_bound, sharp_chain_general_witness), the four-way no-escape equivalence between R_0 update congruence, R_1 = R_0, R_n = R_0 for all n, and absence of separating words (isUpdateCongruence_iff_r1_eq_r0, r1_eq_r0_iff_forall_rn_eq_r0, forall_rn_eq_r0_iff_no_separating_word, no_escape_equivalence), recursive shortest separating word construction for pairs in R_n \ R_{n+1} (shortest_separating_word), endpoint-factored report preservation vs. unfactored report splitting (factored_report_preserves_polyRelated, factored_report_preserves_related, unfactored_report_splits_r0), and the minimal deterministic quotient S / R_infinity factorization (rInfinity_iff_word_kernel, rInfinity_coarsest_congruence, stabilized_polyRelated_iff_rInfinity, minimal_deterministic_quotient_factorization).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M1_carrier_multiplicity`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.FiniteDistinction`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.FiniteDistinction` (`lean4/WitnessedDifference/FiniteDistinction.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/sameness_and_refinement.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.FiniteDistinction` (`34` checked declaration(s)) and the executable checks in `code/python/src/wdp/sameness_and_refinement.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.FiniteDistinction`
- **Source File**: `lean4/WitnessedDifference/FiniteDistinction.lean`
- **Verification Receipt**: `docs/wdp_finite_distinction_verification.json`

### 2.2 Primary Declarations & Theorems
- `list_all_true`
- `nat_beq_self`
- `related_refl`
- `related_symm`
- `related_trans`
- `related_mono`
- `list_all_congr`
- `related_stable`
- `sharp_m5_bound`
- `wordInAlphabet_nil`
- `wordInAlphabet_cons`
- `word_kernel_agreement`
- `polyRelated_observe`
- `polyRelated_mono`
- `poly_word_kernel_agreement`
- `strict_refinement_count_lower_bound`
- `stabilization_horizon_le_card_sub_b0`
- `runWord_sharpUpdate_replicate`
- `sharp_chain_general_witness`
- `isUpdateCongruence_iff_r1_eq_r0`
- `r1_eq_r0_iff_forall_rn_eq_r0`
- `forall_rn_eq_r0_iff_no_separating_word`
- `no_escape_equivalence`
- `exists_of_list_all_eq_false`
- `related_observe_eq`
- `shortest_separating_word`
- `factored_report_preserves_polyRelated`
- `factored_report_preserves_related`
- `unfactored_report_splits_r0`
- `rInfinity_iff_word_kernel`
- `rInfinity_coarsest_congruence`
- `stabilized_polyRelated_iff_rInfinity`
- `minimal_runWord`
- `minimal_deterministic_quotient_factorization`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.FiniteDistinction` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/sameness_and_refinement.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.FiniteDistinction` for which the target invariant fails in `code/python/src/wdp/sameness_and_refinement.py`, or by a receipt hash mismatch in `docs/wdp_finite_distinction_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_sameness_and_refinement_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-05`, `DER-06`, `DER-21`, `DER-26`
- **Downstream Children**: `DER-39`, `DER-40`, `DER-41`, `DER-60`
