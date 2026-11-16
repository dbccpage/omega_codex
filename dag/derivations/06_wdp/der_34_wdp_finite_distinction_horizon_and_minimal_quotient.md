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
rust_oracle: "code/rust/src/spine/succession/finite_distinction.rs"
test_tiers:
  unit: "code/rust/tests/spine/succession.rs"
  integration: "code/rust/checks/checks_g02/tests/test_wdp_earlier_layers_suites.rs"
  e2e: "code/rust/tests/spine/succession.rs"
  mutation: "code/rust/tests/spine/succession.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-34: Witnessed-Difference Finite Horizon Relations, Stabilization Pigeonhole Bound, No-Escape Congruence, and Minimal Deterministic Quotient

## §1. Mathematical Statement

### 1.1 Context & Scope
This node traces WD2-T2 and WD2-T6 from the archived claim ledgers into the active finite-distinction module. The standalone deposit records finite evidence for T2 and withdraws T6 for that package. The bundled ledger records the stronger evidence edition. [Standalone ledger](../../../atlas/archive/000_finite_obstruction_calculus/005_witnessed_difference_finite_distinction_carriers_and_history_escape/wd2_finite_distinction_carriers_and_history_escape_claim_ledger.md) · [Bundled ledger](../../../atlas/archive/000_finite_obstruction_calculus/006_witnessed_difference_programme/wd2_finite_distinction_carriers_and_history_escape_claim_ledger.md)

### 1.2 Formal Mathematical Statement
Wd2 formalizes finite-horizon relations and their word kernels, the no-escape equivalence, shortest separating words, endpoint-factored reports, and the greatest observation-preserving update congruence and minimal deterministic quotient. For WD2-T2, stabilization_horizon_le_card_sub_b0 establishes N ≤ cardS − b 0 for a supplied class-count sequence with strict growth before N and b N ≤ cardS. sharp_chain_general_witness exhibits a separating word of length m − 2 for m ≥ 2, and sharp_m5_bound checks selected five-state relations. Rust checks the first stable horizon on chains of sizes 2–9 and the count bound on sampled machines. Open in Lean are the class-count bridge for arbitrary finite machines and the exact first stable horizon of the sharp family. WD2-T6 is formalized by rInfinity_coarsest_congruence and minimal_deterministic_quotient_factorization.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M1_carrier_multiplicity`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.FiniteDistinction`.

### 1.4 Governing Obligation
A separate Lean result must connect the machine’s horizon relations to the class-count premises and establish the exact first stable horizon of the sharp family.

### 1.5 Claim Hygiene Scope
For T6, any readout-preserving, update-invariant setoid on one machine admits a unique comparison onto the all-word quotient. The proof preserves the readout and updates. The finite Rust checks exercise named instances of these laws.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.FiniteDistinction`
- **Source File**: `lean4/WitnessedDifference/FiniteDistinction.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/lean_receipts/wdp_finite_distinction_verification.json`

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
The [Lean verification receipt](lean_receipts/wdp_finite_distinction_verification.json) records Lean 4.33.0 and 34 checked declarations. The general count bound, sharp separating-word witness and quotient factorization use `propext` and `Quot.sound`. The greatest-congruence theorem and five-state witness are axiom-free.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
[The Rust finite-distinction mirror](../../../code/rust/src/spine/succession/finite_distinction.rs) implements horizon refinement, separating words and a quotient of a finite Moore machine.

### 3.2 Algorithmic Complexity
The horizon tests compare exact partitions at successive rounds and count the blocks. The sharp-chain census covers sizes 2 through 9. The tests use finite tables and words.

### 3.3 Exact Arithmetic & Refusal Semantics
State indices, transition symbols, horizon and class counts use integers. The Rust mirror expects a rectangular update table with target indices in the supplied carrier.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
A counterexample to the numerical implication must satisfy both the strict-growth and upper-bound hypotheses. A compatible congruence that separates the claimed quotient comparison laws would refute the corresponding factorization clause.

### 4.2 Concrete Negative Controls & Countermodels
`factored_report_preserves_and_unfactored_report_splits` compares preservation under a factored report with a concrete unfactored report that splits the horizon-zero relation.

### 4.3 Test Suite Integration
The `spine_succession` target includes `sharp_chain_general_witness_and_horizon_bound`, `horizon_bound_and_strict_refinement_count_on_sampled_machines` and `minimal_quotient_is_coarsest_congruence_and_factors_runs`. The earlier-layers suite includes `test_sharp_chain_pigeonhole_bound_and_shortest_separating_word` and `test_no_escape_congruence_factored_reports_and_minimal_quotient`. Run `cargo test --offline --manifest-path code/rust/Cargo.toml --test spine_succession finite_distinction`. [Spine test target](../../../code/rust/tests/spine/succession.rs) · [Earlier-layers suite](../../../code/rust/checks/checks_g02/tests/test_wdp_earlier_layers_suites.rs)

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-05`, `DER-06`, `DER-21`, `DER-26`
- **Downstream Children**: `DER-39`, `DER-40`, `DER-41`, `DER-60`
