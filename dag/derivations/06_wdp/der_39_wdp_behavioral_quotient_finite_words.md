---
id: "DER-39"
code: "WDP-BEHAVIORAL-QUOTIENT-FINITE-WORDS"
title: "wdp_behavioral_quotient_finite_words"
stage: "06_wdp"
status: "DERIVED"
uuid: "12a92e3a-5a70-5c13-ad03-722f561a0b73"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-05"
  - "DER-34"
  - "DER-35"
children:
  - "DER-40"
  - "DER-41"
  - "DER-59"
  - "DER-69"
ledger_rows:
  - "N14"
  - "N15"
  - "N16"
lean_module: "WitnessedDifference.BehavioralQuotient"
lean_theorems:
  - "behavioral_eq_observation"
  - "behavioral_eq_action"
  - "greatest_invariant_relation"
  - "bounded_zero_iff_observation"
  - "bounded_succ_iff"
  - "behavioral_eq_implies_bounded"
  - "stabilized_bounded_relation_iff_behavioral"
  - "quotient_run"
  - "quotient_word_observation"
  - "quotient_eq_iff_behavioral_eq"
  - "unequal_classes_have_distinguishing_word"
  - "comparison_preserves_readout"
  - "comparison_intertwines_action"
  - "comparison_commutes"
  - "comparison_surjective"
  - "comparison_unique"
  - "quotient_is_observable"
rust_oracle: "code/rust/src/presentation/observers/behavioral.rs"
test_tiers:
  unit: "code/rust/tests/presentation/observers.rs"
  integration: "code/rust/checks/checks_g02/tests/test_wdp_earlier_layers_suites.rs"
  e2e: "code/rust/tests/presentation/observers.rs"
  mutation: "code/rust/tests/presentation/observers.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-39: Witnessed-Difference Finite-Word Behavioral Equivalence, Bounded Refinement Stabilization, and Coarsest Observable Quotient

## §1. Mathematical Statement

### 1.1 Context & Scope
This node traces the greatest behavioral congruence and minimal quotient of the exact-readout case of WDP-CH03-O01. [Archived Appendix I.1](../../../atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/witnessed_difference_programme.md#i1-greatest-behavioral-congruence-and-minimal-quotient)

### 1.2 Formal Mathematical Statement
For total labelled actions and exact readout equality, BehavioralEq is the greatest readout-respecting action-invariant relation. Bounded word agreement equals BehavioralEq at any supplied stable depth. The behavioral quotient preserves word readouts, is observable, and receives a unique surjective comparison preserving readouts and actions from every compatible quotient of the same machine. This covers the greatest-relation and minimal-quotient clauses of WDP-CH03-O01. The finite termination bound and the two-machine classification by quotient isomorphism are separate Lean obligations.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.BehavioralQuotient`.

### 1.4 Governing Obligation
The Lean stabilization equivalence assumes a stable depth. The finite termination bound, the comparison between two machines by quotient isomorphism, and an adapter for declared report equivalences are outside this module’s checked correspondence.

### 1.5 Claim Hygiene Scope
All finite words are composed from the supplied labelled actions. The comparison theorem is between quotients of the same machine.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.BehavioralQuotient`
- **Source File**: `lean4/WitnessedDifference/BehavioralQuotient.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_behavioral_quotient_verification.json`

### 2.2 Primary Declarations & Theorems
- `behavioral_eq_observation`
- `behavioral_eq_action`
- `greatest_invariant_relation`
- `bounded_zero_iff_observation`
- `bounded_succ_iff`
- `behavioral_eq_implies_bounded`
- `stabilized_bounded_relation_iff_behavioral`
- `quotient_run`
- `quotient_word_observation`
- `quotient_eq_iff_behavioral_eq`
- `unequal_classes_have_distinguishing_word`
- `comparison_preserves_readout`
- `comparison_intertwines_action`
- `comparison_commutes`
- `comparison_surjective`
- `comparison_unique`
- `quotient_is_observable`

### 2.3 Axiom Audit & Proof Tactics
The [Lean verification receipt](evidence/lean_receipts/wdp_behavioral_quotient_verification.json) records the elaborated module in Lean 4.33.0 and its axiom dependencies. Both the greatest-relation theorem and the conditional stabilization theorem are axiom-free. The comparison-map uniqueness and surjectivity theorems use `Quot.sound`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
[The Rust Moore machine](../../../code/rust/src/presentation/observers/behavioral.rs) uses exact readouts and dense deterministic transition tables. It constructs the stable partition, quotient and comparison map.

### 3.2 Algorithmic Complexity
Each implemented round groups states by their exact readout and the blocks of their successors under the supplied contexts. Strict refinements in the finite Rust table can only increase the block count. The Lean stabilization-correctness theorem takes one-step stability as a premise.

### 3.3 Exact Arithmetic & Refusal Semantics
The Rust constructor validates dimensions and target indices. The quotient operation requires a readout-respecting, action-invariant partition.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
A commuting comparison that changes the readout or an update, or two different maps commuting with the same quotient projections, would refute the corresponding quotient claim.

### 4.2 Concrete Negative Controls & Countermodels
`der_39_mutation_non_congruence_refused` supplies a partition that merges different readouts and one without action stability. Both are refused.

### 4.3 Test Suite Integration
The direct fixture `der_39_comparison_map_laws` checks projection commutation, readouts, actions and surjectivity, then enumerates all 5⁶ candidate maps to check uniqueness. The registered earlier-layers suite, `test_behavioral_quotient_stabilization_and_comparison_universality`, checks when the partition of a six-state machine stabilizes. Run `cargo test --offline --manifest-path code/rust/Cargo.toml --test presentation_observers der_39_`. [Direct suite](../../../code/rust/tests/presentation/observers.rs) · [Earlier-layers suite](../../../code/rust/checks/checks_g02/tests/test_wdp_earlier_layers_suites.rs)

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-05`, `DER-34`, `DER-35`
- **Downstream Children**: `DER-40`, `DER-41`, `DER-59`, `DER-69`
