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
python_oracle: "code/python/src/wdp/chapters/ch03_symmetry_retention.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-39: Witnessed-Difference Finite-Word Behavioral Equivalence, Bounded Refinement Stabilization, and Coarsest Observable Quotient

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-39` (`WDP-BEHAVIORAL-QUOTIENT-FINITE-WORDS`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean4/WitnessedDifference/BehavioralQuotient.lean, establishes finite-word behavioral equivalence BehavioralEq as the greatest context-invariant relation inside readout equality (behavioral_eq_observation, behavioral_eq_action, greatest_invariant_relation), bounded-depth behavioral refinement and stabilization (bounded_zero_iff_observation, bounded_succ_iff, behavioral_eq_implies_bounded, stabilized_bounded_relation_iff_behavioral), quotient transition and observation descent (quotient_run, quotient_word_observation, quotient_eq_iff_behavioral_eq, unequal_classes_have_distinguishing_word), and unique comparison factorization from any readout-respecting transition congruence onto the observable behavioral quotient (comparison_preserves_readout, comparison_intertwines_action, comparison_commutes, comparison_surjective, comparison_unique, quotient_is_observable).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.BehavioralQuotient`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.BehavioralQuotient` (`lean4/WitnessedDifference/BehavioralQuotient.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch03_symmetry_retention.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.BehavioralQuotient` (`17` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch03_symmetry_retention.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.BehavioralQuotient`
- **Source File**: `lean4/WitnessedDifference/BehavioralQuotient.lean`
- **Verification Receipt**: `docs/wdp_behavioral_quotient_verification.json`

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
All declarations in `WitnessedDifference.BehavioralQuotient` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/chapters/ch03_symmetry_retention.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.BehavioralQuotient` for which the target invariant fails in `code/python/src/wdp/chapters/ch03_symmetry_retention.py`, or by a receipt hash mismatch in `docs/wdp_behavioral_quotient_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-05`, `DER-34`, `DER-35`
- **Downstream Children**: `DER-40`, `DER-41`, `DER-59`, `DER-69`
