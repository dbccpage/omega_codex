---
id: "DER-24"
code: "OQ-05-REGIME4-TRANSITION-TO-CLASS-COUNT-BRIDGE"
title: "oq_05_regime4_transition_to_class_count_bridge"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "769f3410-e60c-5db1-9185-0f780bfd8a09"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-06"
children:
  - "DER-08"
  - "DER-33"
ledger_rows:
  - "N16"
  - "OQ-05"
  - "RT-09"
lean_module: "MinimalSeparation"
lean_theorems:
  - "mem_foldr_append_iff"
  - "mem_allSlotOptions4_iff"
  - "mem_allSlotLists4_iff"
  - "mem_allWfCtxs4_iff"
  - "list_all_eq_true_iff4"
  - "list_all_eq_false_iff4"
  - "derivable4Bool_beq_eq_true_iff"
  - "derivable4Bool_beq_eq_false_iff"
  - "collapsed4_iff_collapsed4Bool"
  - "separable4_iff_collapsed4Bool_false"
  - "hasEarlierEquiv4_iff"
  - "hasEarlierEquiv4_eq_false_iff"
  - "isRep4_iff"
  - "isRep4_eq_false_iff"
  - "classCount4_le"
  - "classCount4_pos_of_pos"
  - "classCount4_mono_of_imp"
  - "classCount4_strict_mono_of_witness"
  - "collapsed4Bool_boolEquivOn4"
  - "exists_rep_of_equiv4_aux"
  - "exists_rep_of_equiv4"
  - "isRep4_imp_of_refines"
  - "exists_new_rep_of_strictRefinementOn4"
  - "strict_refinement_classCount4_inc"
  - "regimeClassCount4_le"
  - "regimeClassCount4_pos"
  - "strictRegimeTransition4_to_strictRefinementOn4"
  - "regime4_strict_class_count_growth"
  - "getD_append_last4"
  - "mem_insertNew4_iff"
  - "applyDelta4_freshUnaryDelta4"
  - "stepFreshUnary4_strict_transition"
  - "stepFreshUnary4_class_count_growth"
  - "regimeRefinementRun4_to_quotRefRun"
  - "regimeRefinementRun4_round_bound"
  - "rt09_class_count_comparison"
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-24: General Regime4 Transition-to-Class-Count Growth Bridge and Fresh-Unary Refinement Bound (OQ-05 / RT-09)

- **Statement** Bridges arbitrary strict `Regime4` refinement sequences constructively to class-count bounds (`regime4_strict_class_count_growth`, `regimeRefinementRun4_to_quotRefRun`), showing constructive Boolean equivalence (`collapsed4_iff_collapsed4Bool`), canonical representative counting (`classCount4_strict_mono_of_witness`), concrete fresh-unary transitions (`stepFreshUnary4_strict_transition`), and an `m <= r.data - 1` round bound (`regimeRefinementRun4_round_bound`) matching the `RT-09` comparison (`rt09_class_count_comparison`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host`, `M2_indexed_context_family`, and `M3_step_history_dynamics` (`OWE-01`, `OWE-04`), extending `DER-06` and discharging the former `OWE-11` bridge for `DER-08`. Task: strictly increase equivalence-class count to full separation on `r.data` states; comparison class: `RegimeRefinementRun4` sequences vs `n*(n-1)/2` pair steps; cost measure: step count `m <= r.data - 1`.

- **Discharges / Extends** Discharges former `OWE-11` by linking concrete `Regime4` fresh-unary transitions (`freshUnaryDelta4`) to abstract `QuotRefRun` class counts (`DER-08`).

- **Counterexamples / Excluded Scope** The `m <= r.data - 1` bound applies specifically to `RegimeRefinementRun4` transitions that strictly refine the equivalence classes at every step (`StrictRefinementOn4`); arbitrary non-fresh updates that re-collapse unrequested pairs (`DER-08` `RT-09`) do not satisfy strict refinement and fall outside the bound.

- **Lean / Rust / Receipt Pointers** [MinimalSeparation Lean](../../../fm/lean/AnomalonCosmos/MinimalSeparation.lean) · [Lean receipt](evidence/lean_receipts/minimal_separation_verification.json) · [Rust WDP module](../../../code/rust/wdp/genesis_and_sn.rs) · [Rust WDP tests](../../../code/rust/tests/port/wdp/modules.rs)

countermodel: A transition adding an instance that re-collapses two separated states (`rt09_unrequested_pair_recollapse_witness` in `DER-08`) fails `StrictRefinementOn4` and breaks `regimeRefinementRun4_to_quotRefRun`.

obstructs: The `Regime4` class-count growth bound cannot apply to step sequences unless each transition enforces `StrictRefinementOn4` (e.g., via `freshUnaryDelta4`).

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-24` (`OQ-05-REGIME4-TRANSITION-TO-CLASS-COUNT-BRIDGE`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Discharges the general Regime4 transition-to-class-count growth bridge (formerly OWE-11) in Lean 4.33.0 across all five components: (1) finite-carrier context enumeration (allSlotOptions4, allSlotLists4, allWfCtxs4, mem_allWfCtxs4_iff) and constructive boolean equivalence collapsed4Bool (collapsed4_iff_collapsed4Bool, separable4_iff_collapsed4Bool_false); (2) canonical least-element class representative counting on {0, ..., n - 1} (hasEarlierEquiv4, isRep4, classCount4, regimeClassCount4, classCount4_strict_mono_of_witness); (3) constructive canonical representative extraction (BoolEquivOn4, exists_rep_of_equiv4, StrictRefinementOn4, exists_new_rep_of_strictRefinementOn4, strict_refinement_classCount4_inc); (4) general StrictRegimeTransition4 class-count growth (regime4_strict_class_count_growth) and concrete fresh-unary form transitions (freshUnaryDelta4, stepFreshUnary4, applyDelta4_freshUnaryDelta4, stepFreshUnary4_strict_transition, stepFreshUnary4_class_count_growth); and (5) functorial bridge from m-step RegimeRefinementRun4 sequences to QuotRefRun (regimeRefinementRun4_to_quotRefRun, regimeRefinementRun4_round_bound m <= r.data - 1) and the RT-09 class-count comparison (rt09_class_count_comparison).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M2_indexed_context_family`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `MinimalSeparation`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `MinimalSeparation` (`fm/lean/Studies/MinimalSeparation.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `MinimalSeparation` (`36` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `MinimalSeparation`
- **Source File**: `fm/lean/Studies/MinimalSeparation.lean`
- **Verification Receipt**: `dag/derivations/01_pregenesis/evidence/lean_receipts/minimal_separation_verification.json`

### 2.2 Primary Declarations & Theorems
- `mem_foldr_append_iff`
- `mem_allSlotOptions4_iff`
- `mem_allSlotLists4_iff`
- `mem_allWfCtxs4_iff`
- `list_all_eq_true_iff4`
- `list_all_eq_false_iff4`
- `derivable4Bool_beq_eq_true_iff`
- `derivable4Bool_beq_eq_false_iff`
- `collapsed4_iff_collapsed4Bool`
- `separable4_iff_collapsed4Bool_false`
- `hasEarlierEquiv4_iff`
- `hasEarlierEquiv4_eq_false_iff`
- `isRep4_iff`
- `isRep4_eq_false_iff`
- `classCount4_le`
- `classCount4_pos_of_pos`
- `classCount4_mono_of_imp`
- `classCount4_strict_mono_of_witness`
- `collapsed4Bool_boolEquivOn4`
- `exists_rep_of_equiv4_aux`
- `exists_rep_of_equiv4`
- `isRep4_imp_of_refines`
- `exists_new_rep_of_strictRefinementOn4`
- `strict_refinement_classCount4_inc`
- `regimeClassCount4_le`
- `regimeClassCount4_pos`
- `strictRegimeTransition4_to_strictRefinementOn4`
- `regime4_strict_class_count_growth`
- `getD_append_last4`
- `mem_insertNew4_iff`
- `applyDelta4_freshUnaryDelta4`
- `stepFreshUnary4_strict_transition`
- `stepFreshUnary4_class_count_growth`
- `regimeRefinementRun4_to_quotRefRun`
- `regimeRefinementRun4_round_bound`
- `rt09_class_count_comparison`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `MinimalSeparation` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_and_sn.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `MinimalSeparation` for which the target invariant fails in `code/python/src/wdp/genesis_and_sn.py`, or by a receipt hash mismatch in `dag/derivations/01_pregenesis/evidence/lean_receipts/minimal_separation_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-06`
- **Downstream Children**: `DER-08`, `DER-33`
