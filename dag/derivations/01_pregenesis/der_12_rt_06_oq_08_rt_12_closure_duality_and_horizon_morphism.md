---
id: "DER-12"
code: "RT-06-OQ-08-RT-12-CLOSURE-DUALITY-AND-HORIZON-MORPHISM"
title: "rt_06_oq_08_rt_12_closure_duality_and_horizon_morphism"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "3b585702-ab56-547e-a0ca-789866de78f1"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-12"
  - "DER-05"
  - "DER-09"
children:
  - "IMG-02"
ledger_rows:
  - "N18"
  - "N32"
  - "OQ-08"
  - "RT-06"
  - "RT-12"
lean_module: "RetentionAndRefusal"
lean_theorems:
  - "transpose_self_left"
  - "transpose_involutive"
  - "closure_failure_iff_internal_symmetry_break"
  - "common_refinement_closes_current_obstruction"
  - "oq08_refinement_commutes_at_zero_adm_ret_cost"
  - "oq08_trace_commutes_at_zero_adm_ret_cost"
  - "oq08_five_gate_strictly_finer_when_adm_priced"
  - "rt12_guarded_refinement_commutes_at_zero_adm_ret_cost"
rust_oracle: "code/rust/src/wdp/sameness_and_refinement.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/cochains_obstruction.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-12: Simplified-Model WDPWorld / HWorld Guarded Commutation at Zero Admission/Retention Cost (OQ-08)

- **Statement** (Classification: `DERIVED_CONDITIONALLY` on simplified guard and zero-cost terms.) In the simplified horizon model (`WDPWorld` / `HWorld`) omitting full `Represented.World` guard checks, guarded refinement steps commute with projection when `c_adm = c_ret = 0` (`oq08_refinement_commutes_at_zero_adm_ret_cost`, `rt12_guarded_refinement_commutes_at_zero_adm_ret_cost`). When acceptance fee `c_adm` is strictly positive, the 5-gate model is strictly finer (`oq08_five_gate_strictly_finer_when_adm_priced`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host`, `S4_retention_state_bit`, `S5_additive_cost_target`, and `wdp_ch01_d03_full_represented_world_bridge_terms` (`OWE-01`, `OWE-03`, `OWE-12`), extending `DER-05` and `DER-09`. Zero acceptance/retention cost (`c_adm = c_ret = 0`) and singleton-locus scope hold explicitly; multi-locus alignment remains under `OWE-12`.

- **Discharges / Extends** Discharges zero-cost commutation within `WDPWorld` / `HWorld`, shows transpose involution (`transpose_involutive`), and frames the four discrepancy regressions in `DER-19` plus singleton-view equivalence in `DER-28`.

- **Counterexamples / Excluded Scope** Does NOT hold unconditionally for legacy `Represented.World` when any of the 4 discrepancy guards fire (`DER-19`), nor for strictly positive `c_adm` (`oq08_five_gate_strictly_finer_when_adm_priced`). Multi-locus non-singleton prose `WDP-CH01-D03` alignment remains OWED (`OWE-12`).

- **Lean / Rust / Receipt Pointers** [RetentionAndRefusal Lean](../../../fm/lean/AnomalonCosmos/loose_files/RetentionAndRefusal.lean) · [Lean receipt](../integration/evidence/lean_receipts/retention_and_refusal_verification.json) · [Rust sameness module](../../../code/rust/wdp/sameness_and_refinement.rs) · [Rust cochains/obstruction tests](../../../code/rust/tests/port/wdp/cochains_obstruction.rs)

countermodel: With `c_adm > 0` or under any of the four `Represented.World` discrepancy guards (`DER-19`), simplified `HWorld` admits transitions that the guarded 5-gate world rejects (`oq08_five_gate_strictly_finer_when_adm_priced`).

obstructs: Simplified `HWorld` commutation at zero `c_adm`/`c_ret` cost cannot extend unconditionally to priced `c_adm` steps or unguarded multi-locus `Represented.World` transitions.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-12` (`RT-06-OQ-08-RT-12-CLOSURE-DUALITY-AND-HORIZON-MORPHISM`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
In a simplified horizon model (WDPWorld / HWorld) that omits Represented.World guard conditions, guarded refinement steps commute with projection at c_adm = c_ret = 0 (rt12_guarded_refinement_commutes_at_zero_adm_ret_cost); DER-19 and DER-28 establish the 4 concrete guard-discrepancy regressions, adapted 5-gate FullWDPWorld single-step and multi-step replay commutation, and exact singleton-view HWorld-to-Represented guard equivalence (embedHWorld_addView_accepted_iff), while non-singleton multi-locus prose WDP-CH01-D03 alignment remains OWED (OWE-12).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`, `S5_additive_cost_target`, `wdp_ch01_d03_full_represented_world_bridge_terms`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `RetentionAndRefusal`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `RetentionAndRefusal` (`fm/lean/RetentionAndRefusal.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/sameness_and_refinement.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `RetentionAndRefusal` (`8` checked declaration(s)) and the executable checks in `code/python/src/wdp/sameness_and_refinement.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `RetentionAndRefusal`
- **Source File**: `fm/lean/RetentionAndRefusal.lean`
- **Verification Receipt**: `dag/derivations/integration/evidence/lean_receipts/retention_and_refusal_verification.json`

### 2.2 Primary Declarations & Theorems
- `transpose_self_left`
- `transpose_involutive`
- `closure_failure_iff_internal_symmetry_break`
- `common_refinement_closes_current_obstruction`
- `oq08_refinement_commutes_at_zero_adm_ret_cost`
- `oq08_trace_commutes_at_zero_adm_ret_cost`
- `oq08_five_gate_strictly_finer_when_adm_priced`
- `rt12_guarded_refinement_commutes_at_zero_adm_ret_cost`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `RetentionAndRefusal` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `RetentionAndRefusal` for which the target invariant fails in `code/python/src/wdp/sameness_and_refinement.py`, or by a receipt hash mismatch in `dag/derivations/integration/evidence/lean_receipts/retention_and_refusal_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_sameness_and_refinement_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-12`, `DER-05`, `DER-09`
- **Downstream Children**: `IMG-02`
