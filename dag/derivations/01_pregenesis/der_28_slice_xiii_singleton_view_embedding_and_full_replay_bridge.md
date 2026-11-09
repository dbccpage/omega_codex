---
id: "DER-28"
code: "SLICE-XIII-SINGLETON-VIEW-EMBEDDING-AND-FULL-REPLAY-BRIDGE"
title: "slice_xiii_singleton_view_embedding_and_full_replay_bridge"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "3f36d92f-5d39-5fef-9ee5-f82765854189"
parents:
  - "OWE-01"
  - "OWE-03"
  - "DER-09"
  - "DER-19"
children:
  - "OWE-12"
  - "DER-56"
ledger_rows:
  - "N17"
  - "OQ-08"
  - "RT-12"
lean_module: "InternalMetatheory"
lean_theorems:
  - "oq08_full_guard_trace_commutes_at_zero_adm_ret_cost"
  - "singleton_view_bounded_eq"
  - "singleton_view_mem_map_iff"
  - "embedHWorld_commutes_admit_require_budget"
  - "embedHWorld_addView_commutes_of_novel_separating_licensed"
  - "embedHWorld_addView_accepted_iff"
python_oracle: "audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-28: FullWDPWorld Multi-Step Trace Replay Commutation and Exact Singleton-View HWorld-to-Represented Guard Equivalence

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-28` (`SLICE-XIII-SINGLETON-VIEW-EMBEDDING-AND-FULL-REPLAY-BRIDGE`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Establishes multi-step trace commutation between FullWDPWorld and pinned legacy Represented.World replay at zero admission/retention cost (oq08_full_guard_trace_commutes_at_zero_adm_ret_cost), constructs the singleton-view embedding embedHWorld : HWorld -> Bool -> World and event map embedHEv : HEv -> Event (singleton_view_bounded_eq, singleton_view_mem_map_iff), shows unconditional commutation on admitTok, require, and setBudget events (embedHWorld_commutes_admit_require_budget), and characterizes exact addView step agreement iff v notin hw.views, increaseB (embedHWorld hw licensed) [v] = true, and licensed = true (embedHWorld_addView_commutes_of_novel_separating_licensed, embedHWorld_addView_accepted_iff), narrowing OWE-12 to non-singleton multi-locus views and prose-level cost-accounting reconciliation.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`, `S5_additive_cost_target`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `InternalMetatheory`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `InternalMetatheory` (`lean4/InternalMetatheory.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `InternalMetatheory` (`6` checked declaration(s)) and the executable checks in `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `InternalMetatheory`
- **Source File**: `lean4/InternalMetatheory.lean`
- **Verification Receipt**: `docs/internal_metatheory_verification.json`

### 2.2 Primary Declarations & Theorems
- `oq08_full_guard_trace_commutes_at_zero_adm_ret_cost`
- `singleton_view_bounded_eq`
- `singleton_view_mem_map_iff`
- `embedHWorld_commutes_admit_require_budget`
- `embedHWorld_addView_commutes_of_novel_separating_licensed`
- `embedHWorld_addView_accepted_iff`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `InternalMetatheory` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i64`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `InternalMetatheory` for which the target invariant fails in `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py`, or by a receipt hash mismatch in `docs/internal_metatheory_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `DER-09`, `DER-19`
- **Downstream Children**: `OWE-12`, `DER-56`
