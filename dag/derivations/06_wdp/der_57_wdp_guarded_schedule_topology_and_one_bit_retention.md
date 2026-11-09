---
id: "DER-57"
code: "WDP-GUARDED-SCHEDULE-TOPOLOGY-AND-ONE-BIT-RETENTION"
title: "wdp_guarded_schedule_topology_and_one_bit_retention"
stage: "06_wdp"
status: "DERIVED"
uuid: "43ba7bf3-13d0-5dca-bae8-632b7f263e8d"
parents:
  - "OWE-01"
  - "OWE-03"
  - "DER-33"
  - "DER-42"
children:
  - "OWE-12"
  - "IMG-02"
  - "DER-72"
ledger_rows:
  - "OQ-08"
  - "RT-12"
  - "N28"
  - "N33"
lean_module: "WitnessedDifference.GuardedScheduleTopology"
lean_theorems:
  - "prefixSafe_nil"
  - "prefixSafe_start"
  - "prefixSafe_finish"
  - "replay_iff_prefixSafe"
  - "replay_exists_iff_prefixSafe"
  - "prefixSafe_of_total_starts_le"
  - "startsFirst_perm"
  - "all_refinements_safe_iff"
  - "all_refinements_replay_iff"
  - "block_capacity_iff"
  - "earlyFinish_starts_positive"
  - "earlyFinish_start"
  - "earlyFinish_finish"
  - "maximal_capacity_safe_iff"
  - "maximal_capacity_replay_iff"
  - "taggedStartsFirst_perm"
  - "starts_of_start_filter"
  - "finishes_of_start_filter"
  - "tagged_all_refinements_replay_iff"
  - "tagged_refinement_endpoint"
  - "rank_increases_on_path"
  - "strict_rank_excludes_cycle"
  - "endpoint_constraints_exclude_cycle"
  - "endpoint_inequality_on_path"
  - "active_tasks_are_incomparable"
  - "strict_rank_constructs_endpoints"
  - "injective_rank_intervals_disjoint"
  - "early_finish_does_not_suffice_at_lower_capacity"
  - "empty_replay_does_not_validate_source"
python_oracle: "code/python/src/wdp/genesis_bridges/schedule_topology.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_bridges_unit.py"
  integration: "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-57: Exact 5-Gate Guarded Schedule Topology, Validated One-Bit Retention Automaton, and Positive-Cost Commutation Limits

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-57` (`WDP-GUARDED-SCHEDULE-TOPOLOGY-AND-ONE-BIT-RETENTION`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 port of WitnessedDifference.GuardedScheduleTopology (29 theorems, zero sorry, zero Classical.choice): formalizes the exact 5-gate admission-and-view guard topology, the 2-state one-bit retention automaton across refinement and projection schedules, and exact positive-cost commutation boundaries relating to OWE-12.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`, `S5_additive_cost_target`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.GuardedScheduleTopology`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.GuardedScheduleTopology` (`lean4/WitnessedDifference/GuardedScheduleTopology.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_bridges/schedule_topology.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.GuardedScheduleTopology` (`29` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_bridges/schedule_topology.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.GuardedScheduleTopology`
- **Source File**: `lean4/WitnessedDifference/GuardedScheduleTopology.lean`
- **Verification Receipt**: `docs/wdp_guarded_schedule_topology_verification.json`

### 2.2 Primary Declarations & Theorems
- `prefixSafe_nil`
- `prefixSafe_start`
- `prefixSafe_finish`
- `replay_iff_prefixSafe`
- `replay_exists_iff_prefixSafe`
- `prefixSafe_of_total_starts_le`
- `startsFirst_perm`
- `all_refinements_safe_iff`
- `all_refinements_replay_iff`
- `block_capacity_iff`
- `earlyFinish_starts_positive`
- `earlyFinish_start`
- `earlyFinish_finish`
- `maximal_capacity_safe_iff`
- `maximal_capacity_replay_iff`
- `taggedStartsFirst_perm`
- `starts_of_start_filter`
- `finishes_of_start_filter`
- `tagged_all_refinements_replay_iff`
- `tagged_refinement_endpoint`
- `rank_increases_on_path`
- `strict_rank_excludes_cycle`
- `endpoint_constraints_exclude_cycle`
- `endpoint_inequality_on_path`
- `active_tasks_are_incomparable`
- `strict_rank_constructs_endpoints`
- `injective_rank_intervals_disjoint`
- `early_finish_does_not_suffice_at_lower_capacity`
- `empty_replay_does_not_validate_source`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.GuardedScheduleTopology` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_bridges/schedule_topology.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.GuardedScheduleTopology` for which the target invariant fails in `code/python/src/wdp/genesis_bridges/schedule_topology.py`, or by a receipt hash mismatch in `docs/wdp_guarded_schedule_topology_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_bridges_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_genesis_bridges_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `DER-33`, `DER-42`
- **Downstream Children**: `OWE-12`, `IMG-02`, `DER-72`
