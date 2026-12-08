---
id: "DER-23"
code: "SLICE-IX-SUPPLIED-GENERATOR-TRACE-AND-RADIUS-PROFILE-COLLISION"
title: "slice_ix_supplied_generator_trace_and_radius_profile_collision"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "31fe2fe7-b255-5236-9ec0-1a3e2ebf6ee2"
parents:
  - "OWE-01"
  - "OWE-04"
  - "OWE-07"
  - "OWE-13"
  - "DER-06"
  - "DER-21"
  - "DER-26"
children: []
ledger_rows:
  - "N21"
  - "N22"
  - "N25"
lean_module: "ProfilePreorderAndGenerator"
lean_theorems:
  - "stepM_lower_bound_two_steps"
  - "min_witnessed_route_closes"
  - "bridge_facts_not_law"
  - "reflective_chain_growth"
  - "reflective_chain_is_initial_segment"
  - "reflective_chain_successor_relation"
  - "reflective_chain_irreflexive_facts"
  - "reflective_chain_tags"
  - "chain_tagged_iff"
  - "chain_hasIn_iff"
  - "chain_hasOut_iff"
  - "middle_profile"
  - "endpoint0_profile"
  - "endpointN_profile"
  - "depth1_obstructions_are_exactly_middle_pairs"
  - "generation_never_dries"
  - "automark_presence_vacuous"
  - "le_foldr_max"
  - "finite_marks_outrun"
  - "valued_marks_collapse_generation"
  - "middle_swap_not_relation_preserving"
  - "depth2_separates_near_ends_n4"
  - "depth2_obstruction_n5"
  - "filter_range_decide_eq"
  - "filter_range_succ_eq"
  - "filter_range_eq"
  - "ball_length"
  - "profileD_deep"
  - "depth_d_outrun"
  - "depth_d_obstruction"
  - "incoming_edges_interior"
  - "outgoing_edges_interior"
  - "profile2_interior"
  - "profileD_radius_one"
  - "radius_one_agrees_with_sealed_depth2"
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-23: Conditional Supplied-Rule Generator Growth, Lower Bound, and Radius-d Profile Collision (N21-N22)

- **Statement** (Classification: `DERIVED_CONDITIONALLY` on supplied `MItem`/`stepM`/`stepRefl` generator terms.) Under externally supplied transition rules `stepM` and `stepRefl`, any `stepM` trace reaching closure from `<[], []>` takes at least `2` steps (`stepM_lower_bound_two_steps`, attained by `min_witnessed_route_closes`), while `reflState n` grows linearly to `n + 1` vertices (`reflective_chain_growth`), exhibits deep-interior radius-`d` collisions for `1 + d <= i < j <= n - 1 - d` (`depth_d_obstruction`), and outruns any finite valued mark set (`finite_marks_outrun`, `depth_d_outrun`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host`, `M2_indexed_context_family`, `M3_step_history_dynamics`, `operational_witness_acquisition_invocation_terms`, and `multi_round_law_and_repair_persistence_terms` (`OWE-01`, `OWE-04`, `OWE-07`, `OWE-13`), extending `DER-06`, `DER-21`, and `DER-26`. Bounds: task = reach `MState` closure / separate all chain positions by radius-`d` local profiles; comparison class = finite `stepM` traces from `<[], []>` / fixed-radius `graphProfileD` or bounded valued marks; cost measure = transition count (`>= 2`) / local observation radius `d` (`2*d + 3 <= n`).

- **Discharges / Extends** Bounds fixed-radius profile visibility on growing reflective chains (`N21–N22`) and pairs with `DER-26`'s endogenous tag-count adaptive horizon while keeping endogenous rule acquisition (`OWE-07`) and non-supplied `PState` emergence (`OWE-13`) open.

- **Counterexamples / Excluded Scope** Fixed observation radius `d` collides on interior positions `d + 1 != d + 2` whenever `n >= 2*d + 3` (`depth2_obstruction_n5`, `depth_d_obstruction`), and any finite bound on distinct local marks is eventually exceeded (`finite_marks_outrun`). Supplied `stepM`/`stepRefl` do not constitute endogenous derivation of witnessing rules (`bridge_facts_not_law`).

- **Lean / Rust / Receipt Pointers** [ProfilePreorderAndGenerator Lean](../../../fm/lean/AnomalonCosmos/ProfilePreorderAndGenerator.lean) · [Lean receipt](evidence/lean_receipts/profile_preorder_and_generator_verification.json) · [Rust WDP module](../../../code/rust/wdp/genesis_and_sn.rs) · [Rust WDP tests](../../../code/rust/tests/port/wdp/modules.rs)

countermodel: On `reflState 5` at depth `d = 2`, interior vertices `2` and `3` share identical radius-2 local profiles (`depth2_obstruction_n5`), and `bridge_facts_not_law` shows static structural facts do not generate transition laws.

obstructs: Any fixed observation radius `d` and any finite valued-mark vocabulary cannot separate all vertices of `reflState n` once `n >= 2*d + 3`.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-23` (`SLICE-IX-SUPPLIED-GENERATOR-TRACE-AND-RADIUS-PROFILE-COLLISION`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
DERIVED_CONDITIONALLY: Under the externally supplied two-constructor item type MItem (tok vs. receipt in MState), supplied transition rules stepM and stepRefl on PState, and external Nat-indexed iteration reflState, shows in Lean: (1) a 2-step closure witness min_witnessed_route_closes paired with the lower-bound theorem stepM_lower_bound_two_steps over all stepM traces from empty state ⟨[], []⟩ measured by step count; and (2) linear growth of reflState n (n + 1 elements List.range (n + 1), n successor edges (k, k + 1), and n tags at round n in reflective_chain_growth, reflective_chain_is_initial_segment, reflective_chain_successor_relation), depth-1 and radius-d profile collisions for interior vertices when 1 + d <= i < j <= n - 1 - d (depth1_obstructions_are_exactly_middle_pairs, depth_d_obstruction, profileD_deep), and outrunning of any finite valued mark set (finite_marks_outrun, depth_d_outrun). Together with the exact radius-d separation threshold (n <= 2 * d + 2), endogenous tag-count adaptive horizon (adaptiveRadius), and 2^k binary memory capacity lower bound in DER-26, endogenous acquisition/invocation of the witnessing rule remains open in OWE-07 and endogenous non-supplied rule acquisition/repair without external PState structure remains open in OWE-13.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M2_indexed_context_family`, `M3_step_history_dynamics`, `operational_witness_acquisition_invocation_terms`, `multi_round_law_and_repair_persistence_terms`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `ProfilePreorderAndGenerator`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `ProfilePreorderAndGenerator` (`fm/lean/Studies/ProfilePreorderAndGenerator.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `ProfilePreorderAndGenerator` (`35` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProfilePreorderAndGenerator`
- **Source File**: `fm/lean/Studies/ProfilePreorderAndGenerator.lean`
- **Verification Receipt**: `dag/derivations/01_pregenesis/evidence/lean_receipts/profile_preorder_and_generator_verification.json`

### 2.2 Primary Declarations & Theorems
- `stepM_lower_bound_two_steps`
- `min_witnessed_route_closes`
- `bridge_facts_not_law`
- `reflective_chain_growth`
- `reflective_chain_is_initial_segment`
- `reflective_chain_successor_relation`
- `reflective_chain_irreflexive_facts`
- `reflective_chain_tags`
- `chain_tagged_iff`
- `chain_hasIn_iff`
- `chain_hasOut_iff`
- `middle_profile`
- `endpoint0_profile`
- `endpointN_profile`
- `depth1_obstructions_are_exactly_middle_pairs`
- `generation_never_dries`
- `automark_presence_vacuous`
- `le_foldr_max`
- `finite_marks_outrun`
- `valued_marks_collapse_generation`
- `middle_swap_not_relation_preserving`
- `depth2_separates_near_ends_n4`
- `depth2_obstruction_n5`
- `filter_range_decide_eq`
- `filter_range_succ_eq`
- `filter_range_eq`
- `ball_length`
- `profileD_deep`
- `depth_d_outrun`
- `depth_d_obstruction`
- `incoming_edges_interior`
- `outgoing_edges_interior`
- `profile2_interior`
- `profileD_radius_one`
- `radius_one_agrees_with_sealed_depth2`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `ProfilePreorderAndGenerator` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `ProfilePreorderAndGenerator` for which the target invariant fails in `code/python/src/wdp/genesis_and_sn.py`, or by a receipt hash mismatch in `dag/derivations/01_pregenesis/evidence/lean_receipts/profile_preorder_and_generator_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `OWE-07`, `OWE-13`, `DER-06`, `DER-21`, `DER-26`
- **Downstream Children**: Terminal / leaf verification node in stage.
