---
id: "DER-72"
code: "WDP-BATCH-10-CANONICAL-TRANSPORT-SYNTHESIS"
title: "wdp_batch_10_canonical_transport_synthesis"
stage: "06_wdp"
status: "DERIVED"
uuid: "9aba9ff0-3fcc-54b7-82a1-d6d1470357a5"
parents:
  - "OWE-01"
  - "OWE-03"
  - "DER-50"
  - "DER-57"
children:
  - "DER-73"
ledger_rows:
  - "N27"
  - "N28"
  - "N29"
  - "OQ-08"
lean_module: "WitnessedDifference.WdpBatch10"
lean_theorems:
  - "mul_cross_swap"
  - "gratNormSq_mul"
  - "composite_dimension_multiplicativity_selects_d_eq_two"
  - "l1_imp_complex_field_selection_and_gaussian_standin"
  - "free_stake_carries_no_demand"
  - "supply_preserves_demands"
  - "unarySeparatedBool_false_of_no_insts"
  - "growth_generates_apart_of_no_insts"
  - "rung2a_stake_declared_label_and_growth_cases"
  - "first_demand_unique"
  - "successor_first_demand_not_inert"
  - "index_is_not_a_function_of_the_reached_regime"
  - "demand_can_cease"
  - "rung3_first_demand_index_uniqueness_and_countermodels"
  - "uniform_stake_transports_demand_pair"
  - "rung4_uniform_transport_and_nonuniform_escape"
  - "stepRung_eq_or_elems_succ"
  - "rung5_symmetry_step_law_and_both_ways_witness"
python_oracle: "code/python/src/wdp/chapters/ch22_synthesis_calculus.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-72: WDP Batch 10 Synthesis: Multi-Step Transport Composition and Quotient Coherence

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-72` (`WDP-BATCH-10-CANONICAL-TRANSPORT-SYNTHESIS`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 port of WitnessedDifference.WdpBatch10 (18 theorems, zero sorry, zero Classical.choice): extends WdpBatch9 with multi-step transport composition identities, guarded trace concatenation invariants, and quotient coherence lemmas.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`, `S5_additive_cost_target`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.WdpBatch10`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.WdpBatch10` (`lean4/WitnessedDifference/WdpBatch10.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.WdpBatch10` (`18` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch22_synthesis_calculus.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch10`
- **Source File**: `lean4/WitnessedDifference/WdpBatch10.lean`
- **Verification Receipt**: `docs/wdp_batch10_verification.json`

### 2.2 Primary Declarations & Theorems
- `mul_cross_swap`
- `gratNormSq_mul`
- `composite_dimension_multiplicativity_selects_d_eq_two`
- `l1_imp_complex_field_selection_and_gaussian_standin`
- `free_stake_carries_no_demand`
- `supply_preserves_demands`
- `unarySeparatedBool_false_of_no_insts`
- `growth_generates_apart_of_no_insts`
- `rung2a_stake_declared_label_and_growth_cases`
- `first_demand_unique`
- `successor_first_demand_not_inert`
- `index_is_not_a_function_of_the_reached_regime`
- `demand_can_cease`
- `rung3_first_demand_index_uniqueness_and_countermodels`
- `uniform_stake_transports_demand_pair`
- `rung4_uniform_transport_and_nonuniform_escape`
- `stepRung_eq_or_elems_succ`
- `rung5_symmetry_step_law_and_both_ways_witness`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.WdpBatch10` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.WdpBatch10` for which the target invariant fails in `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`, or by a receipt hash mismatch in `docs/wdp_batch10_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `DER-50`, `DER-57`
- **Downstream Children**: `DER-73`
