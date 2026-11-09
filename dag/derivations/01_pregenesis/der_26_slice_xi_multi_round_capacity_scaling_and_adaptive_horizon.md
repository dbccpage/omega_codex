---
id: "DER-26"
code: "SLICE-XI-MULTI-ROUND-CAPACITY-SCALING-AND-ADAPTIVE-HORIZON"
title: "slice_xi_multi_round_capacity_scaling_and_adaptive_horizon"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "f355f2c8-1516-50aa-9bbf-cf9a58cd1067"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-03"
  - "DER-06"
  - "DER-21"
children:
  - "DER-23"
  - "OWE-13"
  - "DER-34"
  - "DER-56"
ledger_rows:
  - "N22"
lean_module: "ProfilePreorderAndGenerator"
lean_theorems:
  - "graphProfileD_obstruction_of_ge"
  - "graphProfileD_inj_of_le"
  - "graphProfileD_separates_all_iff"
  - "adaptiveRadius_reflState_bound"
  - "adaptive_radius_retains_full_separation_all_rounds"
  - "pigeonhole_inj_le"
  - "multi_round_memory_capacity_lower_bound"
  - "multi_round_memory_collision_of_lt_pow2"
python_oracle: "scripts/profile_preorder_and_generator_models.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-26: Exact Radius-d Separation Threshold, Endogenous Tag-Count Adaptive Horizon, and 2^k Memory Capacity Scaling (N22)

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-26` (`SLICE-XI-MULTI-ROUND-CAPACITY-SCALING-AND-ADAPTIVE-HORIZON`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Along the reflective chain reflState n on {0, ..., n}, the bidirectional radius-d endpoint-distance profile graphProfileD n i d = (backwardHit i d, forwardHit n i d) exhibits deep-interior collision at d + 1 != d + 2 whenever n >= 2 * d + 3 (graphProfileD_obstruction_of_ge) and is injective on {0, ..., n} whenever n <= 2 * d + 2 (graphProfileD_inj_of_le), yielding the exact iff threshold graphProfileD_separates_all_iff (separation of all pairs i, j <= n holds iff n <= 2 * d + 2). Reading the internal tag store length directly via adaptiveRadius s = s.tags.length / 2 without external round parameters satisfies n <= 2 * adaptiveRadius (reflState n) + 2 (adaptiveRadius_reflState_bound) and retains full pairwise separation at every round n (adaptive_radius_retains_full_separation_all_rounds). For general multi-round binary history retention, the constructive finite pigeonhole theorem (compressBelow, pigeonhole_inj_le) establishes that any encoder separating all 2^k histories of length k within a memory carrier of size mCard requires 2^k <= mCard (multi_round_memory_capacity_lower_bound), with mandatory collision whenever mCard < 2^k (multi_round_memory_collision_of_lt_pow2).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M2_indexed_context_family`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `ProfilePreorderAndGenerator`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `ProfilePreorderAndGenerator` (`lean4/ProfilePreorderAndGenerator.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `scripts/profile_preorder_and_generator_models.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `ProfilePreorderAndGenerator` (`8` checked declaration(s)) and the executable checks in `scripts/profile_preorder_and_generator_models.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProfilePreorderAndGenerator`
- **Source File**: `lean4/ProfilePreorderAndGenerator.lean`
- **Verification Receipt**: `docs/profile_preorder_and_generator_verification.json`

### 2.2 Primary Declarations & Theorems
- `graphProfileD_obstruction_of_ge`
- `graphProfileD_inj_of_le`
- `graphProfileD_separates_all_iff`
- `adaptiveRadius_reflState_bound`
- `adaptive_radius_retains_full_separation_all_rounds`
- `pigeonhole_inj_le`
- `multi_round_memory_capacity_lower_bound`
- `multi_round_memory_collision_of_lt_pow2`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `ProfilePreorderAndGenerator` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `scripts/profile_preorder_and_generator_models.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i64`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `ProfilePreorderAndGenerator` for which the target invariant fails in `scripts/profile_preorder_and_generator_models.py`, or by a receipt hash mismatch in `docs/profile_preorder_and_generator_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-03`, `DER-06`, `DER-21`
- **Downstream Children**: `DER-23`, `OWE-13`, `DER-34`, `DER-56`
