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
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-26: Exact Radius-d Separation Threshold, Endogenous Tag-Count Adaptive Horizon, and 2^k Memory Capacity Scaling (N22)

- **Statement** Along `reflState n` (`{0, ..., n}`), the bidirectional radius-`d` profile `graphProfileD n i d` is injective on `{0, ..., n}` iff `n <= 2 * d + 2` (`graphProfileD_separates_all_iff`), colliding at `d + 1 != d + 2` for `n >= 2 * d + 3` (`graphProfileD_obstruction_of_ge`). Using endogenous tag length `adaptiveRadius s = s.tags.length / 2` preserves `n <= 2 * adaptiveRadius (reflState n) + 2` at every round (`adaptive_radius_retains_full_separation_all_rounds`). By constructive pigeonhole (`pigeonhole_inj_le`), any encoder separating all `2^k` length-`k` binary histories into a memory carrier of cardinality `mCard` requires `2^k <= mCard` (`multi_round_memory_capacity_lower_bound`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host`, `M2_indexed_context_family`, and `M3_step_history_dynamics` (`OWE-01`, `OWE-04`), extending `DER-03`, `DER-06`, and `DER-21`. Capacity bound: task = injectively separate all `2^k` binary histories of length `k`; comparison class = total deterministic finite encoders into a carrier of size `mCard`; cost measure = carrier state count `mCard >= 2^k` (or local horizon `d` satisfying `2*d + 2 >= n`).

- **Discharges / Extends** Establishes the sharp `2*d + 2` separation threshold, constructs endogenous `adaptiveRadius` scaling along `reflState`, and shows the constructive `2^k` memory lower bound (`multi_round_memory_capacity_lower_bound`). Feeds `DER-23` and `OWE-13`.

- **Counterexamples / Excluded Scope** Any carrier with `mCard < 2^k` suffers a mandatory history collision (`multi_round_memory_collision_of_lt_pow2`), and any fixed `d` fails separation once `n >= 2*d + 3`. Endogenous rule acquisition for growing `adaptiveRadius` without external `reflState` remains open (`OWE-13`).

- **Lean / Rust / Receipt Pointers** [ProfilePreorderAndGenerator Lean](../../../fm/lean/AnomalonCosmos/ProfilePreorderAndGenerator.lean) · [Lean receipt](evidence/lean_receipts/profile_preorder_and_generator_verification.json) · [Rust WDP module](../../../code/rust/wdp/genesis_and_sn.rs) · [Rust WDP tests](../../../code/rust/tests/port/wdp/modules.rs)

countermodel: Any fixed radius `d` collapses interior vertices `d + 1` and `d + 2` when `n >= 2 * d + 3` (`graphProfileD_obstruction_of_ge`), and any memory carrier with `mCard < 2^k` merges two distinct length-`k` binary histories (`multi_round_memory_collision_of_lt_pow2`).

obstructs: Bounded-radius inspection and sub-exponential state spaces (`mCard < 2^k`) cannot injectively distinguish arbitrarily long or `2^k`-branching multi-round histories.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-26` (`SLICE-XI-MULTI-ROUND-CAPACITY-SCALING-AND-ADAPTIVE-HORIZON`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Along the reflective chain reflState n on {0, ..., n}, the bidirectional radius-d endpoint-distance profile graphProfileD n i d = (backwardHit i d, forwardHit n i d) exhibits deep-interior collision at d + 1 != d + 2 whenever n >= 2 * d + 3 (graphProfileD_obstruction_of_ge) and is injective on {0, ..., n} whenever n <= 2 * d + 2 (graphProfileD_inj_of_le), yielding the exact iff threshold graphProfileD_separates_all_iff (separation of all pairs i, j <= n holds iff n <= 2 * d + 2). Reading the internal tag store length directly via adaptiveRadius s = s.tags.length / 2 without external round parameters satisfies n <= 2 * adaptiveRadius (reflState n) + 2 (adaptiveRadius_reflState_bound) and retains full pairwise separation at every round n (adaptive_radius_retains_full_separation_all_rounds). For general multi-round binary history retention, the constructive finite pigeonhole theorem (compressBelow, pigeonhole_inj_le) establishes that any encoder separating all 2^k histories of length k within a memory carrier of size mCard requires 2^k <= mCard (multi_round_memory_capacity_lower_bound), with mandatory collision whenever mCard < 2^k (multi_round_memory_collision_of_lt_pow2).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M2_indexed_context_family`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `ProfilePreorderAndGenerator`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `ProfilePreorderAndGenerator` (`fm/lean/Studies/ProfilePreorderAndGenerator.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `ProfilePreorderAndGenerator` (`8` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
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
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-03`, `DER-06`, `DER-21`
- **Downstream Children**: `DER-23`, `OWE-13`, `DER-34`, `DER-56`
