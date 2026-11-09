---
id: "DER-27"
code: "SLICE-XII-ORBIT-DECOMPOSED-COCHAIN-WEIGHTS-GENERAL"
title: "slice_xii_orbit_decomposed_cochain_weights_general"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "c5c582af-3aae-5eac-8f87-8628f80058e7"
parents:
  - "OWE-01"
  - "OWE-03"
  - "DER-13"
  - "DER-14"
children:
  - "OWE-09"
  - "DER-48"
  - "DER-56"
  - "DER-58"
  - "DER-83"
  - "DER-76"
ledger_rows:
  - "N29"
  - "N30"
  - "OQ-07"
  - "RT-11"
lean_module: "LocalGlobalObstruction"
lean_theorems:
  - "swap23_invariant_iff_orbit_constant"
  - "swap23_invariant_cost_decomposition"
  - "swap12_invariant_iff_orbit_constant"
  - "three_edge_symmetry_weight_hierarchy"
  - "weightedL1Gen_unitCochain_Zero_of_ge"
  - "weightedL1Gen_unitCochain"
  - "symmetry_forces_step_equal_weights_general"
  - "symmetry_forces_orbit_equal_weights_general"
  - "uniform_weights_factor_l1_general"
  - "transitive_action_forces_uniform_weights_general"
python_oracle: "audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-27: Orbit-Decomposed Automorphism-Invariant L1 Cochain Weights on 3-Edge and General n-Edge Cochains (OQ-07 / RT-11)

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-27` (`SLICE-XII-ORBIT-DECOMPOSED-COCHAIN-WEIGHTS-GENERAL`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
On 3-edge cochains with validRepair (v1 + v2 + v3 = 1), invariance of weightedL1 w under swapEdge23 holds iff w.2.1 = w.2.2 (swap23_invariant_iff_orbit_constant), decomposing the L1 cost into two independent orbit weights w.1 * |v1| + w.2.1 * (|v2| + |v3|) (swap23_invariant_cost_decomposition); invariance under swapEdge12 holds iff w.1 = w.2.1 (swap12_invariant_iff_orbit_constant); and the three-regime symmetry hierarchy (three_edge_symmetry_weight_hierarchy) shows that 1-generator involutions leave a 2-parameter orbit family while joint swapEdge12 and swapEdge23 invariance (generating S3) forces w.1 = w.2.1 = w.2.2. On general n-edge cochains, evaluating weightedL1Gen w on the Kronecker delta unitCochain e extracts w e for e < n (weightedL1Gen_unitCochain_Zero_of_ge, weightedL1Gen_unitCochain), so unit-cochain invariance under any edge map sigma : Nat -> Nat preserving {0, ..., n - 1} forces step constancy w (sigma e) = w e (symmetry_forces_step_equal_weights_general) and constancy across every sigma-orbit w (iterEdge sigma k e) = w e (symmetry_forces_orbit_equal_weights_general). Whenever w is uniform (w e = w0 for e < n), weightedL1Gen w v n factors as w0 * unweightedL1Gen v n (uniform_weights_factor_l1_general), and any action transitive from 0 forces w e = w 0 for all e < n together with global L1 factoring (transitive_action_forces_uniform_weights_general).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `LocalGlobalObstruction`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `LocalGlobalObstruction` (`lean4/LocalGlobalObstruction.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `LocalGlobalObstruction` (`10` checked declaration(s)) and the executable checks in `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `LocalGlobalObstruction`
- **Source File**: `lean4/LocalGlobalObstruction.lean`
- **Verification Receipt**: `docs/local_global_obstruction_verification.json`

### 2.2 Primary Declarations & Theorems
- `swap23_invariant_iff_orbit_constant`
- `swap23_invariant_cost_decomposition`
- `swap12_invariant_iff_orbit_constant`
- `three_edge_symmetry_weight_hierarchy`
- `weightedL1Gen_unitCochain_Zero_of_ge`
- `weightedL1Gen_unitCochain`
- `symmetry_forces_step_equal_weights_general`
- `symmetry_forces_orbit_equal_weights_general`
- `uniform_weights_factor_l1_general`
- `transitive_action_forces_uniform_weights_general`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `LocalGlobalObstruction` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `LocalGlobalObstruction` for which the target invariant fails in `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py`, or by a receipt hash mismatch in `docs/local_global_obstruction_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `DER-13`, `DER-14`
- **Downstream Children**: `OWE-09`, `DER-48`, `DER-56`, `DER-58`, `DER-83`, `DER-76`
