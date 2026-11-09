---
id: "DER-14"
code: "OQ-07-RT-11-L1-WEIGHT-SYMMETRY"
title: "oq_07_rt_11_l1_weight_symmetry"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "725ad45a-a875-5ff3-9083-a5481a39b4e2"
parents:
  - "OWE-01"
  - "OWE-03"
  - "DER-13"
children:
  - "OWE-09"
  - "DER-27"
  - "DER-49"
  - "DER-83"
  - "DER-76"
ledger_rows:
  - "N29"
  - "N30"
  - "OQ-07"
  - "RT-11"
lean_module: "LocalGlobalObstruction"
lean_theorems:
  - "rotEdge_preserves_validRepair"
  - "oq07_weights_not_forced_without_symmetry"
  - "oq07_transitive_symmetry_forces_equal_weights"
  - "rt11_non_transitive_swap23_allows_unequal_weights"
python_oracle: "audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-14: Edge-Transitive vs Non-Transitive Positive L1 Weight Forcing (OQ-07 / RT-11)

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-14` (`OQ-07-RT-11-L1-WEIGHT-SYMMETRY`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Positive edge weights w_i > 0 on the 3-cycle are forced equal (w1 = w2 = w3) under cyclic edge-transitive symmetry, whereas without symmetry or under a non-transitive involution swapping only edges 2 and 3, unequal positive weights (w1 = 1, w2 = w3 = 2) remain invariant and tilt minimum-cost repair toward edge 1.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `LocalGlobalObstruction`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `LocalGlobalObstruction` (`lean4/LocalGlobalObstruction.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `LocalGlobalObstruction` (`4` checked declaration(s)) and the executable checks in `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py` within the declared finite discrete model.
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
- `rotEdge_preserves_validRepair`
- `oq07_weights_not_forced_without_symmetry`
- `oq07_transitive_symmetry_forces_equal_weights`
- `rt11_non_transitive_swap23_allows_unequal_weights`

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
- **Upstream Parents**: `OWE-01`, `OWE-03`, `DER-13`
- **Downstream Children**: `OWE-09`, `DER-27`, `DER-49`, `DER-83`, `DER-76`
