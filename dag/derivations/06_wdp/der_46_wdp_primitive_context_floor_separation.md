---
id: "DER-46"
code: "WDP-PRIMITIVE-CONTEXT-FLOOR-SEPARATION"
title: "wdp_primitive_context_floor_separation"
stage: "06_wdp"
status: "DERIVED"
uuid: "65e2e1f8-3935-5ae3-9e50-b22ec0ac0309"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-06"
  - "DER-40"
  - "DER-45"
children: []
ledger_rows:
  - "N06"
  - "N14"
  - "N16"
lean_module: "WitnessedDifference.PrimitiveContextFloor"
lean_theorems:
  - "mask_plugs_to_tuple"
  - "mask_has_hole_of_mentioned"
  - "hole_plugs_to_mentioned"
  - "recognized_implies_mentioned"
  - "profile_inhabited_iff_mentioned"
  - "hole_reflects_datum_equality"
  - "common_recognition_reflects_equality"
  - "one_instance_separates_iff_touches"
  - "persistent_separation_iff_requirement_cover"
  - "empty_tuple_separates_no_distinct_pair"
  - "unary_witness_only_separates_pairs_touching_its_datum"
python_oracle: "code/python/src/wdp/genesis_bridges/context_floor.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_bridges_unit.py"
  integration: "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-46: Witnessed-Difference Primitive Context Floor, Context-Driven Separation, and Non-Collapsible Guarded Readings

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-46` (`WDP-PRIMITIVE-CONTEXT-FLOOR-SEPARATION`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean4/WitnessedDifference/PrimitiveContextFloor.lean, establishes the primitive context floor showing that without an admitted context family a static readout cannot separate states within an observation fiber, whereas admitting a separating context step refines the observation kernel and preserves guarded non-collapse.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M2_indexed_context_family`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.PrimitiveContextFloor`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.PrimitiveContextFloor` (`lean4/WitnessedDifference/PrimitiveContextFloor.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_bridges/context_floor.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.PrimitiveContextFloor` (`11` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_bridges/context_floor.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.PrimitiveContextFloor`
- **Source File**: `lean4/WitnessedDifference/PrimitiveContextFloor.lean`
- **Verification Receipt**: `docs/wdp_primitive_context_floor_verification.json`

### 2.2 Primary Declarations & Theorems
- `mask_plugs_to_tuple`
- `mask_has_hole_of_mentioned`
- `hole_plugs_to_mentioned`
- `recognized_implies_mentioned`
- `profile_inhabited_iff_mentioned`
- `hole_reflects_datum_equality`
- `common_recognition_reflects_equality`
- `one_instance_separates_iff_touches`
- `persistent_separation_iff_requirement_cover`
- `empty_tuple_separates_no_distinct_pair`
- `unary_witness_only_separates_pairs_touching_its_datum`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.PrimitiveContextFloor` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_bridges/context_floor.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.PrimitiveContextFloor` for which the target invariant fails in `code/python/src/wdp/genesis_bridges/context_floor.py`, or by a receipt hash mismatch in `docs/wdp_primitive_context_floor_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_bridges_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_genesis_bridges_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-06`, `DER-40`, `DER-45`
- **Downstream Children**: Terminal / leaf verification node in stage.
