---
id: "TFQ-0697"
code: "WDP-STANDALONE-RELATION-LAWS"
title: "relation-laws-coordinate-retention-and-destructive-overwrite"
stage: "06_wdp"
status: "DERIVED"
uuid: "e0769b61-fd1d-5f32-96fd-f1b3643663f8"
parents:
  - "TFQ-0696"
children:
  - "TFQ-0698"
ledger_rows:
  - "WDP-EXT-12"
lean_module: "WitnessedDifference.RelationLaws"
lean_theorems:
  - "original_coordinate_retained"
  - "update_twice"
  - "decoded_original_and_current"
  - "decoder_unique_on_nonempty_relation"
  - "same_current_set_need_not_decode_original"
rust_oracle: "code/rust/src/wdp_standalone_calculi/witnessed_reasoning.rs"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0697: Relation Laws Coordinate Retention And Destructive Overwrite

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0697` (`WDP-STANDALONE-RELATION-LAWS`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Retention of initial coordinates under product state extensions versus information loss under destructive state overwrite. Constructively formalized in Lean 4.33.0 module WitnessedDifference.RelationLaws across 5 checked declaration(s): original_coordinate_retained, update_twice, decoded_original_and_current, decoder_unique_on_nonempty_relation, same_current_set_need_not_decode_original.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.RelationLaws`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.RelationLaws` (`fm/lean/Math/WitnessedDifference/RelationLaws.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.RelationLaws` (`5` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_tier5_adversarial_genesis_calculi_po.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.RelationLaws`
- **Source File**: `fm/lean/Math/WitnessedDifference/RelationLaws.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_relation_laws_verification.json`

### 2.2 Primary Declarations & Theorems
- `original_coordinate_retained`
- `update_twice`
- `decoded_original_and_current`
- `decoder_unique_on_nonempty_relation`
- `same_current_set_need_not_decode_original`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.RelationLaws` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.RelationLaws` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_relation_laws_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_tier5_adversarial_genesis_calculi_po.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `TFQ-0696`
- **Downstream Children**: `TFQ-0698`
