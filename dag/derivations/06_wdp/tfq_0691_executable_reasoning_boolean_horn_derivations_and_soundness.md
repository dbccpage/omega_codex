---
id: "TFQ-0691"
code: "WDP-STANDALONE-EXECUTABLE-REASONING"
title: "executable-reasoning-boolean-horn-derivations-and-soundness"
stage: "06_wdp"
status: "DERIVED"
uuid: "b7fd0b78-549e-55d2-b23a-a67f9638a81b"
parents:
  - "TFQ-0690"
children:
  - "TFQ-0692"
ledger_rows:
  - "WDP-EXT-06"
lean_module: "WitnessedDifference.ExecutableReasoning"
lean_theorems:
  - "references_sound"
  - "checkStep_sound"
  - "replay_sound"
  - "checkStep_justified"
  - "replay_refines_trace"
  - "checkProof_binding"
  - "checkProof_sound"
  - "checkCountermodel_binding"
  - "checkCountermodel_models"
  - "checkCountermodel_sound"
  - "checked_verdicts_exclusive"
  - "checked_interpretation"
  - "graph_derivable_reachable"
  - "graph_reachable_derivable"
  - "graph_derivable_iff_reachable"
  - "checked_graph_proof"
  - "checked_graph_countermodel"
rust_oracle: "code/rust/src/wdp_standalone_calculi/witnessed_reasoning.rs"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0691: Executable Reasoning Boolean Horn Derivations And Soundness

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0691` (`WDP-STANDALONE-EXECUTABLE-REASONING`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Decidable step checker and replay soundness for finite Horn-clause derivations with explicit premise references. Constructively formalized in Lean 4.33.0 module WitnessedDifference.ExecutableReasoning across 17 checked declaration(s): references_sound, checkStep_sound, replay_sound, checkStep_justified, replay_refines_trace, checkProof_binding....

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.ExecutableReasoning`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.ExecutableReasoning` (`fm/lean/Math/WitnessedDifference/ExecutableReasoning.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.ExecutableReasoning` (`17` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_tier5_adversarial_genesis_calculi_po.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.ExecutableReasoning`
- **Source File**: `fm/lean/Math/WitnessedDifference/ExecutableReasoning.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_executable_reasoning_verification.json`

### 2.2 Primary Declarations & Theorems
- `references_sound`
- `checkStep_sound`
- `replay_sound`
- `checkStep_justified`
- `replay_refines_trace`
- `checkProof_binding`
- `checkProof_sound`
- `checkCountermodel_binding`
- `checkCountermodel_models`
- `checkCountermodel_sound`
- `checked_verdicts_exclusive`
- `checked_interpretation`
- `graph_derivable_reachable`
- `graph_reachable_derivable`
- `graph_derivable_iff_reachable`
- `checked_graph_proof`
- `checked_graph_countermodel`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.ExecutableReasoning` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.ExecutableReasoning` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_executable_reasoning_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_tier5_adversarial_genesis_calculi_po.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `TFQ-0690`
- **Downstream Children**: `TFQ-0692`
