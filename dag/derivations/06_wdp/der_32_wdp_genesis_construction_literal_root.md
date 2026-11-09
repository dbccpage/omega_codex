---
id: "DER-32"
code: "WDP-GENESIS-CONSTRUCTION-LITERAL-ROOT"
title: "wdp_genesis_construction_literal_root"
stage: "06_wdp"
status: "DERIVED"
uuid: "2920c117-a4d2-5c3f-b972-04b80e8eb5da"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-31"
children:
  - "DER-33"
  - "DER-44"
  - "DER-45"
ledger_rows:
  - "N00"
  - "N12"
  - "N16"
lean_module: "WitnessedDifference.GenesisConstruction"
lean_theorems:
  - "accepted_replay_has_typed_history"
  - "replay_commutes"
  - "replay_refusal_iff"
  - "replay_exact_result_iff"
  - "rootedHistory_events"
  - "literal_supply_replay"
  - "literal_root_construction"
python_oracle: "code/python/src/wdp/genesis_bridges/genesis_construction.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_bridges_unit.py"
  integration: "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-32: Witnessed-Difference Genesis Replay, Typed History Extraction, and Literal Supply Root Construction

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-32` (`WDP-GENESIS-CONSTRUCTION-LITERAL-ROOT`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean4/WitnessedDifference/GenesisConstruction.lean, establishes that every accepted multi-event replay trace yields a typed transition history Path (accepted_replay_has_typed_history), replay commutes across appended event lists and characterizes step refusal vs. exact terminal state (replay_commutes, replay_refusal_iff, replay_exact_result_iff), and the literal root construction over LiteralGenesis replays supplyEvents to rootState with exact event preservation of the initial mark '<>' (rootedHistory_events, literal_supply_replay, literal_root_construction).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.GenesisConstruction`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.GenesisConstruction` (`lean4/WitnessedDifference/GenesisConstruction.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_bridges/genesis_construction.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.GenesisConstruction` (`7` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_bridges/genesis_construction.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.GenesisConstruction`
- **Source File**: `lean4/WitnessedDifference/GenesisConstruction.lean`
- **Verification Receipt**: `docs/wdp_genesis_construction_verification.json`

### 2.2 Primary Declarations & Theorems
- `accepted_replay_has_typed_history`
- `replay_commutes`
- `replay_refusal_iff`
- `replay_exact_result_iff`
- `rootedHistory_events`
- `literal_supply_replay`
- `literal_root_construction`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.GenesisConstruction` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_bridges/genesis_construction.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.GenesisConstruction` for which the target invariant fails in `code/python/src/wdp/genesis_bridges/genesis_construction.py`, or by a receipt hash mismatch in `docs/wdp_genesis_construction_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_bridges_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_genesis_bridges_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-31`
- **Downstream Children**: `DER-33`, `DER-44`, `DER-45`
