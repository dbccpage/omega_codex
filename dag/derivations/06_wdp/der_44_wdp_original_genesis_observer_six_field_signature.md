---
id: "DER-44"
code: "WDP-ORIGINAL-GENESIS-OBSERVER-SIX-FIELD-SIGNATURE"
title: "wdp_original_genesis_observer_six_field_signature"
stage: "06_wdp"
status: "DERIVED"
uuid: "b7aec494-49db-52aa-9ffb-4120ad7e95a3"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-09"
  - "DER-32"
  - "DER-43"
children: []
ledger_rows:
  - "N00"
  - "N15"
  - "N16"
  - "N21"
lean_module: "WitnessedDifference.OriginalGenesisObserver"
lean_theorems:
  - "history_update_empty"
  - "history_update_append"
  - "history_update_snoc"
  - "history_extension_unique"
  - "original_adapter_recovers_exact_source_fields"
  - "original_adapter_preserves_all_histories"
  - "original_adapter_does_not_invent_missing_layers"
  - "reach_presentation_onto"
  - "unique_reachable_context_adapter_iff"
  - "grammar_terminal_replacement_preserves_O1_O2"
  - "full_six_classification_independence_fails"
  - "parity_observer_satisfies_O1"
  - "identity_context_parity_observer_not_O2"
  - "total_context_need_not_descend_to_reachable_memory"
  - "forgotten_history_context_satisfies_O2"
  - "constant_profile_refutes_O1"
  - "identity_updates_refute_O1"
  - "input_independent_updates_can_satisfy_O1"
python_oracle: "code/python/src/wdp/genesis_bridges/original_observer.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_bridges_unit.py"
  integration: "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44: Witnessed-Difference Six-Field Original Genesis Observer, Reachable-Memory Quotient Descent, and O1/O2 Grammar-Replacement Invariance

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-44` (`WDP-ORIGINAL-GENESIS-OBSERVER-SIX-FIELD-SIGNATURE`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean4/WitnessedDifference/OriginalGenesisObserver.lean, formalizes the six-field observer signature (initial, update, profile, context, Grammar, terminal) over unbounded finite-word histories (history_update_empty, history_update_append, history_update_snoc, history_extension_unique), shows that the typed-layer adapter recovers exact source fields without inventing missing evaluator or policy layers (original_adapter_recovers_exact_source_fields, original_adapter_preserves_all_histories, original_adapter_does_not_invent_missing_layers), establishes the exact StateContextCompatible iff characterization for context descent to the constructive reachable-memory quotient Reachable (reach_presentation_onto, unique_reachable_context_adapter_iff), and shows that O1Criterion and O2Criterion depend only on (initial, update, profile, context) and are invariant under grammar/terminal replacement together with parity-observer O1/O2 witnesses and countermodels.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`, `M2_indexed_context_family`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.OriginalGenesisObserver`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.OriginalGenesisObserver` (`lean4/WitnessedDifference/OriginalGenesisObserver.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_bridges/original_observer.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.OriginalGenesisObserver` (`18` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_bridges/original_observer.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.OriginalGenesisObserver`
- **Source File**: `lean4/WitnessedDifference/OriginalGenesisObserver.lean`
- **Verification Receipt**: `docs/wdp_original_genesis_observer_verification.json`

### 2.2 Primary Declarations & Theorems
- `history_update_empty`
- `history_update_append`
- `history_update_snoc`
- `history_extension_unique`
- `original_adapter_recovers_exact_source_fields`
- `original_adapter_preserves_all_histories`
- `original_adapter_does_not_invent_missing_layers`
- `reach_presentation_onto`
- `unique_reachable_context_adapter_iff`
- `grammar_terminal_replacement_preserves_O1_O2`
- `full_six_classification_independence_fails`
- `parity_observer_satisfies_O1`
- `identity_context_parity_observer_not_O2`
- `total_context_need_not_descend_to_reachable_memory`
- `forgotten_history_context_satisfies_O2`
- `constant_profile_refutes_O1`
- `identity_updates_refute_O1`
- `input_independent_updates_can_satisfy_O1`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.OriginalGenesisObserver` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_bridges/original_observer.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.OriginalGenesisObserver` for which the target invariant fails in `code/python/src/wdp/genesis_bridges/original_observer.py`, or by a receipt hash mismatch in `docs/wdp_original_genesis_observer_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_bridges_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_genesis_bridges_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-09`, `DER-32`, `DER-43`
- **Downstream Children**: Terminal / leaf verification node in stage.
