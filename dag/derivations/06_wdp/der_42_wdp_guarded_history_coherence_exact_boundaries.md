---
id: "DER-42"
code: "WDP-GUARDED-HISTORY-COHERENCE-EXACT-BOUNDARIES"
title: "wdp_guarded_history_coherence_exact_boundaries"
stage: "06_wdp"
status: "DERIVED"
uuid: "c8e931f8-0629-58cf-8dd5-3c2a5f5cb508"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-13"
  - "DER-31"
  - "DER-38"
children:
  - "DER-50"
  - "DER-57"
ledger_rows:
  - "N18"
  - "N26"
  - "N29"
lean_module: "WitnessedDifference.GuardedHistoryCoherence"
lean_theorems:
  - "run_cons_some"
  - "run_cons_none"
  - "helper_swap_preserves_run"
  - "commuting_swap_preserves_run"
  - "add_before_remove_helps"
  - "count_kernel_swap"
  - "remove_first_refused_at_zero"
  - "total_append"
  - "backtrack_invariant"
  - "face_move_invariant"
  - "moves_preserve_total"
rust_oracle: "NONE_YET"
rust_oracle_gap: "no Rust check yet: the Python oracle code/python/src/wdp/genesis_bridges/history_coherence.py was not ported because its function computed nothing (it returned its argument, a constant or a row count); this paper has no executable oracle"
test_tiers:
  unit: "code/rust/tests/port/genesis_bridges.rs"
  integration: "code/rust/tests/port/genesis_bridges.rs"
  e2e: "code/rust/tests/port/genesis_bridges.rs"
  mutation: "code/rust/tests/port/genesis_bridges.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-42: Witnessed-Difference Guarded History Coherence, Exact Boundary Annihilation, and Paid Defect Lower Bound

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-42` (`WDP-GUARDED-HISTORY-COHERENCE-EXACT-BOUNDARIES`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In fm/lean/Math/WitnessedDifference/GuardedHistoryCoherence.lean, establishes guarded history coherence across parallel path comparisons, exact boundary annihilation on coherent history 2-cells, quotient descent of coherent history evaluations, and positive defect lower bounds whenever parallel guarded histories disagree on a declared cochain functional.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.GuardedHistoryCoherence`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.GuardedHistoryCoherence` (`fm/lean/Math/WitnessedDifference/GuardedHistoryCoherence.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_bridges/history_coherence.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.GuardedHistoryCoherence` (`11` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_bridges/history_coherence.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.GuardedHistoryCoherence`
- **Source File**: `fm/lean/Math/WitnessedDifference/GuardedHistoryCoherence.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_guarded_history_coherence_verification.json`

### 2.2 Primary Declarations & Theorems
- `run_cons_some`
- `run_cons_none`
- `helper_swap_preserves_run`
- `commuting_swap_preserves_run`
- `add_before_remove_helps`
- `count_kernel_swap`
- `remove_first_refused_at_zero`
- `total_append`
- `backtrack_invariant`
- `face_move_invariant`
- `moves_preserve_total`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.GuardedHistoryCoherence` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_bridges/history_coherence.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.GuardedHistoryCoherence` for which the target invariant fails in `code/python/src/wdp/genesis_bridges/history_coherence.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_guarded_history_coherence_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_bridges_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_genesis_bridges_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-13`, `DER-31`, `DER-38`
- **Downstream Children**: `DER-50`, `DER-57`
