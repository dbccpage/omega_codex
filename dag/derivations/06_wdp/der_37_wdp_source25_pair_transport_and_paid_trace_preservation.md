---
id: "DER-37"
code: "WDP-SOURCE25-PAIR-TRANSPORT-AND-PAID-TRACE-PRESERVATION"
title: "wdp_source25_pair_transport_and_paid_trace_preservation"
stage: "06_wdp"
status: "DERIVED"
uuid: "b5459053-7123-5920-a599-4b68bad00927"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-06"
  - "DER-13"
  - "DER-31"
  - "DER-33"
children:
  - "DER-38"
  - "DER-64"
ledger_rows:
  - "N16"
  - "N26"
  - "N27"
  - "N29"
lean_module: "WitnessedDifference.Source25PairTransport"
lean_theorems:
  - "sum_congr"
  - "sum_zero"
  - "sum_add"
  - "sum_mul_right"
  - "sum_swap"
  - "incidence_entry"
  - "matrix_push_is_source_fiber_sum"
  - "matrix_operator_equals_fiber_operator"
  - "all_declared_steps_preserved_and_reflected"
  - "every_partial_run_and_paid_trace_preserved"
python_oracle: "code/python/src/wdp/genesis_bridges/source25_transport.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_bridges_unit.py"
  integration: "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-37: Witnessed-Difference Seed-25 Pair Transport across Identification/Projection and Paid Partial-Run Trace Equivalence

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-37` (`WDP-SOURCE25-PAIR-TRANSPORT-AND-PAID-TRACE-PRESERVATION`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean4/WitnessedDifference/Source25PairTransport.lean, establishes finite-list summation laws (sum_congr, sum_zero, sum_add, sum_mul_right, sum_swap), pointwise and operator identity between matrix incidence pushforward P M P^T and endpoint fiber summation across arbitrary vertex maps q including non-injective identifications and empty fibers (incidence_entry, matrix_push_is_source_fiber_sum, matrix_operator_equals_fiber_operator), and exact preservation and reflection of all five declared edit steps (identify, remove, fill, addTerm, addAssertion), partial-run refusals, intermediate state sequences, and separate term/assertion addition prices (all_declared_steps_preserved_and_reflected, every_partial_run_and_paid_trace_preserved).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.Source25PairTransport`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.Source25PairTransport` (`lean4/WitnessedDifference/Source25PairTransport.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_bridges/source25_transport.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.Source25PairTransport` (`10` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_bridges/source25_transport.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.Source25PairTransport`
- **Source File**: `lean4/WitnessedDifference/Source25PairTransport.lean`
- **Verification Receipt**: `docs/wdp_source25_pair_transport_verification.json`

### 2.2 Primary Declarations & Theorems
- `sum_congr`
- `sum_zero`
- `sum_add`
- `sum_mul_right`
- `sum_swap`
- `incidence_entry`
- `matrix_push_is_source_fiber_sum`
- `matrix_operator_equals_fiber_operator`
- `all_declared_steps_preserved_and_reflected`
- `every_partial_run_and_paid_trace_preserved`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.Source25PairTransport` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_bridges/source25_transport.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.Source25PairTransport` for which the target invariant fails in `code/python/src/wdp/genesis_bridges/source25_transport.py`, or by a receipt hash mismatch in `docs/wdp_source25_pair_transport_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_bridges_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_genesis_bridges_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-06`, `DER-13`, `DER-31`, `DER-33`
- **Downstream Children**: `DER-38`, `DER-64`
