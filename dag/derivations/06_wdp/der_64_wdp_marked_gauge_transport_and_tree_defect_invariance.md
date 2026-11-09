---
id: "DER-64"
code: "WDP-MARKED-GAUGE-TRANSPORT-AND-TREE-DEFECT-INVARIANCE"
title: "wdp_marked_gauge_transport_and_tree_defect_invariance"
stage: "06_wdp"
status: "DERIVED"
uuid: "e730584c-151e-5f8a-8377-e8543af53f8f"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-37"
  - "DER-47"
children:
  - "IMG-07"
  - "DER-75"
ledger_rows:
  - "OQ-02"
  - "RT-04"
  - "N26"
  - "N29"
lean_module: "WitnessedDifference.MarkedGaugeTransport"
lean_theorems:
  - "cyclic_diagnostic"
  - "diagnostic_after_shift"
  - "diagnostic_after_normal"
  - "diagnostic_pullback_rename"
  - "balance_record_after_shift"
  - "balance_record_after_normal"
  - "same_fixed_iff_gradient"
  - "one_raise_excess"
  - "one_raise_same_fixed"
  - "add_term_is_source_step"
  - "identify_01_is_source_step"
  - "added_term_triangle_obstruction"
  - "identified_triangle_obstruction"
  - "original_marked_triangles_balanced"
  - "identification_changes_marked_balance"
  - "filled_direction_changes_balance"
  - "nonzero_cycle_forbids_gradient"
  - "term_addition_result_not_gradient"
  - "identification_result_not_gradient"
python_oracle: "code/python/src/wdp/genesis_bridges/marked_gauge.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_bridges_unit.py"
  integration: "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-64: Marked Gauge Transport over Rooted Spanning Trees and Fundamental Cycle Holonomy Invariance

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-64` (`WDP-MARKED-GAUGE-TRANSPORT-AND-TREE-DEFECT-INVARIANCE`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 port of WitnessedDifference.MarkedGaugeTransport (19 theorems, zero sorry, zero Classical.choice): combines RootGaugeNormalization and Source25PairTransport to establish that marked gauge transformations annihilate tree-edge potentials while preserving fundamental cycle holonomies and identifying marked balance records.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.MarkedGaugeTransport`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.MarkedGaugeTransport` (`lean4/WitnessedDifference/MarkedGaugeTransport.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_bridges/marked_gauge.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.MarkedGaugeTransport` (`19` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_bridges/marked_gauge.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.MarkedGaugeTransport`
- **Source File**: `lean4/WitnessedDifference/MarkedGaugeTransport.lean`
- **Verification Receipt**: `docs/wdp_marked_gauge_transport_verification.json`

### 2.2 Primary Declarations & Theorems
- `cyclic_diagnostic`
- `diagnostic_after_shift`
- `diagnostic_after_normal`
- `diagnostic_pullback_rename`
- `balance_record_after_shift`
- `balance_record_after_normal`
- `same_fixed_iff_gradient`
- `one_raise_excess`
- `one_raise_same_fixed`
- `add_term_is_source_step`
- `identify_01_is_source_step`
- `added_term_triangle_obstruction`
- `identified_triangle_obstruction`
- `original_marked_triangles_balanced`
- `identification_changes_marked_balance`
- `filled_direction_changes_balance`
- `nonzero_cycle_forbids_gradient`
- `term_addition_result_not_gradient`
- `identification_result_not_gradient`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.MarkedGaugeTransport` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_bridges/marked_gauge.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.MarkedGaugeTransport` for which the target invariant fails in `code/python/src/wdp/genesis_bridges/marked_gauge.py`, or by a receipt hash mismatch in `docs/wdp_marked_gauge_transport_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_bridges_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_genesis_bridges_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-37`, `DER-47`
- **Downstream Children**: `IMG-07`, `DER-75`
