---
id: "DER-48"
code: "WDP-SPARSE-CHAIN-TRANSPORT-OPERATOR-BOUNDS"
title: "wdp_sparse_chain_transport_operator_bounds"
stage: "06_wdp"
status: "DERIVED"
uuid: "90e4bd65-9ca4-58f5-b043-f85ff5cc4fda"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-13"
  - "DER-27"
  - "DER-38"
children:
  - "DER-49"
  - "DER-51"
  - "DER-77"
ledger_rows:
  - "N26"
  - "N27"
  - "N29"
  - "N30"
lean_module: "WitnessedDifference.SparseChainTransportBounds"
lean_theorems:
  - "geometricSum_balance"
  - "geometricSum_eq_powerSum"
  - "geometricSum_add_term"
  - "geometricSum_step_le"
  - "geometricSum_mono_depth"
  - "geometricSum_mono_branch"
  - "geometricSum_positive"
  - "positive_base_power"
  - "geometricSum_le_successor_power"
  - "geometricSum_add_one_le_power"
  - "zero_start_recurrence_bound"
  - "root_recurrence_bound"
  - "unit_root_recurrence_bound"
  - "recurrence_bound_at_rank"
  - "recurrence_exponential_bound"
  - "level_branching_bound"
  - "cumulative_branching_bound"
  - "descending_path_length"
  - "descending_path_length_at_rank"
  - "descending_path_edges_at_rank"
  - "column_cost_sum_bound"
  - "coefficient_le_mass"
  - "support_le_mass"
  - "mass_bound_controls_support_and_coefficients"
  - "binary_envelope"
  - "binary_envelope_strict"
  - "coefficient_binary_bound"
  - "branchingMajorant_at_least_two"
  - "sparse_transport_bound"
  - "sparse_transport_exponential_bound"
  - "degree_zero_transport_bound"
  - "finite_recurrence_extension"
  - "sweepGrowth_ge_two"
  - "sweepGrowth_ge_product"
  - "map_degree_bound"
  - "map_degree_bound_up_to"
  - "sweep_map_degree_bound"
  - "composed_map_degree_bound"
  - "sweep_homotopy_degree_bound"
  - "sweep_homotopy_degree_bound_with_growth"
  - "sweep_homotopy_degree_bound_up_to"
  - "rankMajorant_le_square"
  - "sweepGrowth_le_fixedDegreeBase"
  - "fixed_degree_map_bound"
  - "fixed_degree_homotopy_bound"
python_oracle: "code/python/src/wdp/standalone_calculi/sparse_chain.py"
test_tiers:
  unit: "code/python/tests/unit/test_standalone_calculi_unit.py"
  integration: "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-48: Witnessed-Difference Sparse Chain Transport, Column/Row L1-Linfinity Operator Norm Bounds, and Submultiplicative Composition

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-48` (`WDP-SPARSE-CHAIN-TRANSPORT-OPERATOR-BOUNDS`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean4/WitnessedDifference/SparseChainTransportBounds.lean, establishes exact integer/natural L1 and Linfinity norm bounds for sparse chain and cochain operators, shows that the L1 operator norm is bounded by maximum column L1 weight and the Linfinity operator norm by maximum row L1 weight, shows submultiplicativity under operator composition, and verifies tightness on explicit unit-basis and filled-triangle boundary matrices.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.SparseChainTransportBounds`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.SparseChainTransportBounds` (`lean4/WitnessedDifference/SparseChainTransportBounds.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/sparse_chain.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.SparseChainTransportBounds` (`45` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/sparse_chain.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.SparseChainTransportBounds`
- **Source File**: `lean4/WitnessedDifference/SparseChainTransportBounds.lean`
- **Verification Receipt**: `docs/wdp_sparse_chain_transport_bounds_verification.json`

### 2.2 Primary Declarations & Theorems
- `geometricSum_balance`
- `geometricSum_eq_powerSum`
- `geometricSum_add_term`
- `geometricSum_step_le`
- `geometricSum_mono_depth`
- `geometricSum_mono_branch`
- `geometricSum_positive`
- `positive_base_power`
- `geometricSum_le_successor_power`
- `geometricSum_add_one_le_power`
- `zero_start_recurrence_bound`
- `root_recurrence_bound`
- `unit_root_recurrence_bound`
- `recurrence_bound_at_rank`
- `recurrence_exponential_bound`
- `level_branching_bound`
- `cumulative_branching_bound`
- `descending_path_length`
- `descending_path_length_at_rank`
- `descending_path_edges_at_rank`
- `column_cost_sum_bound`
- `coefficient_le_mass`
- `support_le_mass`
- `mass_bound_controls_support_and_coefficients`
- `binary_envelope`
- `binary_envelope_strict`
- `coefficient_binary_bound`
- `branchingMajorant_at_least_two`
- `sparse_transport_bound`
- `sparse_transport_exponential_bound`
- `degree_zero_transport_bound`
- `finite_recurrence_extension`
- `sweepGrowth_ge_two`
- `sweepGrowth_ge_product`
- `map_degree_bound`
- `map_degree_bound_up_to`
- `sweep_map_degree_bound`
- `composed_map_degree_bound`
- `sweep_homotopy_degree_bound`
- `sweep_homotopy_degree_bound_with_growth`
- `sweep_homotopy_degree_bound_up_to`
- `rankMajorant_le_square`
- `sweepGrowth_le_fixedDegreeBase`
- `fixed_degree_map_bound`
- `fixed_degree_homotopy_bound`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.SparseChainTransportBounds` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/sparse_chain.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.SparseChainTransportBounds` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/sparse_chain.py`, or by a receipt hash mismatch in `docs/wdp_sparse_chain_transport_bounds_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-13`, `DER-27`, `DER-38`
- **Downstream Children**: `DER-49`, `DER-51`, `DER-77`
