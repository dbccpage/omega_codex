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
rust_oracle: "code/rust/src/wdp_standalone_calculi/calculi.rs"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-48 · Sparse transport recurrence, coefficient-mass, and degree bounds

## §1. Mathematical Statement

Over Nat, WitnessedDifference.SparseChainTransportBounds bounds geometric sums, ranked branching recurrences, support by coefficient mass, sums of column costs under per-column bounds, and map and homotopy growth under supplied degree bounds. The Rust finite check evaluates the geometric sum, rank and branching majorants, and a signed coefficient-vector fixture. Matrix operator norms and tightness lie outside these declarations.

## §2. Formal Proof Correspondence

The proofs iterate natural-number recurrences and sum finite lists. `sparse_transport_bound` takes an initial bound, a recurrence bound, and a rank bound. `column_cost_sum_bound` takes a bound on every column cost. `composed_map_degree_bound` combines explicit bounds for the component degrees. The linked receipt records all 45 declarations. [Lean source](../../../lean4/WitnessedDifference/SparseChainTransportBounds.lean) · [Verification receipt](../../../dag/derivations/06_wdp/lean_receipts/wdp_sparse_chain_transport_bounds_verification.json).

## §3. Computational Complexity / Mechanics

`test_der48_sparse_chain_transport_bounds` checks sums at depths 0, 1 and 3, the values of two majorants, and support 4 versus mass 10 on a signed integer vector. The standalone calculus kernel evaluates a rational geometric sum. The receipt checks validate the compiled declarations. These executions carry the named finite cases. [Rust check](../../../code/rust/checks/checks_g02/tests/test_wdp_layer6_suites.rs).

## §4. Falsification Criteria / Negative Controls

The recurrence and coefficient-mass hypotheses are supplied. A changed recurrence, missing mass premise, or source hash mismatch is grounds for refusing the corresponding claim.

[DAG](../../derivation_dag.json) · [Atlas claim](../../../atlas/atlas_claim_ledger.md#der-48).
