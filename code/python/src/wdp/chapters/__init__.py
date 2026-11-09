"""WDP Canonical Chapters 1 through 22.

AuthorityEffect: None; constructive finite quantum foundations and difference calculus.
"""

from __future__ import annotations

from .ch01_admitted_cut import (
    PointedCensus,
    PointedRelation,
    check_pointed_relation_predicates,
    closed_form_pointed_census,
    enumerate_pointed_relations,
    evaluate_ch01,
)
from .ch02_residuals_witness import (
    TypedWitnessToken,
    WitnessRole,
    adapt_witness_role,
    create_typed_witness,
    evaluate_ch02,
)
from .ch03_symmetry_retention import (
    PermutationAction,
    evaluate_ch03,
    find_fixed_points,
    partition_refinement_congruence,
    verify_no_equivariant_selection,
)
from .ch04_cochains_quotients import (
    FilledTriangleResult,
    compute_path_discrepancy,
    evaluate_ch04,
    solve_triangle_circulation_certificate,
    verify_growth_monotonicity,
)
from .ch05_quantum_carriers import (
    commutator_trace_obstruction,
    connection_laplacian_hermitian_psd,
    discrete_wigner_signed_valuation,
    evaluate_ch05,
    mub_rank1_projector_sum_identity,
)
from .ch06_succession_order import (
    evaluate_ch06,
    is_reachability_strict_partial_order,
    tarjan_scc_condensation,
)
from .ch07_duration_clocks import (
    check_exact_path_independence,
    clock_error_budget_accumulation,
    duration_sum,
    evaluate_ch07,
)
from .ch08_multiplicity_weight import (
    evaluate_ch08,
    normalize_finite_weights,
    pushforward_measure,
)
from .ch09_probability_fences import (
    evaluate_ch09,
    normalize_lp,
    verify_lp_norms_distinct,
)
from .ch10_layered_observer import (
    evaluate_ch10,
    grammar_resolution_bound,
    observer_family_order,
    quotient_observer_bound,
)
from .ch11_intersubjective_descent import (
    critical_context_witnesses,
    cycle_patch_max_cost,
    evaluate_ch11,
)
from .ch12_observation_ladder import (
    evaluate_ch12,
    validate_observation_receipt,
    verify_no_auth_standing_coercion,
)
from .ch13_measurement_extension import (
    compose_affine_calibrations,
    evaluate_ch13,
    verify_interval_order_preservation,
)
from .ch14_self_reference import (
    evaluate_ch14,
    presentation_blind_spot,
    subspace_injectivity_elimination,
)
from .ch15_authority_isolation import (
    evaluate_ch15,
    observer_report_simulation,
    verify_authority_isolation,
)
from .ch16_spatial_curvature import (
    evaluate_ch16,
    function_descends_obstruction,
    normalized_chain_contraction_check,
)
from .ch17_weighted_histories import (
    evaluate_ch17,
    history_matrix_power_sum,
    matrix_lumpability_block_sums,
    verify_zerosumfree_semiring,
)
from .ch18_quantum_audit import (
    census_gaussian_integer_2x2_unitaries,
    evaluate_ch18,
    kochen_specker_18_vectors_uncolorable,
    signed_cancellation_fixture_rejected,
    signed_shear_breaks_corner,
    verify_classical_instrument,
    verify_stochastic_and_permutation_inverse,
)
from .ch19_unpaid_interfaces import (
    evaluate_ch19,
    povm_does_not_determine_instrument,
    pr_box_missing_global_section,
    pythagorean_phase_no_square_root,
    sorkin_3path_alternating_sum,
)
from .ch20_relative_completeness import (
    QueryStatus,
    evaluate_ch20,
    evaluate_relative_completeness,
)
from .ch21_open_obligations import (
    evaluate_ch21,
    verify_bridge_obligation_pricing,
)
from .ch22_synthesis_calculus import (
    evaluate_ch22,
    replay_all_canonical_chapters,
)

__all__ = [
    # Ch 01
    "PointedRelation",
    "PointedCensus",
    "check_pointed_relation_predicates",
    "enumerate_pointed_relations",
    "closed_form_pointed_census",
    "evaluate_ch01",
    # Ch 02
    "WitnessRole",
    "TypedWitnessToken",
    "create_typed_witness",
    "adapt_witness_role",
    "evaluate_ch02",
    # Ch 03
    "PermutationAction",
    "find_fixed_points",
    "verify_no_equivariant_selection",
    "partition_refinement_congruence",
    "evaluate_ch03",
    # Ch 04
    "FilledTriangleResult",
    "solve_triangle_circulation_certificate",
    "compute_path_discrepancy",
    "verify_growth_monotonicity",
    "evaluate_ch04",
    # Ch 05
    "connection_laplacian_hermitian_psd",
    "commutator_trace_obstruction",
    "discrete_wigner_signed_valuation",
    "mub_rank1_projector_sum_identity",
    "evaluate_ch05",
    # Ch 06
    "is_reachability_strict_partial_order",
    "tarjan_scc_condensation",
    "evaluate_ch06",
    # Ch 07
    "duration_sum",
    "check_exact_path_independence",
    "clock_error_budget_accumulation",
    "evaluate_ch07",
    # Ch 08
    "normalize_finite_weights",
    "pushforward_measure",
    "evaluate_ch08",
    # Ch 09
    "normalize_lp",
    "verify_lp_norms_distinct",
    "evaluate_ch09",
    # Ch 10
    "observer_family_order",
    "grammar_resolution_bound",
    "quotient_observer_bound",
    "evaluate_ch10",
    # Ch 11
    "critical_context_witnesses",
    "cycle_patch_max_cost",
    "evaluate_ch11",
    # Ch 12
    "validate_observation_receipt",
    "verify_no_auth_standing_coercion",
    "evaluate_ch12",
    # Ch 13
    "compose_affine_calibrations",
    "verify_interval_order_preservation",
    "evaluate_ch13",
    # Ch 14
    "presentation_blind_spot",
    "subspace_injectivity_elimination",
    "evaluate_ch14",
    # Ch 15
    "verify_authority_isolation",
    "observer_report_simulation",
    "evaluate_ch15",
    # Ch 16
    "function_descends_obstruction",
    "normalized_chain_contraction_check",
    "evaluate_ch16",
    # Ch 17
    "history_matrix_power_sum",
    "verify_zerosumfree_semiring",
    "matrix_lumpability_block_sums",
    "evaluate_ch17",
    # Ch 18
    "verify_stochastic_and_permutation_inverse",
    "census_gaussian_integer_2x2_unitaries",
    "signed_shear_breaks_corner",
    "verify_classical_instrument",
    "signed_cancellation_fixture_rejected",
    "kochen_specker_18_vectors_uncolorable",
    "evaluate_ch18",
    # Ch 19
    "sorkin_3path_alternating_sum",
    "pr_box_missing_global_section",
    "pythagorean_phase_no_square_root",
    "povm_does_not_determine_instrument",
    "evaluate_ch19",
    # Ch 20
    "QueryStatus",
    "evaluate_relative_completeness",
    "evaluate_ch20",
    # Ch 21
    "verify_bridge_obligation_pricing",
    "evaluate_ch21",
    # Ch 22
    "replay_all_canonical_chapters",
    "evaluate_ch22",
]
