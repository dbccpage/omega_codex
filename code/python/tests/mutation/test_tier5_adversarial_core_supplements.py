"""Tier 5 Adversarial Coverage Hardening Suite: Core, Canonical Chapters 1-22, and Supplements.

Adversarial stress testing across:
1. Exact float and non-rational firewall enforcement in core, quotients, and chapter evaluators.
2. Exact simplex LP and obstruction quotient certificate verification with mutated certificates.
3. Canonical Chapters 1-22 boundary conditions, extreme parameter combinations, and refusal paths.
4. Quantum supplements: Peres-Horodecki PPT witnesses, CPTP channel contractivity, and Helstrom bounds.
5. Retention packet census and difference boundary classification.

AuthorityEffect: None; fail-closed verification under exact rational arithmetic.
"""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction
import pytest

from wdp.core import (
    Accepted,
    AuthorityEffect,
    GaussianRational,
    Outcome,
    RefusalCode,
    Refused,
    require_fraction,
    require_gaussian,
    require_gaussian_matrix,
    require_int,
    require_matrix,
    require_vector,
)
from wdp.cochains import FiniteComplex, d0_adjoint, d0_matrix, d1_matrix
from wdp.obstruction import (
    DiagnosticClass,
    LinearProgramSolution,
    ObstructionSignature,
    QuotientCertificate,
    classify_signature,
    compute_obstruction_signature,
    exact_quotient_l1,
    solve_standard_lp,
    verify_quotient_certificate,
    verify_standard_lp,
)
from wdp.canonical_chapters import (
    CANONICAL_CHAPTER_EVALUATORS,
    CANONICAL_CHAPTER_REGISTRY,
    evaluate_canonical_chapter,
)
from wdp.chapters.ch01_admitted_cut import (
    PointedCensus,
    PointedRelation,
    check_pointed_relation_predicates,
    closed_form_pointed_census,
    enumerate_pointed_relations,
    evaluate_ch01,
)
from wdp.chapters.ch02_residuals_witness import (
    TypedWitnessToken,
    WitnessRole,
    adapt_witness_role,
    compute_payload_digest,
    create_typed_witness,
    evaluate_ch02,
)
from wdp.chapters.ch03_symmetry_retention import (
    PermutationAction,
    evaluate_ch03,
    find_fixed_points,
    partition_refinement_congruence,
    verify_no_equivariant_selection,
)
from wdp.chapters.ch04_cochains_quotients import (
    FilledTriangleResult,
    compute_path_discrepancy,
    evaluate_ch04,
    solve_triangle_circulation_certificate,
    verify_growth_monotonicity,
)
from wdp.chapters.ch05_quantum_carriers import (
    commutator_trace_obstruction,
    connection_laplacian_hermitian_psd,
    discrete_wigner_signed_valuation,
    evaluate_ch05,
    mub_rank1_projector_sum_identity,
)
from wdp.chapters.ch06_succession_order import (
    evaluate_ch06,
    is_reachability_strict_partial_order,
    tarjan_scc_condensation,
)
from wdp.chapters.ch07_duration_clocks import (
    check_exact_path_independence,
    clock_error_budget_accumulation,
    duration_sum,
    evaluate_ch07,
)
from wdp.chapters.ch08_multiplicity_weight import (
    evaluate_ch08,
    normalize_finite_weights,
    pushforward_measure,
)
from wdp.chapters.ch09_probability_fences import (
    evaluate_ch09,
    normalize_lp,
    verify_lp_norms_distinct,
)
from wdp.chapters.ch10_layered_observer import (
    evaluate_ch10,
    grammar_resolution_bound,
    observer_family_order,
    quotient_observer_bound,
)
from wdp.chapters.ch11_intersubjective_descent import (
    critical_context_witnesses,
    cycle_patch_max_cost,
    evaluate_ch11,
)
from wdp.chapters.ch12_observation_ladder import (
    evaluate_ch12,
    validate_observation_receipt,
    verify_no_auth_standing_coercion,
)
from wdp.chapters.ch13_measurement_extension import (
    compose_affine_calibrations,
    evaluate_ch13,
    verify_interval_order_preservation,
)
from wdp.chapters.ch14_self_reference import (
    evaluate_ch14,
    presentation_blind_spot,
    subspace_injectivity_elimination,
)
from wdp.chapters.ch15_authority_isolation import (
    evaluate_ch15,
    observer_report_simulation,
    verify_authority_isolation,
)
from wdp.chapters.ch16_spatial_curvature import (
    evaluate_ch16,
    function_descends_obstruction,
    normalized_chain_contraction_check,
)
from wdp.chapters.ch17_weighted_histories import (
    evaluate_ch17,
    history_matrix_power_sum,
    matrix_lumpability_block_sums,
    verify_zerosumfree_semiring,
)
from wdp.chapters.ch18_quantum_audit import (
    census_gaussian_integer_2x2_unitaries,
    evaluate_ch18,
    kochen_specker_18_vectors_uncolorable,
    signed_shear_breaks_corner,
    verify_stochastic_and_permutation_inverse,
)
from wdp.chapters.ch19_unpaid_interfaces import (
    evaluate_ch19,
    povm_does_not_determine_instrument,
    pr_box_missing_global_section,
    pythagorean_phase_no_square_root,
    sorkin_3path_alternating_sum,
)
from wdp.chapters.ch20_relative_completeness import (
    QueryStatus,
    evaluate_ch20,
    evaluate_relative_completeness,
)
from wdp.chapters.ch21_open_obligations import (
    evaluate_ch21,
    verify_bridge_obligation_pricing,
)
from wdp.chapters.ch22_synthesis_calculus import (
    evaluate_ch22,
    replay_all_canonical_chapters,
)
from wdp.quantum_supplements.entanglement_witness import (
    EntanglementWitnessCertificate,
    construct_entanglement_witness,
    partial_transpose_b,
    verify_entanglement_witness,
)
from wdp.quantum_supplements.trace_norm_inequalities import (
    ContractivityReport,
    TraceNormAdditivityReport,
    apply_cptp_channel,
    schatten_1_norm_hermitian,
    schatten_2_norm_sq,
    verify_cptp_contractivity,
    verify_orthogonal_additivity,
)
from wdp.quantum_supplements.born_rule_bounds import (
    BornDifferenceReport,
    NonselectionWitness,
    evaluate_born_difference,
    verify_readout_nonselection,
)
from wdp.quantum_supplements.capacity_bounds import (
    HolevoBoundReport,
    PigeonholeConflict,
    holevo_difference_bounds,
    phase_pigeonhole_conflict,
)
from wdp.quantum_supplements.trotter_poly import evaluate_trotter_m1_dimension
from wdp.quantum_supplements.trotter_filter import verify_trotter_pair_normalization
from wdp.quantum_supplements.state_discrimination import (
    HelstromCertificate,
    compute_helstrom_bound,
    verify_helstrom_certificate,
)
from wdp.genesis_bridges.difference_boundaries import (
    PacketCensusReport,
    RetentionPacket,
    classify_all_1024_packets,
    evaluate_retention_conditions,
)
from wdp.genesis_bridges.policy_adapter import infimum_reindex_iff
from wdp.genesis_bridges.adapter_completeness import unique_factorization_iff
from wdp.quantum_supplements.linalg_utils import (
    GMatrix,
    gmat_add,
    gmat_dagger,
    gmat_eye,
    gmat_is_density_matrix,
    gmat_is_hermitian,
    gmat_is_psd,
    gmat_mul,
    gmat_scale,
    gmat_sub,
    gmat_trace,
    gmat_zeros,
)


# ============================================================================
# Section 1: Exact Float & Non-Rational Firewall Hardening
# ============================================================================

def test_require_int_adversarial_rejection():
    """Invariant: require_int strictly rejects booleans, floats, strings, and non-ints."""
    assert require_int(42) == 42
    assert require_int(-100) == -100

    # Booleans are subclasses of int in Python; must be explicitly rejected
    with pytest.raises(TypeError, match="Boolean rejected"):
        require_int(True)
    with pytest.raises(TypeError, match="Boolean rejected"):
        require_int(False)

    # Floats must be rejected
    for bad in (1.0, 0.0, -2.5, float("nan"), float("inf")):
        with pytest.raises(TypeError, match="Non-integer rejected"):
            require_int(bad)

    # Other non-int types
    for bad in ("42", None, Fraction(1, 1), [1]):
        with pytest.raises(TypeError, match="Non-integer rejected"):
            require_int(bad)


def test_require_fraction_adversarial_rejection():
    """Invariant: require_fraction strictly rejects booleans, floats, and unsupported types."""
    assert require_fraction(3) == Fraction(3, 1)
    assert require_fraction(Fraction(5, 7)) == Fraction(5, 7)

    with pytest.raises(TypeError, match="Boolean rejected"):
        require_fraction(True)
    with pytest.raises(TypeError, match="Boolean rejected"):
        require_fraction(False)

    for bad in (0.0, 1.5, -3.14, float("nan"), float("inf")):
        with pytest.raises(TypeError, match="Float rejected"):
            require_fraction(bad)

    for bad in ("3/4", None, complex(1, 2), (1, 2)):
        with pytest.raises(TypeError, match="Unsupported type"):
            require_fraction(bad)


def test_require_vector_and_matrix_ragged_and_float_rejections():
    """Invariant: require_vector and require_matrix reject floats and non-uniform shapes."""
    # Valid vector
    assert require_vector([1, Fraction(2, 3), -5]) == (Fraction(1, 1), Fraction(2, 3), Fraction(-5, 1))

    # Float in vector
    with pytest.raises(TypeError, match="Float rejected"):
        require_vector([Fraction(1, 1), 2.5])

    # Valid empty matrix
    assert require_matrix([]) == ()

    # Ragged matrix
    with pytest.raises(ValueError, match="Non-uniform row length"):
        require_matrix([[1, 2], [3]])

    # Float in matrix
    with pytest.raises(TypeError, match="Float rejected"):
        require_matrix([[1, 2], [3, 4.0]])

    # Non-sequence row 0 raises TypeError on len()
    with pytest.raises(TypeError):
        require_matrix([1, 2])

    # Subsequent non-sequence row raises explicit TypeError
    with pytest.raises(TypeError, match="must be a sequence"):
        require_matrix([[1, 2], 3])


def test_gaussian_rational_arithmetic_and_field_invariants():
    """Invariant: GaussianRational satisfies exact field axioms over Q(i)."""
    z1 = GaussianRational.from_parts(Fraction(3, 5), Fraction(4, 5))
    z2 = GaussianRational.from_parts(1, -2)

    # Unit norm
    assert z1.norm_sq() == Fraction(1, 1)

    # Inversion
    inv_z1 = z1.inverse()
    assert z1 * inv_z1 == GaussianRational.from_parts(1, 0)

    # Zero division
    with pytest.raises(ZeroDivisionError):
        GaussianRational.from_parts(0, 0).inverse()

    # Rejection of float injection in construction
    with pytest.raises(TypeError, match="Float rejected"):
        GaussianRational.from_parts(1.0, 0)
    with pytest.raises(TypeError, match="Float rejected"):
        GaussianRational.from_parts(0, 1.0)


def test_evaluate_canonical_chapter_bounds_and_type_guards():
    """Invariant: evaluate_canonical_chapter rejects non-int and out-of-range chapters."""
    # Type guards: floats and bools rejected with SCOPE_VIOLATION
    for bad_ch in (1.0, 22.0, True, False, "1", None):
        out = evaluate_canonical_chapter(bad_ch)
        assert not out.is_ok
        assert out.code == RefusalCode.SCOPE_VIOLATION

    # Out of range integers rejected with SCOPE_VIOLATION
    for out_range in (0, -1, 23, 100):
        out = evaluate_canonical_chapter(out_range)
        assert not out.is_ok
        assert out.code == RefusalCode.SCOPE_VIOLATION

    # All canonical chapters 1..22 execute with is_ok and AuthorityEffect.NONE
    for valid_ch in range(1, 23):
        out = evaluate_canonical_chapter(valid_ch)
        assert out.is_ok
        assert out.authority_effect == AuthorityEffect.NONE


# ============================================================================
# Section 2: Exact Simplex LP & Obstruction Quotient Certificate Hardening
# ============================================================================

def test_simplex_lp_empty_and_trivial_systems():
    """Invariant: solve_standard_lp returns zero solution for empty matrix/rhs."""
    res = solve_standard_lp(costs=[], matrix=[], rhs=[])
    assert res.is_ok
    assert res.value.value == Fraction(0, 1)
    assert res.value.primal == ()


def test_simplex_lp_infeasible_problem_refusal():
    """Invariant: solve_standard_lp fails closed with NO_RULE when LP is infeasible."""
    # Min x1 + x2 subject to x1 + x2 = 1, x1 + x2 = 2, x1, x2 >= 0 (Contradictory)
    costs = [1, 1]
    matrix = [
        [1, 1],
        [1, 1],
    ]
    rhs = [1, 2]
    out = solve_standard_lp(costs, matrix, rhs)
    assert not out.is_ok
    assert out.code == RefusalCode.NO_RULE


def test_simplex_lp_unbounded_problem_refusal():
    """Invariant: solve_standard_lp returns Refused(UNBOUNDED) when cost is unbounded below."""
    # Min -x1 subject to x1 - x2 = 0, x1, x2 >= 0 (Unbounded as x1 -> inf)
    costs = [-1, 0]
    matrix = [[1, -1]]
    rhs = [0]
    out = solve_standard_lp(costs, matrix, rhs)
    assert not out.is_ok
    assert out.code == RefusalCode.UNBOUNDED


def test_exact_quotient_l1_invalid_inputs():
    """Invariant: exact_quotient_l1 rejects dimension mismatch and non-positive weights."""
    k3 = FiniteComplex(vertices=(0, 1, 2), edges=((0, 1), (1, 2), (0, 2)), faces=())

    # Dimension mismatch: cochain length 2 != edge count 3
    out_dim = exact_quotient_l1(k3, cochain=(1, 2))
    assert not out_dim.is_ok
    assert out_dim.code == RefusalCode.INVALID_INPUT

    # Non-positive weight: weight 0 rejected
    out_zero_w = exact_quotient_l1(k3, cochain=(1, 1, 0), weights=(1, 0, 1))
    assert not out_zero_w.is_ok
    assert out_zero_w.code == RefusalCode.INVALID_INPUT

    # Negative weight rejected
    out_neg_w = exact_quotient_l1(k3, cochain=(1, 1, 0), weights=(1, -1, 1))
    assert not out_neg_w.is_ok
    assert out_neg_w.code == RefusalCode.INVALID_INPUT


def test_exact_quotient_l1_empty_edges_complex():
    """Invariant: exact_quotient_l1 on complex with no edges evaluates to zero cost."""
    k_empty = FiniteComplex(vertices=(0, 1), edges=(), faces=())
    out = exact_quotient_l1(k_empty, cochain=())
    assert out.is_ok
    cert = out.value
    assert cert.value == Fraction(0, 1)
    assert cert.residual == ()
    assert verify_quotient_certificate(cert).is_ok


def test_verify_quotient_certificate_adversarial_mutations():
    """Invariant: verify_quotient_certificate rejects tampered primal, dual, and optimality components."""
    k3 = FiniteComplex(vertices=(0, 1, 2), edges=((0, 1), (1, 2), (0, 2)), faces=())
    delta = (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1))
    out = exact_quotient_l1(k3, delta)
    assert out.is_ok
    valid_cert = out.value
    assert verify_quotient_certificate(valid_cert).is_ok

    # Mutation 1: Tamper residual vector so residual != h - d0 f
    bad_res_cert = replace(valid_cert, residual=(Fraction(99, 1), valid_cert.residual[1], valid_cert.residual[2]))
    m1 = verify_quotient_certificate(bad_res_cert)
    assert not m1.is_ok and m1.code == RefusalCode.CERTIFICATE_MISMATCH

    # Mutation 2: Tamper objective value
    bad_val_cert = replace(valid_cert, value=valid_cert.value + Fraction(1, 1))
    m2 = verify_quotient_certificate(bad_val_cert)
    assert not m2.is_ok and m2.code == RefusalCode.CERTIFICATE_MISMATCH

    # Mutation 3: Violate dual bound |y_e| <= w_e (weights are 1)
    bad_dual_bound = replace(valid_cert, dual=(Fraction(2, 1), valid_cert.dual[1], valid_cert.dual[2]))
    m3 = verify_quotient_certificate(bad_dual_bound)
    assert not m3.is_ok and m3.code == RefusalCode.CERTIFICATE_MISMATCH

    # Mutation 4: Break dual circulation condition d0* y == 0
    # y = (1, 1, -1) has div=(0, 0, 0); tamper to (1, 0, 0)
    bad_div_cert = replace(valid_cert, dual=(Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)))
    m4 = verify_quotient_certificate(bad_div_cert)
    assert not m4.is_ok and m4.code == RefusalCode.CERTIFICATE_MISMATCH

    # Mutation 5: Non-certificate type
    m5 = verify_quotient_certificate("not_a_cert")  # type: ignore[arg-type]
    assert not m5.is_ok and m5.code == RefusalCode.INVALID_INPUT


def test_classify_signature_quadrants_and_refusals():
    """Invariant: classify_signature enforces diagnostic trichotomy and rejects negative/obstructed charges."""
    # Diagnostic trichotomy
    assert classify_signature(0, 0) == DiagnosticClass.EXACT_CLASS
    assert classify_signature(1, 0) == DiagnosticClass.CLOSED_RESIDUAL
    assert classify_signature(2, 3) == DiagnosticClass.ACTIVE_CLOSURE_FAILURE

    # Negative charges reject
    with pytest.raises(ValueError, match="Charges cannot be negative"):
        classify_signature(-1, 0)
    with pytest.raises(ValueError, match="Charges cannot be negative"):
        classify_signature(0, -1)

    # Fourth quadrant (phi=0, gamma > 0) is mathematically obstructed and must raise
    with pytest.raises(ValueError, match="mathematically obstructed"):
        classify_signature(0, 1)


# ============================================================================
# Section 3: Canonical Chapters 1–22 Boundary & Edge-Case Stress Testing
# ============================================================================

def test_ch01_pointed_relation_enumeration_and_census_boundaries():
    """Invariant: Chapter 1 enumeration bounds and census consistency."""
    # n out of bounds raises ValueError
    for bad_n in (0, -1, 4, 10):
        with pytest.raises(ValueError, match="Enumeration supported only for n in"):
            enumerate_pointed_relations(bad_n)

    # Check n=1 and n=2 census counts against exhaustive enumeration
    for n in (1, 2):
        rels = enumerate_pointed_relations(n)
        census = closed_form_pointed_census(n)
        assert len(rels) == census.total

        rel_count = sum(1 for r in rels if check_pointed_relation_predicates(r)["is_related"])
        assert rel_count == census.related

        dist_count = sum(1 for r in rels if check_pointed_relation_predicates(r)["is_distinct"])
        assert dist_count == census.distinct


def test_ch02_witness_token_digest_validation_and_adapter_fail_closed():
    """Invariant: Chapter 2 witness tokens enforce 64-char hex digest and adapter closure."""
    # Token rejects digest of invalid length
    with pytest.raises(ValueError, match="Invalid SHA-256 digest"):
        TypedWitnessToken(
            role=WitnessRole.REGISTRATION,
            tag="t1",
            payload={},
            digest="short_digest",
        )

    # Token rejects invalid witness role
    with pytest.raises(TypeError, match="Invalid witness role"):
        TypedWitnessToken(
            role="NotARole",  # type: ignore[arg-type]
            tag="t1",
            payload={},
            digest="0" * 64,
        )

    # Created witness adapts to self without extra hypotheses
    t_out = create_typed_witness(WitnessRole.DISTINCTION, "tag1", {"k": 1})
    assert t_out.is_ok
    token = t_out.value
    self_adapt = adapt_witness_role(token, WitnessRole.DISTINCTION, declared_hypotheses=())
    assert self_adapt.is_ok and self_adapt.value == token

    # Cross-role adaptation fails closed without hypothesis
    bad_adapt = adapt_witness_role(token, WitnessRole.RECEIPT, declared_hypotheses=())
    assert not bad_adapt.is_ok
    assert bad_adapt.code == RefusalCode.SCOPE_VIOLATION

    # Cross-role adaptation succeeds when declared
    hyp = "ADAPTER_DISTINCTION_TO_RECEIPT"
    good_adapt = adapt_witness_role(token, WitnessRole.RECEIPT, declared_hypotheses=(hyp,))
    assert good_adapt.is_ok
    assert good_adapt.value.role == WitnessRole.RECEIPT


def test_ch03_permutation_action_and_equivariant_selection():
    """Invariant: Chapter 3 permutation action validates length and verifies no-equivariant-selection."""
    # Generator length mismatch raises ValueError
    with pytest.raises(ValueError, match="length mismatch"):
        PermutationAction(carrier=(0, 1), generators=((0, 1, 2),))

    # n < 2 has no non-trivial equivariant selection obstruction
    assert verify_no_equivariant_selection(0) is False
    assert verify_no_equivariant_selection(1) is False

    # n >= 2 has no fixed points under Sym(n)
    for n in (2, 3, 4):
        assert verify_no_equivariant_selection(n) is True


def test_ch06_reachability_strict_partial_order_on_cyclic_graphs():
    """Invariant: Chapter 6 reachability is not a strict partial order when graph has cycles."""
    # Graph with cycle: 0 -> 1 -> 2 -> 0
    cycle_vertices = (0, 1, 2)
    cycle_edges = ((0, 1), (1, 2), (2, 0))
    transitive, irreflexive = is_reachability_strict_partial_order(cycle_vertices, cycle_edges)
    assert transitive is True
    assert irreflexive is False  # Fails irreflexivity due to cycle

    # Condensation collapses the 3-cycle to a single SCC
    sccs = tarjan_scc_condensation(cycle_vertices, cycle_edges)
    assert len(sccs) == 1
    assert sccs[0] == (0, 1, 2)


def test_ch07_duration_sum_negative_and_path_independence():
    """Invariant: Chapter 7 duration rejects negative step and enforces matching path endpoints."""
    # Negative duration step raises ValueError
    with pytest.raises(ValueError, match="must be non-negative"):
        duration_sum((Fraction(1, 2), Fraction(-1, 4)))

    # Empty path in path independence check raises ValueError
    pot = {0: Fraction(0, 1), 1: Fraction(1, 1)}
    with pytest.raises(ValueError, match="Paths must be non-empty"):
        check_exact_path_independence(pot, (), (0, 1))

    # Mismatched endpoints raise ValueError
    with pytest.raises(ValueError, match="Paths must share initial and final endpoints"):
        check_exact_path_independence(pot, (0, 1), (0, 2))


def test_ch08_normalize_finite_weights_rejections():
    """Invariant: Chapter 8 weight normalization rejects empty, negative, or all-zero masses."""
    with pytest.raises(ValueError, match="must be non-empty"):
        normalize_finite_weights(())

    with pytest.raises(ValueError, match="must be non-negative"):
        normalize_finite_weights((Fraction(1, 1), Fraction(-1, 2)))

    with pytest.raises(ValueError, match="strictly positive"):
        normalize_finite_weights((Fraction(0, 1), Fraction(0, 1)))


def test_ch09_normalize_lp_power_and_zero_rejections():
    """Invariant: Chapter 9 Lp normalization rejects non-positive power or zero weight."""
    with pytest.raises(ValueError, match="Power p must be positive integer"):
        normalize_lp((Fraction(1, 1), Fraction(2, 1)), p=0)

    with pytest.raises(ValueError, match="Total weight must be positive"):
        normalize_lp((Fraction(0, 1), Fraction(0, 1)), p=2)


def test_ch11_cycle_patch_max_cost_boundary_checks():
    """Invariant: Chapter 11 cycle patch defect requires m >= 3 and evaluates (m-1)/m * |c|."""
    # m < 3 raises ValueError
    for bad_m in (0, 1, 2):
        with pytest.raises(ValueError, match="Cycle must have length at least 3"):
            cycle_patch_max_cost(bad_m, Fraction(1, 1))

    # c = 0 evaluates to 0
    assert cycle_patch_max_cost(5, Fraction(0, 1)) == Fraction(0, 1)

    # Negative c uses absolute value
    assert cycle_patch_max_cost(4, Fraction(-2, 1)) == Fraction(3, 2)


def test_ch12_observation_receipt_missing_stages_and_unknown_status():
    """Invariant: Chapter 12 observation receipt requires all 5 stages and valid status."""
    base_receipt = {
        "1_interaction": {"sensor": "s1"},
        "2_registration": {"mark": "m1"},
        "3_typed_witness": {"role": "Obs"},
        "4_recomparison": {"match": True},
        "5_evaluator_result": {"status": "ACCEPT"},
    }

    # Missing each stage individually causes refusal with SCOPE_VIOLATION
    for stage_key in ("1_interaction", "2_registration", "3_typed_witness", "4_recomparison", "5_evaluator_result"):
        corrupted = dict(base_receipt)
        del corrupted[stage_key]
        out = validate_observation_receipt(corrupted)
        assert not out.is_ok
        assert out.code == RefusalCode.SCOPE_VIOLATION

    # Unknown status causes refusal with INVALID_INPUT
    bad_status_receipt = dict(base_receipt)
    bad_status_receipt["5_evaluator_result"] = {"status": "MAYBE"}
    out = validate_observation_receipt(bad_status_receipt)
    assert not out.is_ok
    assert out.code == RefusalCode.INVALID_INPUT


def test_ch13_affine_calibration_negative_radii_rejection():
    """Invariant: Chapter 13 calibration rejects negative initial radius or negative error bounds."""
    # Negative initial radius raises ValueError
    stages = [(Fraction(1, 1), Fraction(0, 1), Fraction(1, 10), Fraction(1, 10), Fraction(1, 10))]
    with pytest.raises(ValueError, match="Initial radius must be non-negative"):
        compose_affine_calibrations(stages, Fraction(0, 1), Fraction(-1, 10))

    # Negative alpha raises ValueError
    bad_stage = [(Fraction(1, 1), Fraction(0, 1), Fraction(-1, 10), Fraction(1, 10), Fraction(1, 10))]
    with pytest.raises(ValueError, match="Error bounds must be non-negative"):
        compose_affine_calibrations(bad_stage, Fraction(0, 1), Fraction(0, 1))


def test_ch16_chain_contraction_dimension_mismatch_and_non_identity():
    """Invariant: Chapter 16 chain contraction rejects dimension mismatch and non-identity retraction."""
    # Empty matrices return False
    assert normalized_chain_contraction_check((), ()) is False

    # Dimension mismatch: inclusion 2x1, retraction 1x3
    inc = ((Fraction(1, 1),), (Fraction(0, 1),))
    ret_mismatch = ((Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)),)
    assert normalized_chain_contraction_check(inc, ret_mismatch) is False

    # Non-identity product: r * i = [[2]] != [[1]]
    ret_wrong = ((Fraction(2, 1), Fraction(0, 1)),)
    assert normalized_chain_contraction_check(inc, ret_wrong) is False


def test_ch17_history_power_sum_bounds_and_zerosumfree():
    """Invariant: Chapter 17 history matrix powers reject negative steps and out-of-bounds indices."""
    mat = ((Fraction(1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(1, 1)))

    # Negative steps raise ValueError
    with pytest.raises(ValueError, match="Steps must be non-negative"):
        history_matrix_power_sum(mat, 0, 0, steps=-1)

    # Out of bounds indices raise IndexError
    with pytest.raises(IndexError, match="out of bounds"):
        history_matrix_power_sum(mat, 0, 5, steps=2)

    # Zerosumfree semiring: negative weight exits non-negative semiring
    assert verify_zerosumfree_semiring((Fraction(1, 2), Fraction(-1, 2))) is False
    assert verify_zerosumfree_semiring((Fraction(0, 1), Fraction(0, 1))) is True
    assert verify_zerosumfree_semiring((Fraction(1, 1), Fraction(0, 1))) is True


def test_ch19_sorkin_3path_amplitude_count_rejection():
    """Invariant: Chapter 19 Sorkin 3-path calculation requires exactly 3 amplitudes."""
    for bad_count in (1, 2, 4, 5):
        amps = tuple(Fraction(1, 1) for _ in range(bad_count))
        with pytest.raises(ValueError, match="Exactly 3 amplitudes required"):
            sorkin_3path_alternating_sum(amps, power=2)


def test_ch20_relative_completeness_unknown_query_status():
    """Invariant: Chapter 20 evaluation rejects unknown query evaluation statuses."""
    eval_map = {
        "q1": "PROVED",
        "q2": "UNKNOWN_SPECULATIVE_STATUS",
    }
    assert evaluate_relative_completeness(eval_map, ("q1", "q2")) is False
    assert evaluate_relative_completeness(eval_map, ("q1",)) is True


def test_ch21_bridge_obligation_pricing_circularity_rejection():
    """Invariant: Chapter 21 pricing rejects empty admissions and circular provider references."""
    # Circular provider: provider == admission
    circular_map = {"ADM_01": "ADM_01"}
    res_circ = verify_bridge_obligation_pricing(circular_map)
    assert res_circ["all_admissions_priced"] is False

    # Empty admission key
    empty_adm = {"": "TFQ-001"}
    res_empty = verify_bridge_obligation_pricing(empty_adm)
    assert res_empty["all_admissions_priced"] is False


# ============================================================================
# Section 4: Quantum Supplements Adversarial Hardening
# ============================================================================

def test_partial_transpose_dimension_guard():
    """Invariant: partial_transpose_b rejects matrix dimension not matching da * db."""
    bad_mat = (
        (GaussianRational.from_parts(1, 0), GaussianRational.from_parts(0, 0)),
        (GaussianRational.from_parts(0, 0), GaussianRational.from_parts(1, 0)),
    )
    with pytest.raises(ValueError, match="must match da \\* db"):
        partial_transpose_b(bad_mat, da=2, db=2)


def test_entanglement_witness_tampering_refusal():
    """Invariant: verify_entanglement_witness rejects tampered witness and invalid states."""
    half = GaussianRational.from_parts(Fraction(1, 2), 0)
    zero = GaussianRational.from_parts(0, 0)
    bell_phi_plus = (
        (half, zero, zero, half),
        (zero, zero, zero, zero),
        (zero, zero, zero, zero),
        (half, zero, zero, half),
    )
    cert_out = construct_entanglement_witness(bell_phi_plus, 2, 2)
    assert cert_out.is_ok
    cert = cert_out.value
    assert cert.is_entangled is True

    # Valid witness verification
    v_out = verify_entanglement_witness(bell_phi_plus, cert, 2, 2)
    assert v_out.is_ok and v_out.value is True

    # Mutation 1: Non-Hermitian witness W
    one = GaussianRational.from_parts(1, 0)
    bad_w = list(list(row) for row in cert.witness_w)
    bad_w[0][1] = one  # Break Hermiticity: (0, 1) != conj(1, 0)
    bad_w[1][0] = zero
    res1 = verify_entanglement_witness(bell_phi_plus, bad_w, 2, 2)
    assert not res1.is_ok and res1.code == RefusalCode.CERTIFICATE_MISMATCH

    # Mutation 2: State rho not PSD (negative eigenvalue)
    neg_half = GaussianRational.from_parts(Fraction(-1, 2), 0)
    non_psd_rho = (
        (neg_half, zero, zero, zero),
        (zero, half, zero, zero),
        (zero, zero, half, zero),
        (zero, zero, zero, half),
    )
    res2 = verify_entanglement_witness(non_psd_rho, cert.witness_w, 2, 2)
    assert not res2.is_ok and res2.code == RefusalCode.CERTIFICATE_MISMATCH

    # Mutation 3: Witness value Tr(W rho) >= 0 (fail-closed on non-negative value)
    w_identity = gmat_eye(4)
    res3 = verify_entanglement_witness(bell_phi_plus, w_identity, 2, 2)
    assert not res3.is_ok and res3.code == RefusalCode.CERTIFICATE_MISMATCH


def test_cptp_contractivity_incomplete_kraus_and_monotonicity():
    """Invariant: verify_cptp_contractivity rejects incomplete Kraus operators and confirms contraction."""
    # Dimension 2 states: |0><0| and |1><1|
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    half = GaussianRational.from_parts(Fraction(1, 2), 0)

    rho0 = ((one, zero), (zero, zero))
    rho1 = ((zero, zero), (zero, one))

    # Valid Kraus ops for bit-flip channel with p = 1/2:
    # K0 = sqrt(1/2) I, K1 = sqrt(1/2) X
    # In exact rational arithmetic, let's use exact projectors or swap:
    # Kraus: K0 = [[1/2, 0], [0, 1/2]], K1 = [[0, 1/2], [1/2, 0]]
    # K0^dag K0 + K1^dag K1 = 1/4 I + 1/4 I = 1/2 I != I (Incomplete!)
    incomplete_k = (
        ((half, zero), (zero, half)),
        ((zero, half), (half, zero)),
    )
    res_incomp = verify_cptp_contractivity(rho0, rho1, incomplete_k)
    assert not res_incomp.is_ok
    assert res_incomp.code == RefusalCode.INVALID_INPUT

    # Complete Kraus ops: Projectors P0 = [[1, 0], [0, 0]], P1 = [[0, 0], [0, 1]]
    # P0^dag P0 + P1^dag P1 = P0 + P1 = I
    proj_k = (
        ((one, zero), (zero, zero)),
        ((zero, zero), (zero, one)),
    )
    res_comp = verify_cptp_contractivity(rho0, rho1, proj_k)
    assert res_comp.is_ok
    rep = res_comp.value
    assert rep.contractive is True
    assert rep.output_dist <= rep.input_dist


def test_trace_norm_and_orthogonal_additivity_invariants():
    """Invariant: Schatten 1-norm is strictly additive on orthogonal operators."""
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)

    # Orthogonal projectors: P = diag(1, 0), Q = diag(0, 1)
    P = ((one, zero), (zero, zero))
    Q = ((zero, zero), (zero, one))

    rep_out = verify_orthogonal_additivity(P, Q)
    assert rep_out.is_ok
    rep = rep_out.value
    assert rep.orthogonal is True
    assert rep.additive_schatten1 is True
    assert rep.schatten2_additive is False  # Fails additivity for Schatten 2
    assert rep.schatten_inf_additive is False


def test_helstrom_bound_prior_out_of_bounds_refusal():
    """Invariant: compute_helstrom_bound rejects priors outside [0, 1]."""
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    rho = ((one, zero), (zero, zero))
    sigma = ((zero, zero), (zero, one))

    for bad_p in (Fraction(-1, 2), Fraction(3, 2), Fraction(2, 1)):
        out = compute_helstrom_bound(rho, sigma, p=bad_p)
        assert not out.is_ok
        assert out.code == RefusalCode.INVALID_INPUT


def test_born_rule_difference_and_readout_nonselection():
    """Invariant: Born difference respects trace distance bound and quartic readout differs."""
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    half = GaussianRational.from_parts(Fraction(1, 2), 0)

    rho = ((one, zero), (zero, zero))
    sigma = ((zero, zero), (zero, one))
    effect = ((half, zero), (zero, half))

    diff_out = evaluate_born_difference(rho, sigma, effect)
    assert diff_out.is_ok
    report = diff_out.value
    assert report.satisfies_bound is True

    # Readout nonselection on amplitudes (1, 2)
    amps = (GaussianRational.from_parts(1, 0), GaussianRational.from_parts(2, 0))
    non_out = verify_readout_nonselection(amps)
    assert non_out.is_ok
    witness = non_out.value
    assert witness.is_r2_unit is True
    assert witness.r4_differs is True


def test_trotter_m1_dimension_and_pair_normalization():
    """Invariant: evaluate_trotter_m1_dimension rejects negative m; pair normalization computes 2*||A||*||B||."""
    # Negative m raises refusal
    neg_out = evaluate_trotter_m1_dimension(-1)
    assert not neg_out.is_ok
    assert neg_out.code == RefusalCode.INVALID_INPUT

    # Valid m evaluates to 8 * m
    for m in (0, 1, 2, 5):
        out = evaluate_trotter_m1_dimension(m)
        assert out.is_ok
        assert out.value == 8 * m

    # Pair normalization
    norm_out = verify_trotter_pair_normalization(Fraction(3, 1), Fraction(4, 1))
    assert norm_out.is_ok
    assert norm_out.value == Fraction(24, 1)


def test_phase_pigeonhole_conflict_and_capacity_bounds():
    """Invariant: phase_pigeonhole_conflict detects collision when |phases| > bins."""
    # 3 distinct phases on unit circle: 1, -1, i
    p1 = GaussianRational.from_parts(1, 0)
    p2 = GaussianRational.from_parts(-1, 0)
    p3 = GaussianRational.from_parts(0, 1)

    # 3 phases with 2 bins must guarantee a collision
    conf_out = phase_pigeonhole_conflict((p1, p2, p3), bins=2)
    assert conf_out.is_ok
    conf = conf_out.value
    assert conf.n_phases == 3
    assert conf.bins == 2
    assert conf.conflict_indices[0] != conf.conflict_indices[1]

    # Fewer phases than bins returns NOT_RETAINED
    not_ret = phase_pigeonhole_conflict((p1, p2), bins=3)
    assert not not_ret.is_ok
    assert not_ret.code == RefusalCode.NOT_RETAINED


# ============================================================================
# Section 5: Difference Boundaries & 1024 Packet Census Hardening
# ============================================================================

def test_classify_all_1024_packets_census():
    """Invariant: 1024 packet census confirms exactly 16 distinction-retaining and 4 symmetric packets."""
    res = classify_all_1024_packets()
    assert res.is_ok
    census = res.value
    assert census.total_packets == 1024
    assert census.distinction_retaining_count == 16
    assert census.symmetric_count == 4


def test_retention_conditions_individual_condition_failures():
    """Invariant: evaluate_retention_conditions isolates C1, C2, C3, and C4 failures."""
    # Valid distinction-retaining packet
    valid_pkt = RetentionPacket(
        u=(0, 1),
        r_idle=(0, 1),
        r_act=(1, 0),
        readout=(0, 1),
        equiv=((1, 0), (0, 1)),
    )
    assert evaluate_retention_conditions(valid_pkt) == (True, True, True, True)

    # Broken C1: write separation fails (u(0) == u(1))
    bad_c1 = replace(valid_pkt, u=(0, 0))
    c1, c2, c3, c4 = evaluate_retention_conditions(bad_c1)
    assert c1 is False and c2 is True and c3 is True and c4 is True

    # Broken C2: idle step alters state
    bad_c2 = replace(valid_pkt, r_idle=(1, 0))
    c1, c2, c3, c4 = evaluate_retention_conditions(bad_c2)
    assert c1 is True and c2 is False and c3 is True and c4 is True

    # Broken C3: readout non-injective (O(0) == O(1))
    bad_c3 = replace(valid_pkt, readout=(1, 1))
    c1, c2, c3, c4 = evaluate_retention_conditions(bad_c3)
    assert c1 is True and c2 is True and c3 is False and c4 is True

    # Broken C4: non-identity equivalence matrix
    bad_c4 = replace(valid_pkt, equiv=((1, 1), (1, 1)))
    c1, c2, c3, c4 = evaluate_retention_conditions(bad_c4)
    assert c1 is True and c2 is True and c3 is True and c4 is False


def test_policy_adapter_infimum_reindex_iff():
    """Invariant: infimum_reindex_iff rejects empty costs and non-rationals."""
    # Empty costs rejected
    out_empty = infimum_reindex_iff(())
    assert not out_empty.is_ok
    assert out_empty.code == RefusalCode.INVALID_INPUT

    # Float rejected
    out_float = infimum_reindex_iff([1.0, 2.0])
    assert not out_float.is_ok
    assert out_float.code == RefusalCode.INVALID_INPUT

    # Valid costs return exact min
    out_valid = infimum_reindex_iff([Fraction(3, 2), Fraction(1, 4), Fraction(5, 4)])
    assert out_valid.is_ok
    assert out_valid.value == Fraction(1, 4)


def test_adapter_completeness_unique_factorization():
    """Invariant: unique_factorization_iff correctly evaluates image cardinality."""
    domain = (0, 1, 2, 3)
    codomain_fn = lambda x: x % 2
    res = unique_factorization_iff(domain, codomain_fn)
    assert res.is_ok
    assert res.value == 2


def test_ch18_classical_instrument_signed_cancellation_mutation():
    """Invariant: verify_classical_instrument rejects negative branch entries even when branch sum is stochastic."""
    from wdp.chapters.ch18_quantum_audit import (
        signed_cancellation_fixture_rejected,
        verify_classical_instrument,
    )

    # Signed cancellation fixture: T_false = 2*I, T_true = -I (sum = I is column-stochastic)
    t_false = ((Fraction(2, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(2, 1)))
    t_true = ((Fraction(-1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(-1, 1)))
    out = verify_classical_instrument(t_false, t_true)
    assert not out.is_ok
    assert out.code == RefusalCode.CERTIFICATE_MISMATCH
    assert "Negative entry in step_true" in out.message

    # Negative entry in step_false also rejected
    out_false_neg = verify_classical_instrument(t_true, t_false)
    assert not out_false_neg.is_ok
    assert out_false_neg.code == RefusalCode.CERTIFICATE_MISMATCH
    assert "Negative entry in step_false" in out_false_neg.message

    # Non-stochastic sum rejected
    out_non_stoch = verify_classical_instrument(t_false, t_false)
    assert not out_non_stoch.is_ok
    assert out_non_stoch.code == RefusalCode.CERTIFICATE_MISMATCH
    assert "not column-stochastic" in out_non_stoch.message

    report = signed_cancellation_fixture_rejected()
    assert report["sum_is_stochastic"] is True
    assert report["instrument_rejected"] is True

