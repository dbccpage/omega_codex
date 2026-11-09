"""Mutation and adversarial tests for the gauge_selection package (GS-000..003).

Enforces mathematical invariants, negative controls, float/bool firewalls,
and fail-closed rejection across coordinate additivity, M-compatibility,
SO(k) cycle rigidity, and observer geometries.

AuthorityEffect: None; not PROVED; exact rational mechanization.
"""

from fractions import Fraction
from typing import Sequence
import pytest

from gauge_selection.gs000_coord_additivity import (
    check_coord_additivity_axioms,
    l1_norm,
    weighted_l1_norm,
)
from gauge_selection.gs001_m_compatible import is_m_compatible, order_reversal_check
from gauge_selection.gs002_so_k import mixed_l2_l1_norm, so_k_cycle_obstruction_norm
from gauge_selection.gs003_observer_geometries import (
    helstrom_trace_distance_qubit,
    triangle_separation_benchmark,
)
from po.core import require_fraction


# ==============================================================================
# GS-000: Coordinate Additivity & L1 Selection Mutations (TFQ-0602)
# ==============================================================================

def test_gs000_mutation_quadratic_norm_fails_homogeneity_h4() -> None:
    """Quadratic gauge sum(x_i^2) violates degree-1 positive homogeneity H4."""
    def quadratic_gauge(vec: Sequence[object]) -> Fraction:
        return sum(require_fraction(x) * require_fraction(x) for x in vec)

    axioms = check_coord_additivity_axioms(quadratic_gauge, dim=3)
    assert axioms["H4_homogeneity"] is False
    assert axioms["H5_positivity"] is True


def test_gs000_mutation_linf_norm_fails_disjoint_additivity_h1() -> None:
    """Chebyshev / L-infinity norm max|x_i| violates disjoint additivity H1."""
    def linf_gauge(vec: Sequence[object]) -> Fraction:
        return max(abs(require_fraction(x)) for x in vec)

    axioms = check_coord_additivity_axioms(linf_gauge, dim=3)
    assert axioms["H1_disjoint_additivity"] is False
    assert axioms["H4_homogeneity"] is True


def test_gs000_mutation_cross_edge_coupling_fails_disjoint_additivity_h1() -> None:
    """Non-local cross-edge coupling sum|x_i| + sum|x_i x_j| fails disjoint additivity H1."""
    def coupled_gauge(vec: Sequence[object]) -> Fraction:
        qvec = [require_fraction(x) for x in vec]
        l1 = sum(abs(x) for x in qvec)
        cross = sum(abs(qvec[i] * qvec[j]) for i in range(len(qvec)) for j in range(i + 1, len(qvec)))
        return l1 + cross

    axioms = check_coord_additivity_axioms(coupled_gauge, dim=3)
    assert axioms["H1_disjoint_additivity"] is False


def test_gs000_mutation_asymmetric_weights_fail_permutation_symmetry_h2() -> None:
    """Non-uniform weighted L1 norm fails permutation symmetry H2."""
    def asymmetric_gauge(vec: Sequence[object]) -> Fraction:
        weights = [Fraction(1), Fraction(2), Fraction(3)]
        return weighted_l1_norm(vec, weights)

    axioms = check_coord_additivity_axioms(asymmetric_gauge, dim=3)
    assert axioms["H2_permutation_symmetry"] is False
    assert axioms["H1_disjoint_additivity"] is True


def test_gs000_mutation_signed_norm_fails_positivity_h5() -> None:
    """Indefinite signed form |x_0| - |x_1| fails positivity H5."""
    def signed_gauge(vec: Sequence[object]) -> Fraction:
        qvec = [require_fraction(x) for x in vec]
        return abs(qvec[0]) - abs(qvec[1])

    axioms = check_coord_additivity_axioms(signed_gauge, dim=3)
    assert axioms["H5_positivity"] is False


def test_gs000_mutation_dimension_boolean_rejection() -> None:
    """Boolean dimension input dim=True must be rejected fail-closed."""
    with pytest.raises(TypeError, match="Boolean rejected"):
        check_coord_additivity_axioms(l1_norm, dim=True)


def test_gs000_mutation_weighted_l1_dimension_mismatch() -> None:
    """Length mismatch between vector and weights raises ValueError."""
    with pytest.raises(ValueError, match="Vector and weights length mismatch"):
        weighted_l1_norm([1, 2, 3], [1, 2])


def test_gs000_mutation_weighted_l1_float_rejection() -> None:
    """Float injection in weighted_l1_norm raises TypeError."""
    with pytest.raises(TypeError, match="Float rejected"):
        weighted_l1_norm([1.0, 2], [1, 1])


# ==============================================================================
# GS-001: M-Compatible Gauge Classification Mutations (TFQ-0603)
# ==============================================================================

def test_gs001_mutation_asymmetric_weight_perturbed_transitive_fails() -> None:
    """Perturbing uniform weights on transitive cyclic generator breaks M-compatibility."""
    # 3-cycle permutation generator
    p3 = (
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
    )
    uniform_weights = (Fraction(1), Fraction(1), Fraction(1))
    assert is_m_compatible({p3}, uniform_weights) is True

    # Mutate to asymmetric weight profile
    perturbed_weights = (Fraction(1), Fraction(1), Fraction(4, 3))
    assert is_m_compatible({p3}, perturbed_weights) is False


def test_gs001_mutation_dilation_generator_fails() -> None:
    """Non-isometric coordinate dilation generator breaks M-compatibility."""
    dilation = (
        (Fraction(2), Fraction(0)),
        (Fraction(0), Fraction(1)),
    )
    assert is_m_compatible({dilation}, (Fraction(1), Fraction(1))) is False


def test_gs001_mutation_shear_generator_fails() -> None:
    """Coordinate shear matrix breaks column isometry condition."""
    shear = (
        (Fraction(1), Fraction(1)),
        (Fraction(0), Fraction(1)),
    )
    assert is_m_compatible({shear}, (Fraction(1), Fraction(1))) is False


def test_gs001_mutation_order_reversal_not_subset_rejected() -> None:
    """order_reversal_check raises ValueError if M1 is not a subset of M2."""
    perm = ((Fraction(0), Fraction(1)), (Fraction(1), Fraction(0)))
    sign_flip = ((Fraction(-1), Fraction(0)), (Fraction(0), Fraction(1)))
    m1 = {perm}
    m2 = {sign_flip}
    candidates = {(Fraction(1), Fraction(1))}

    with pytest.raises(ValueError, match="m1 must be a subset of m2"):
        order_reversal_check(m1, m2, candidates)


def test_gs001_mutation_symmetry_expansion_strictly_contracts_candidates() -> None:
    """Enlarging symmetry group strictly contracts the set of compatible gauges."""
    perm = ((Fraction(0), Fraction(1)), (Fraction(1), Fraction(0)))
    m_empty: set = set()
    m_perm = {perm}

    candidates = {
        (Fraction(1), Fraction(1)),
        (Fraction(1), Fraction(2)),
        (Fraction(3), Fraction(1)),
    }
    assert order_reversal_check(m_empty, m_perm, candidates) is True

    # Compatible with M_empty is all 3 candidates; compatible with M_perm is only (1, 1)
    g_empty = {w for w in candidates if is_m_compatible(m_empty, w)}
    g_perm = {w for w in candidates if is_m_compatible(m_perm, w)}
    assert len(g_empty) == 3
    assert len(g_perm) == 1


def test_gs001_mutation_float_generator_rejection() -> None:
    """Float injection in symmetry generators must raise TypeError."""
    with pytest.raises(TypeError, match="Float rejected"):
        is_m_compatible({((1.0, 0.0), (0.0, 1.0))}, (Fraction(1), Fraction(1)))


def test_gs001_mutation_float_weights_rejection() -> None:
    """Float injection in gauge weights must raise TypeError."""
    with pytest.raises(TypeError, match="Float rejected"):
        is_m_compatible({((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))}, (1.0, 1.0))


def test_gs001_mutation_boolean_candidate_rejection() -> None:
    """Boolean injection in candidate weights must raise TypeError."""
    perm = ((Fraction(0), Fraction(1)), (Fraction(1), Fraction(0)))
    with pytest.raises(TypeError, match="Boolean rejected"):
        order_reversal_check(set(), {perm}, {(True, False)})


# ==============================================================================
# GS-002: SO(k)-Invariant Gauge Rigidity & Cycle Closed Forms (TFQ-0604)
# ==============================================================================

def test_gs002_mutation_so2_exact_pythagorean_rotational_invariance() -> None:
    """Cycle obstruction norm is strictly invariant under exact rational SO(2) rotation."""
    # Pythagorean rotation matrix (3/5, -4/5; 4/5, 3/5) in SO(2)
    cos_th = Fraction(3, 5)
    sin_th = Fraction(4, 5)

    edges = [
        [Fraction(1), Fraction(2)],
        [Fraction(3), Fraction(-1)],
        [Fraction(-2), Fraction(4)],
    ]
    weights = [Fraction(2), Fraction(1), Fraction(3)]

    norm_orig = so_k_cycle_obstruction_norm(edges, weights)

    # Rotate all edge vectors by R
    edges_rotated = [
        [cos_th * v[0] - sin_th * v[1], sin_th * v[0] + cos_th * v[1]]
        for v in edges
    ]
    norm_rot = so_k_cycle_obstruction_norm(edges_rotated, weights)
    assert norm_rot == norm_orig


def test_gs002_mutation_shear_falsifies_so_k_invariance() -> None:
    """Non-isometric shear matrix alters cycle obstruction, falsifying SO(k) invariance."""
    edges = [
        [Fraction(1), Fraction(2)],
        [Fraction(2), Fraction(-1)],
    ]
    weights = [Fraction(1), Fraction(1)]
    norm_orig = so_k_cycle_obstruction_norm(edges, weights)

    # Apply shear (x + y, y)
    edges_sheared = [[v[0] + v[1], v[1]] for v in edges]
    norm_sheared = so_k_cycle_obstruction_norm(edges_sheared, weights)
    assert norm_sheared != norm_orig


def test_gs002_mutation_anisotropic_dilation_falsifies_so_k_invariance() -> None:
    """Anisotropic scaling (2x, y) alters obstruction norm squared."""
    edges = [
        [Fraction(1), Fraction(1)],
        [Fraction(2), Fraction(2)],
    ]
    weights = [Fraction(1), Fraction(1)]
    norm_orig = so_k_cycle_obstruction_norm(edges, weights)

    edges_scaled = [[Fraction(2) * v[0], v[1]] for v in edges]
    norm_scaled = so_k_cycle_obstruction_norm(edges_scaled, weights)
    assert norm_scaled != norm_orig


def test_gs002_mutation_cycle_direction_reversal_invariance() -> None:
    """Cycle direction reversal v_e -> -v_e preserves squared obstruction norm."""
    edges = [
        [Fraction(2), Fraction(-1)],
        [Fraction(1), Fraction(3)],
    ]
    weights = [Fraction(2), Fraction(1)]
    norm_orig = so_k_cycle_obstruction_norm(edges, weights)

    edges_reversed = [[-v[0], -v[1]] for v in edges]
    norm_rev = so_k_cycle_obstruction_norm(edges_reversed, weights)
    assert norm_rev == norm_orig


def test_gs002_mutation_closed_stalk_loop_collapses_to_zero() -> None:
    """When cycle edge vectors sum to zero in stalk space, Phi^2 is identically zero."""
    edges_closed = [
        [Fraction(2), Fraction(3)],
        [Fraction(-1), Fraction(-1)],
        [Fraction(-1), Fraction(-2)],
    ]
    weights = [Fraction(3), Fraction(2), Fraction(4)]
    assert so_k_cycle_obstruction_norm(edges_closed, weights) == Fraction(0)

    # Perturbing any vector breaks the closed loop and yields positive obstruction
    edges_perturbed = [
        [Fraction(2) + Fraction(1, 10), Fraction(3)],
        [Fraction(-1), Fraction(-1)],
        [Fraction(-1), Fraction(-2)],
    ]
    assert so_k_cycle_obstruction_norm(edges_perturbed, weights) > Fraction(0)


def test_gs002_mutation_quadratic_weight_scaling_kill() -> None:
    """Scaling weights by lambda scales Phi^2 by lambda^2."""
    edges = [[Fraction(1), Fraction(1)]]
    weights = [Fraction(2)]
    val_base = so_k_cycle_obstruction_norm(edges, weights)

    # Scale weights by 3 -> val must scale by 9
    val_scaled = so_k_cycle_obstruction_norm(edges, [Fraction(6)])
    assert val_scaled == Fraction(9) * val_base


def test_gs002_mutation_stalk_dimension_mismatch_rejected() -> None:
    """Cycle edge vectors with unequal dimension k raise ValueError."""
    with pytest.raises(ValueError, match="identical dimension k"):
        so_k_cycle_obstruction_norm([[1, 2], [1, 2, 3]], [1, 1])


def test_gs002_mutation_mixed_l2_l1_length_mismatch_rejected() -> None:
    """Edge vector count mismatching weights count in mixed_l2_l1_norm raises ValueError."""
    with pytest.raises(ValueError, match="Edge count does not match weights count"):
        mixed_l2_l1_norm([[1, 2]], [1, 2])


def test_gs002_mutation_float_and_bool_injections_rejected() -> None:
    """Float and boolean injections in so_k_cycle_obstruction_norm raise TypeError."""
    with pytest.raises(TypeError, match="Float rejected"):
        so_k_cycle_obstruction_norm([[1.0, 2], [3, 4]], [1, 1])
    with pytest.raises(TypeError, match="Boolean rejected"):
        so_k_cycle_obstruction_norm([[True, 2], [3, 4]], [1, 1])
    with pytest.raises(TypeError, match="Float rejected"):
        so_k_cycle_obstruction_norm([[1, 2], [3, 4]], [1.0, 1])
    with pytest.raises(TypeError, match="Boolean rejected"):
        so_k_cycle_obstruction_norm([[1, 2], [3, 4]], [True, 1])


# ==============================================================================
# GS-003: Observer Geometries, Triangle Benchmark & Helstrom (TFQ-0605)
# ==============================================================================

def test_gs003_mutation_triangle_l1_vs_l2_metric_separation_positive_gap() -> None:
    """Under L1 vs L2 coordinate gauges, unfilled triangle K3 produces distinct obstruction."""
    phi_1_1, phi_2_1_sq = triangle_separation_benchmark()
    # L1 quotient obstruction: 2
    assert phi_1_1 == Fraction(2)
    # L2 quotient obstruction squared: 2 (so phi_2_1 = sqrt(2))
    assert phi_2_1_sq == Fraction(2)
    # Separation gap: phi_1_1^2 - phi_2_1_sq = 4 - 2 = 2 > 0
    separation_gap = (phi_1_1 * phi_1_1) - phi_2_1_sq
    assert separation_gap == Fraction(2)


def test_gs003_mutation_helstrom_orthogonal_state_maximal_distinguishability() -> None:
    """Orthogonal pure qubit states achieve maximal Helstrom trace distance of 1."""
    rho0 = [Fraction(1), Fraction(0)]
    rho1 = [Fraction(0), Fraction(1)]
    d_tr = helstrom_trace_distance_qubit(rho0, rho1)
    assert d_tr == Fraction(1)


def test_gs003_mutation_helstrom_metric_axioms_hold() -> None:
    """Helstrom trace distance satisfies non-negativity,纠indiscernibles, symmetry, and triangle inequality."""
    rho0 = [Fraction(1), Fraction(0)]
    rho1 = [Fraction(1, 2), Fraction(1, 2)]
    rho2 = [Fraction(0), Fraction(1)]

    # 1. Non-negativity & Identity of Indiscernibles
    assert helstrom_trace_distance_qubit(rho0, rho0) == Fraction(0)
    assert helstrom_trace_distance_qubit(rho0, rho1) > Fraction(0)

    # 2. Symmetry
    assert helstrom_trace_distance_qubit(rho0, rho1) == helstrom_trace_distance_qubit(rho1, rho0)

    # 3. Triangle inequality: D(rho0, rho2) <= D(rho0, rho1) + D(rho1, rho2)
    d02 = helstrom_trace_distance_qubit(rho0, rho2)
    d01 = helstrom_trace_distance_qubit(rho0, rho1)
    d12 = helstrom_trace_distance_qubit(rho1, rho2)
    assert d02 <= d01 + d12
    assert d02 == Fraction(1)
    assert d01 == Fraction(1, 2)
    assert d12 == Fraction(1, 2)


def test_gs003_mutation_helstrom_non_unit_trace_rejected() -> None:
    """Density matrices with trace != 1 raise ValueError fail-closed."""
    with pytest.raises(ValueError, match="Density matrices must have unit trace"):
        helstrom_trace_distance_qubit([Fraction(1, 2), Fraction(2, 3)], [Fraction(1), Fraction(0)])


def test_gs003_mutation_helstrom_dimension_mismatch_rejected() -> None:
    """Non-qubit density vectors raise ValueError."""
    with pytest.raises(ValueError, match="Qubit states must have 2 diagonal entries"):
        helstrom_trace_distance_qubit([Fraction(1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(1), Fraction(0)])


def test_gs003_mutation_helstrom_float_and_bool_injections_rejected() -> None:
    """Float and boolean inputs in helstrom_trace_distance_qubit raise TypeError."""
    with pytest.raises(TypeError, match="Float rejected"):
        helstrom_trace_distance_qubit([1.0, 0.0], [0, 1])
    with pytest.raises(TypeError, match="Boolean rejected"):
        helstrom_trace_distance_qubit([True, False], [0, 1])
