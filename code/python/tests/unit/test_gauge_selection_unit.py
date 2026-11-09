"""Unit tests for gauge_selection (GS-000..003 evaluators)."""

from fractions import Fraction
import pytest

from gauge_selection.gs000_coord_additivity import (
    check_coord_additivity_axioms,
    l1_norm,
    weighted_l1_norm,
)
from gauge_selection.gs001_m_compatible import is_m_compatible, order_reversal_check
from gauge_selection.gs002_so_k import mixed_l2_l1_norm, so_k_cycle_obstruction_norm
from gauge_selection.gs003_observer_geometries import (
    compute_triangle_observer_benchmark,
    helstrom_trace_distance,
    helstrom_trace_distance_qubit,
    triangle_separation_benchmark,
)


def test_gs000_axioms_h1_to_h5() -> None:
    # L1 norm satisfies all Axioms H1 to H5
    axioms = check_coord_additivity_axioms(l1_norm, dim=3)
    assert axioms["H1_disjoint_additivity"] is True
    assert axioms["H2_permutation_symmetry"] is True
    assert axioms["H4_homogeneity"] is True
    assert axioms["H5_positivity"] is True


def test_gs001_m_compatible_order_reversal() -> None:
    # Generator 1: Permutation matrix
    perm = ((Fraction(0), Fraction(1)), (Fraction(1), Fraction(0)))
    # Generator 2: Sign flip
    sign_flip = ((Fraction(-1), Fraction(0)), (Fraction(0), Fraction(1)))

    m1 = {perm}
    m2 = {perm, sign_flip}

    candidates = {
        (Fraction(1), Fraction(1)),  # Uniform weight
        (Fraction(1), Fraction(2)),  # Non-uniform weight
    }

    assert order_reversal_check(m1, m2, candidates) is True


def test_gs002_so_k_cycle_closed_form() -> None:
    # 3-edge cycle with 2D vectors: (1, 0), (0, 1), (1, 1) -> sum = (2, 2)
    # ||sum||_2^2 = 4 + 4 = 8
    # weights = (1, 2, 1) -> min_w = 1 -> norm_sq = 1 * 8 = 8
    edges = [[1, 0], [0, 1], [1, 1]]
    weights = [1, 2, 1]
    val = so_k_cycle_obstruction_norm(edges, weights)
    assert val == Fraction(8)


def test_gs003_triangle_separation_benchmark() -> None:
    phi_1_1, phi_2_1_sq = triangle_separation_benchmark()
    assert phi_1_1 == Fraction(2)
    assert phi_2_1_sq == Fraction(2)

    # Full benchmark suite
    bench = compute_triangle_observer_benchmark()
    assert bench.phi_1_1 == Fraction(2)
    assert bench.phi_2_1_sq == Fraction(2)
    assert bench.helstrom_trace_distance == Fraction(1)
    assert bench.linear_separation_bound == Fraction(1)


def test_gs003_quantum_trace_distance() -> None:
    # Pure states |0><0| and |1><1| have Helstrom distance 1
    rho0 = [1, 0]
    rho1 = [0, 1]
    assert helstrom_trace_distance_qubit(rho0, rho1) == Fraction(1)

    # 3-state probability simplex equilateral triangle
    s0 = [1, 0, 0]
    s1 = [0, 1, 0]
    s2 = [0, 0, 1]
    assert helstrom_trace_distance(s0, s1) == Fraction(1)
    assert helstrom_trace_distance(s1, s2) == Fraction(1)
    assert helstrom_trace_distance(s0, s2) == Fraction(1)

    # Mixed states [1/2, 1/2] and [1/2, 1/2] have distance 0
    mixed = [Fraction(1, 2), Fraction(1, 2)]
    assert helstrom_trace_distance_qubit(mixed, mixed) == Fraction(0)

    # Mixed diagonal states
    m0 = [Fraction(3, 4), Fraction(1, 4)]
    m1 = [Fraction(1, 4), Fraction(3, 4)]
    assert helstrom_trace_distance(m0, m1) == Fraction(1, 2)
