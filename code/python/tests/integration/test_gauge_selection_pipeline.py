"""Integration tests for gauge selection pipeline (Axioms H1-H5, SO(k), Helstrom)."""

from fractions import Fraction
import pytest

from gauge_selection.gs000_coord_additivity import check_coord_additivity_axioms, l1_norm
from gauge_selection.gs002_so_k import so_k_cycle_obstruction_norm
from gauge_selection.gs003_observer_geometries import (
    helstrom_trace_distance_qubit,
    triangle_separation_benchmark,
)


def test_gauge_selection_pipeline() -> None:
    # 1. GS-000: Axiom evaluation selects L1
    axioms = check_coord_additivity_axioms(l1_norm, dim=4)
    assert all(axioms.values())

    # 2. GS-002: SO(k) symmetry on cycles
    edges = [[1, 2], [2, -1], [-1, 1]]
    weights = [2, 1, 2]
    # sum = (2, 2), ||sum||^2 = 8, min_w = 1 -> Phi^2 = 8
    val = so_k_cycle_obstruction_norm(edges, weights)
    assert val == Fraction(8)

    # 3. GS-003: Benchmark separation
    p1, p2_sq = triangle_separation_benchmark()
    assert p1 == 2
    assert p2_sq == 2

    # 4. Helstrom trace selection
    d_tr = helstrom_trace_distance_qubit([Fraction(3, 4), Fraction(1, 4)], [Fraction(1, 4), Fraction(3, 4)])
    # 1/2 * (|3/4 - 1/4| + |1/4 - 3/4|) = 1/2 * (1/2 + 1/2) = 1/2
    assert d_tr == Fraction(1, 2)
