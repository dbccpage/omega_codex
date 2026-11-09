"""Unit tests for wdp.cochains: simplicial coboundaries, divergence, nilpotence, and cycle rank."""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.cochains import (
    check_nilpotence_d1_d0,
    check_nilpotence_d2_d1,
    complete_graph_cycle_rank,
    complete_graph_edges,
    d0_adjoint,
    d0_matrix,
    d1_matrix,
    d1_operator_norm_1to1,
    d2_matrix,
)


def test_d0_matrix_structure(triangle_complex):
    d0 = d0_matrix(triangle_complex)
    assert len(d0) == 3  # 3 edges
    assert len(d0[0]) == 3  # 3 vertices

    # Edge (0, 1): head 1 is +1, tail 0 is -1, 2 is 0
    assert d0[0] == (Fraction(-1, 1), Fraction(1, 1), Fraction(0, 1))
    # Edge (1, 2): tail 1 is -1, head 2 is +1
    assert d0[1] == (Fraction(0, 1), Fraction(-1, 1), Fraction(1, 1))
    # Edge (0, 2): tail 0 is -1, head 2 is +1
    assert d0[2] == (Fraction(-1, 1), Fraction(0, 1), Fraction(1, 1))


def test_d1_matrix_and_nilpotence(triangle_complex, square_complex):
    d1_tri = d1_matrix(triangle_complex)
    assert len(d1_tri) == 1  # 1 face
    assert len(d1_tri[0]) == 3  # 3 edges

    # Face (0, 1, 2): + (1, 2) - (0, 2) + (0, 1)
    # Edge order: (0, 1), (1, 2), (0, 2)
    # Coefficients: (0, 1) is +1, (1, 2) is +1, (0, 2) is -1
    assert d1_tri[0] == (Fraction(1, 1), Fraction(1, 1), Fraction(-1, 1))

    # Nilpotence d1 o d0 = 0
    assert check_nilpotence_d1_d0(triangle_complex) is True
    assert check_nilpotence_d1_d0(square_complex) is True


def test_d2_matrix_and_nilpotence(tetrahedron_complex):
    d2 = d2_matrix(tetrahedron_complex)
    assert len(d2) == 1  # 1 tetrahedron
    assert len(d2[0]) == 4  # 4 faces

    # Nilpotence d2 o d1 = 0 on tetrahedron
    assert check_nilpotence_d2_d1(tetrahedron_complex) is True


def test_d0_adjoint_divergence_conservation(triangle_complex, tetrahedron_complex):
    # Triangle divergence on arbitrary flow
    flow_tri = (Fraction(3, 1), Fraction(-5, 2), Fraction(7, 4))
    div_tri = d0_adjoint(triangle_complex, flow_tri)
    assert len(div_tri) == len(triangle_complex.vertices)
    # Net divergence must sum to 0
    assert sum(div_tri) == Fraction(0, 1)

    # Tetrahedron divergence
    flow_tet = [Fraction(i, 3) for i in range(len(tetrahedron_complex.edges))]
    div_tet = d0_adjoint(tetrahedron_complex, flow_tet)
    assert sum(div_tet) == Fraction(0, 1)


def test_d1_operator_norm_1to1(triangle_complex):
    opnorm = d1_operator_norm_1to1(triangle_complex)
    assert opnorm == Fraction(1, 1)


def test_complete_graph_combinatorics():
    # K2: 1 edge, cycle rank 0
    assert complete_graph_edges(2) == 1
    assert complete_graph_cycle_rank(2) == 0

    # K3: 3 edges, cycle rank 1
    assert complete_graph_edges(3) == 3
    assert complete_graph_cycle_rank(3) == 1

    # K4: 6 edges, cycle rank 3
    assert complete_graph_edges(4) == 6
    assert complete_graph_cycle_rank(4) == 3

    # K5: 10 edges, cycle rank 6
    assert complete_graph_edges(5) == 10
    assert complete_graph_cycle_rank(5) == 6
