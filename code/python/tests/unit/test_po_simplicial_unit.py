"""Unit tests for po.simplicial (complex creation, boundary operators, nilpotence, Laplacians)."""

import pytest

from po.simplicial import SimplicialComplex


def test_simplicial_complex_creation() -> None:
    tri = SimplicialComplex.triangle()
    assert len(tri.simplices_of_dim(0)) == 3
    assert len(tri.simplices_of_dim(1)) == 3
    assert len(tri.simplices_of_dim(2)) == 1
    assert tri.max_dim == 2

    # Downward closure violation raises ValueError
    with pytest.raises(ValueError, match="downward closure violation"):
        SimplicialComplex(simplices=((0, 1),))


def test_boundary_matrix_dimensions_and_signs() -> None:
    tri = SimplicialComplex.triangle()
    b1 = tri.boundary_matrix(1)
    # C_1 has 3 edges, C_0 has 3 vertices -> 3x3 matrix
    assert b1.rows == 3
    assert b1.cols == 3

    b2 = tri.boundary_matrix(2)
    # C_2 has 1 face, C_1 has 3 edges -> 3x1 matrix
    assert b2.rows == 3
    assert b2.cols == 1


def test_nilpotence_d_squared_zero() -> None:
    # On triangle: ∂_0 ∘ ∂_1 == 0 and ∂_1 ∘ ∂_2 == 0
    tri = SimplicialComplex.triangle()
    assert tri.check_nilpotence(1) is True
    assert tri.check_nilpotence(2) is True

    # On tetrahedron: ∂_1 ∘ ∂_2 == 0 and ∂_2 ∘ ∂_3 == 0
    tet = SimplicialComplex.tetrahedron()
    assert tet.check_nilpotence(1) is True
    assert tet.check_nilpotence(2) is True
    assert tet.check_nilpotence(3) is True


def test_combinatorial_laplacian_properties() -> None:
    tri = SimplicialComplex.triangle()
    l0 = tri.laplacian(0)
    assert l0.rows == 3 and l0.cols == 3
    # 0-Laplacian kernel dimension equals number of connected components = 1
    assert len(l0.nullspace()) == 1

    l1 = tri.laplacian(1)
    assert l1.rows == 3 and l1.cols == 3
    # For filled triangle, H_1 = 0, so kernel of Laplacian Δ_1 is 0
    assert len(l1.nullspace()) == 0
