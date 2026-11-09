"""Unit tests for HigherCellOperatorSpace."""

from fractions import Fraction
import pytest

from po.core import RationalMatrix
from po.higher_cell import HigherCellOperatorSpace


def test_higher_cell_single_site_k1() -> None:
    # 1-site simplex has 0 normal space
    space = HigherCellOperatorSpace(k=1, site_dims=(4,))
    assert space.k == 1
    assert space.tangent_dim == 4
    assert space.normal_dim == 0
    assert space.total_dim == 4

    p = space.tangent_projector()
    q = space.normal_projector()
    assert p.data == RationalMatrix.identity(4).data
    assert q.data == RationalMatrix.zeros(4, 4).data

    v = [Fraction(1), Fraction(2), Fraction(3), Fraction(4)]
    assert space.project_tangent(v) == tuple(v)
    assert space.project_normal(v) == tuple(Fraction(0) for _ in range(4))
    assert space.is_1_local_annihilated(0, v) is True


def test_higher_cell_custom_pair_dims() -> None:
    # 3-site simplex with custom pair dimensions
    custom_pairs = {(0, 1): 2, (0, 2): 3, (1, 2): 1}
    space = HigherCellOperatorSpace(k=3, site_dims=(2, 2, 2), pair_dims=custom_pairs)
    assert space.tangent_dim == 6
    assert space.normal_dim == 6  # 2 + 3 + 1
    assert space.total_dim == 12

    assert space.pair_dim(0, 1) == 2
    assert space.pair_dim(0, 2) == 3
    assert space.pair_dim(1, 2) == 1


def test_higher_cell_validation_errors() -> None:
    # Invalid simplex size
    with pytest.raises(ValueError, match="at least 1 site"):
        HigherCellOperatorSpace(k=0, site_dims=())

    # Count mismatch
    with pytest.raises(ValueError, match="count"):
        HigherCellOperatorSpace(k=2, site_dims=(2,))

    # Invalid site dimension
    with pytest.raises(ValueError, match="Site dimension must be >= 1"):
        HigherCellOperatorSpace(k=2, site_dims=(2, 0))

    # Invalid pair indices
    with pytest.raises(ValueError, match="Invalid pair indices"):
        HigherCellOperatorSpace(k=2, site_dims=(2, 2), pair_dims={(0, 2): 1})

    # Out of bounds site offset
    space = HigherCellOperatorSpace(k=2, site_dims=(2, 3))
    with pytest.raises(ValueError, match="Site 2 out of bounds"):
        space.site_offset(2)

    # Out of bounds pair offset
    with pytest.raises(ValueError, match="Pair.*out of bounds"):
        space.pair_offset(1, 0)

    # Vector length mismatch
    with pytest.raises(ValueError, match="Vector length"):
        space.project_tangent([Fraction(1)])
