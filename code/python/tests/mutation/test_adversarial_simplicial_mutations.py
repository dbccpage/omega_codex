"""Mutation / adversarial tests asserting fail-closed rejection of corrupted simplices."""

import pytest

from po.simplicial import SimplicialComplex


def test_adversarial_simplicial_mutations() -> None:
    # 1. Reject duplicate vertices in simplex
    with pytest.raises(ValueError, match="strictly sorted without duplicate"):
        SimplicialComplex(simplices=((0, 1, 1),))

    # 2. Reject unsorted simplex vertices
    with pytest.raises(ValueError, match="strictly sorted without duplicate"):
        SimplicialComplex(simplices=((1, 0),))

    # 3. Reject empty simplex
    with pytest.raises(ValueError, match="Empty simplex"):
        SimplicialComplex(simplices=((),))

    # 4. Reject missing boundary face
    with pytest.raises(ValueError, match="downward closure violation"):
        SimplicialComplex(simplices=((0, 1, 2), (0, 1), (0, 2)))  # missing (1, 2)
