"""End-to-end tests for relational spacetime curvature and holonomy."""

from fractions import Fraction
import pytest

from po.relational_spacetime import RelationalSpacetimeComplex
from po.simplicial import SimplicialComplex


def test_relational_spacetime_curvature() -> None:
    # 3D tetrahedron complex
    tet = SimplicialComplex.tetrahedron()
    rel = RelationalSpacetimeComplex(tet)

    # 6 edges are codimension-2 bones
    bones = rel.codimension_2_bones()
    assert len(bones) == 6

    # For bone (0, 1), find incident 3-simplices (tetrahedron (0, 1, 2, 3))
    incident = rel.bone_incident_simplices((0, 1))
    assert (0, 1, 2, 3) in incident

    # Deficit angle computation around bone
    angles = {(0, 1, 2, 3): Fraction(1, 2)}
    deficit = rel.evaluate_deficit_holonomy((0, 1), angles, total_cycle=Fraction(2))
    assert deficit == Fraction(3, 2)
