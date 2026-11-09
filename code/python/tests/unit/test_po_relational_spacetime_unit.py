"""Unit tests for po.relational_spacetime (bones, deficit angles, projection friction)."""

from fractions import Fraction
import pytest

from po.relational_spacetime import (
    Quat,
    RelationalSpacetimeComplex,
    commutator_loop,
    verify_regge_bianchi_operator_identity,
    verify_su2_plaquette_curvature,
)
from po.simplicial import SimplicialComplex


def test_codimension2_bones() -> None:
    # 2D triangle: max_dim = 2, bone_dim = 0 (vertices)
    tri = SimplicialComplex.triangle()
    rel = RelationalSpacetimeComplex(tri)
    bones = rel.codimension_2_bones()
    assert len(bones) == 3
    assert (0,) in bones

    # 3D tetrahedron: max_dim = 3, bone_dim = 1 (edges)
    tet = SimplicialComplex.tetrahedron()
    rel_tet = RelationalSpacetimeComplex(tet)
    tet_bones = rel_tet.codimension_2_bones()
    assert len(tet_bones) == 6
    assert (0, 1) in tet_bones


def test_regge_deficit_angle() -> None:
    tri = SimplicialComplex.triangle()
    rel = RelationalSpacetimeComplex(tri)
    bone = (0,)
    # If the incident 2-simplex has angle 2/3 (pi/3 scaled), deficit = 2 - 2/3 = 4/3
    angles = {(0, 1, 2): Fraction(2, 3)}
    deficit = rel.evaluate_deficit_holonomy(bone, angles, total_cycle=Fraction(2))
    assert deficit == Fraction(4, 3)


def test_projection_friction() -> None:
    unfilled = SimplicialComplex.unfilled_triangle()
    rel = RelationalSpacetimeComplex(unfilled)
    # Obstruction cochain (1, 1, -1) has positive friction Phi_1 > 0
    outcome = rel.projection_friction([1, 1, -1])
    assert outcome.is_ok
    assert outcome.value > 0


def test_projection_friction_exact_coboundary_zero() -> None:
    """Exact coboundaries have projection friction Accepted(0)."""
    unfilled = SimplicialComplex.unfilled_triangle()
    rel = RelationalSpacetimeComplex(unfilled)
    d0 = unfilled.coboundary_matrix(0)
    # Exact coboundary d0 * [2, 5, 1]
    exact_coboundary = d0.matvec([Fraction(2), Fraction(5), Fraction(1)])
    outcome = rel.projection_friction(exact_coboundary)
    assert outcome.is_ok
    assert outcome.value == Fraction(0)


def test_projection_friction_dimension_mismatch_refusal() -> None:
    """Dimension mismatch must return Refused(INVALID_INPUT) fail-closed."""
    tet = SimplicialComplex.tetrahedron()
    rel = RelationalSpacetimeComplex(tet)
    # Tetrahedron has 6 edges (d0 has 6 rows); passing 4 components must refuse
    outcome = rel.projection_friction([1, 2, 3, 4])
    assert not outcome.is_ok
    assert outcome.code.value == "INVALID_INPUT"
    assert "Dimension mismatch" in outcome.message


def test_su2_plaquette_curvature_and_regge_bianchi() -> None:
    """Verify SU2Curvature (TFQ-0683) and ReggeBianchi (DER-48) operator identities."""
    res_su2 = verify_su2_plaquette_curvature()
    assert res_su2.is_ok
    assert res_su2.value["non_abelian"] is True
    assert res_su2.value["commutator_defect"] == 2
    assert res_su2.value["flat_defect"] == 0
    assert res_su2.value["gauge_invariant"] is True
    assert commutator_loop() == Quat(-1, 0, 0, 0)

    res_rb = verify_regge_bianchi_operator_identity()
    assert res_rb.is_ok
    assert res_rb.value["unconditional_bianchi_zero"] is True

