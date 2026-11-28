"""Unit tests for Feature F6 modules: relative_extension, kasner, and alpha_wall."""

from __future__ import annotations

from fractions import Fraction

from gr_l1.domain.cochain.relative_extension import (
    finite_propagation,
    integral_extensions,
    lattice_anisotropy,
    snf_invariants_2x2,
    tensor_sign,
    triangle_attachment,
    verify_restriction_contractivity_and_loss,
)
from gr_l1.domain.regge.alpha_wall import (
    phase_closure_counterexample,
    refinement_diagnostic,
    rhombus_wall,
)
from gr_l1.domain.regge.kasner import evaluate_kasner_vacuum_jet


def test_triangle_attachment_and_loss_cocycle() -> None:
    att = triangle_attachment()
    assert att["dim_H1_before"] == 1 and att["dim_H1_after"] == 0
    assert att["phi_before"] == 1 and att["phi_after_face_attachment"] == 1
    assert att["d1_witness_after_attachment"] == 1

    loss = verify_restriction_contractivity_and_loss()
    assert loss["restriction_contractivity"] is True
    assert loss["loss_cocycle_holds"] is True
    assert loss["phi_before"] == 2 and loss["phi_after"] == 0


def test_snf_invariants_and_graded_tensor_sign() -> None:
    assert snf_invariants_2x2([[2, 0], [1, 2]]).value == [1, 4]
    assert snf_invariants_2x2([[2, 0], [0, 2]]).value == [2, 2]
    assert snf_invariants_2x2([[2, 0], [0, 0]]).value == [2, 0]
    assert snf_invariants_2x2([[0, 0], [0, 0]]).value == [0, 0]
    refused = snf_invariants_2x2([[True, 0], [0, 1]])
    assert refused.is_err() and refused.is_refusal()

    ext = integral_extensions()
    assert ext["nonsplit_H0"] == "Z/4"
    assert ext["split_H0"] == "Z/2 + Z/2"
    assert ext["nonsplit_Smith_invariants"] == [1, 4]
    assert ext["split_Smith_invariants"] == [2, 2]

    ts = tensor_sign()
    assert ts["unsigned_D_squared"][3][0] == 2  # type: ignore[index]
    assert all(entry == 0 for row in ts["graded_D_squared"] for entry in row)  # type: ignore[union-attr]


def test_lattice_anisotropy_and_kasner_vacuum_jet() -> None:
    rows = lattice_anisotropy()["rows"]
    assert isinstance(rows, list) and len(rows) == 5
    for row in rows:
        assert Fraction(str(row["axis_energy"])) == 1
        assert Fraction(str(row["rotated_energy"])) == Fraction(7, 5)

    scaling = finite_propagation()["diffusive_scaling_speed_bound"]
    assert isinstance(scaling, list) and len(scaling) == 5
    for row in scaling:
        assert row["h_over_delta_t"] == row["N"]

    vac = evaluate_kasner_vacuum_jet()
    assert vac.is_ok()
    assert vac.value["nonzero_lower_riemann_components"] == 24
    assert Fraction(str(vac.value["kretschmann"])) == Fraction(64, 27)
    assert all(Fraction(str(entry)) == 0 for row in vac.value["ricci"] for entry in row)  # type: ignore[union-attr]

    bad = evaluate_kasner_vacuum_jet(
        (Fraction(2, 3), Fraction(2, 3), Fraction(0)),
        Fraction(1),
    )
    assert bad.is_err() and bad.is_refusal()
    assert bad.error.code == "INVALID_KASNER_EXPONENTS"

    zero_t = evaluate_kasner_vacuum_jet(
        (Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
        Fraction(0),
    )
    assert zero_t.is_err() and zero_t.is_refusal()
    assert zero_t.error.code == "NONPOSITIVE_TIME"


def test_rhombus_wall_phase_closure_and_hinge_refinement() -> None:
    for n, expected_naive in ((1, 6), (5, 22), (10, 42), (20, 82)):
        rw = rhombus_wall(n)
        assert rw.is_ok()
        wall = rw.value
        assert wall["euler_characteristic"] == 1
        assert Fraction(str(wall["intrinsic_deficit_over_pi"])) == 0
        assert Fraction(str(wall["correct_total_with_boundary_over_pi"])) == 2
        assert Fraction(str(wall["naive_2pi_at_every_vertex_total_over_pi"])) == expected_naive

    assert rhombus_wall(0).is_err()
    assert rhombus_wall(True).is_err()  # type: ignore[arg-type]

    pc = phase_closure_counterexample()
    assert pc["sum_charges"] == 3 and pc["product_of_phases"] == 1

    ref = refinement_diagnostic()
    assert ref["area_weighted_before_after_over_pi"] == ["1/3", "1/3"]
    assert ref["unweighted_before_after_over_pi"] == ["1/3", "2/3"]
