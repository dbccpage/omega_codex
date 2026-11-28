"""Unit tests for Feature F6 modules: relative_extension, kasner, and alpha_wall."""

from __future__ import annotations

from fractions import Fraction

import pytest

from gr_l1.domain.cochain.relative_extension import (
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
from gr_l1.domain.regge.kasner import (
    evaluate_kasner_jet,
    evaluate_kasner_vacuum_jet,
    validate_kasner_exponents,
)


def test_triangle_attachment_and_loss_cocycle() -> None:
    att = triangle_attachment()
    assert att["dim_H1_before"] == 1 and att["dim_H1_after"] == 0
    assert att["phi_before"] == 1 and att["phi_after_face_attachment"] == 1
    assert att["d1_witness_after_attachment"] == 1
    assert att["d1_d0_zero"] is True
    assert att["repaired_by_attachment_alone"] is False

    loss = verify_restriction_contractivity_and_loss()
    assert loss["restriction_contractive"] is True
    assert loss["phi_before"] == 2 and loss["phi_after"] == 0
    assert Fraction(str(loss["loss_GF"])) == Fraction(str(loss["loss_F"])) + Fraction(
        str(loss["loss_G"])
    )
    assert loss["cocycle_holds"] is True


def test_snf_invariants_and_graded_tensor_sign() -> None:
    assert snf_invariants_2x2([[2, 0], [1, 2]]) == [1, 4]
    assert snf_invariants_2x2([[2, 0], [0, 2]]) == [2, 2]
    assert snf_invariants_2x2([[2, 0], [0, 0]]) == [2, 0]
    assert snf_invariants_2x2([[0, 0], [0, 0]]) == [0, 0]
    ext = integral_extensions()
    assert ext["extensions_isomorphic"] is False

    with pytest.raises(ValueError):
        snf_invariants_2x2([[True, 0], [0, 1]])

    ts = tensor_sign()
    assert ts["unsigned_D_squared"][3][0] == 2  # type: ignore[index]
    assert ts["graded_is_chain_complex"] is True


def test_lattice_anisotropy_and_kasner_vacuum_jet() -> None:
    aniso = lattice_anisotropy()
    rows = aniso["rows"]
    assert isinstance(rows, list) and len(rows) == 5
    for row in rows:
        assert Fraction(row["axis_energy"]) == 1
        assert Fraction(row["rotated_energy"]) == Fraction(7, 5)
        assert row["diffusive_speed_h_over_dt"] == row["n"]

    vac = evaluate_kasner_vacuum_jet()
    assert vac["ricci_flat"] is True
    assert vac["nonzero_lower_riemann_components"] == 24
    assert Fraction(str(vac["kretschmann"])) == Fraction(64, 27)
    assert validate_kasner_exponents((Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3))) is True

    non_vac = evaluate_kasner_jet((Fraction(2, 3), Fraction(2, 3), Fraction(0)), Fraction(1))
    assert non_vac["ricci_flat"] is False
    with pytest.raises(ValueError):
        evaluate_kasner_vacuum_jet((Fraction(2, 3), Fraction(2, 3), Fraction(0)), Fraction(1))
    with pytest.raises(ValueError):
        evaluate_kasner_vacuum_jet((Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)), Fraction(0))


def test_rhombus_wall_phase_closure_and_hinge_refinement() -> None:
    for n, expected_naive in ((1, 6), (5, 22), (10, 42), (20, 82)):
        rw = rhombus_wall(n)
        assert rw["euler_characteristic"] == 1
        assert Fraction(rw["intrinsic_deficit_over_pi"]) == 0
        assert Fraction(rw["correct_total_with_boundary_over_pi"]) == 2
        assert Fraction(rw["naive_2pi_at_every_vertex_total_over_pi"]) == expected_naive

    with pytest.raises(ValueError):
        rhombus_wall(0)
    with pytest.raises(ValueError):
        rhombus_wall(True)

    pc = phase_closure_counterexample()
    assert pc["sum_charges"] == 3 and pc["phase_product_is_one"] is True

    ref = refinement_diagnostic()
    assert ref["area_weighted_before_after_over_pi"] == ["1/3", "1/3"]
    assert ref["unweighted_before_after_over_pi"] == ["1/3", "2/3"]
