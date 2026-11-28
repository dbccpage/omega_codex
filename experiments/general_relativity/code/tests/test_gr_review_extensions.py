"""Unit and negative-control tests for GR review extensions (M3_1, M3_2, M3_3).

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction

from gr_l1.domain.cochain.relative_extension import (
    coarse_loss,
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
from gr_l1.domain.regge.freudenthal_bianchi import (
    check_freudenthal_spd_interval,
    four_torus_linearized_scalar_bianchi,
    ordered_dual_cell_bianchi_word,
)
from gr_l1.domain.regge.kasner import curved_vacuum_test, evaluate_kasner_vacuum_jet
from gr_l1.domain.regge.lorentz_norm import (
    frame_dependence_of_entrywise_l1,
    lorentz_boost_matrix,
    lorentz_homogeneous_norm_witness,
    validate_lorentz_norm_contract,
    verify_so3_frame_matrix,
)
from gr_l1.domain.regge.metric_returns import (
    compare_metric_return_reversal,
    exact_metric_returns,
    spin_lift_test,
    verify_spin2_element,
)
from gr_l1.domain.solvers import five_triangle_fan_descent, gram_residual


def test_five_triangle_fan_descent_exact() -> None:
    rep = five_triangle_fan_descent()
    assert Fraction(str(rep["before"])) == Fraction(5)
    assert Fraction(str(rep["unit_step_after"])) == Fraction(20, 3)
    assert Fraction(str(rep["fixture_specific_damped_after"])) == Fraction(0)


def test_freudenthal_bianchi_and_spd_controls() -> None:
    ok_spd = check_freudenthal_spd_interval(Fraction(1, 1000))
    assert ok_spd.is_ok()
    assert ok_spd.value["spd"] is True
    assert check_freudenthal_spd_interval(Fraction(-2)).is_err()
    assert check_freudenthal_spd_interval(0.5).is_err()
    assert check_freudenthal_spd_interval(True).is_err()

    bianchi = four_torus_linearized_scalar_bianchi()
    assert bianchi["simplex_counts_by_dimension"] == [81, 1215, 4050, 4860, 1944]
    assert bianchi["affected_4_simplices"] == 24
    assert "sqrt(3)/2" in str(bianchi["d2_epsilon_derivative_at_flat_metric"])


def test_ordered_dual_cell_bianchi_word_and_negative_controls() -> None:
    r = [
        [Fraction(3, 5), Fraction(-4, 5), Fraction(0)],
        [Fraction(4, 5), Fraction(3, 5), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    t0 = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(3, 5), Fraction(-4, 5)],
        [Fraction(0), Fraction(4, 5), Fraction(3, 5)],
    ]
    ident = [[Fraction(int(i == j)) for j in range(3)] for i in range(3)]
    t0_inv = [[t0[j][i] for j in range(3)] for i in range(3)]
    u1 = [
        [
            sum(t0[i][k] * r[k][m] * t0_inv[m][j] for k in range(3) for m in range(3))
            for j in range(3)
        ]
        for i in range(3)
    ]

    ok_res = ordered_dual_cell_bianchi_word([t0, ident], [r, u1], [1, -1])
    assert ok_res.is_ok() and ok_res.value["is_identity"] is True

    bad_sign = ordered_dual_cell_bianchi_word([t0, ident], [r, u1], [1, 1])
    assert bad_sign.is_ok() and bad_sign.value["is_identity"] is False

    bad_rot = [[Fraction(2), Fraction(0), Fraction(0)]] + ident[1:]
    assert ordered_dual_cell_bianchi_word([ident], [bad_rot], [1]).is_err()


def test_metric_returns_reversal_and_spin2_lifts() -> None:
    ret = exact_metric_returns()
    assert ret["generic_return_distinct_from_inverse"] is True

    half = [[-Fraction(1), Fraction(0)], [Fraction(0), -Fraction(1)]]
    rev_half = compare_metric_return_reversal(half)
    assert rev_half.is_ok()
    assert rev_half.value["is_involutory"] is True
    assert rev_half.value["distinguishes_reversal"] is False

    rot = [[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]]
    rev_rot = compare_metric_return_reversal(rot)
    assert rev_rot.is_ok()
    assert rev_rot.value["distinguishes_reversal"] is True
    assert rev_rot.value["reversed_matrix"] == [
        [Fraction(3, 5), Fraction(4, 5)],
        [Fraction(-4, 5), Fraction(3, 5)],
    ]
    assert compare_metric_return_reversal([[0, 0], [0, 0]]).is_err()

    spin_info = spin_lift_test()
    assert spin_info["spin_order"] == 4 and spin_info["vector_order"] == 2
    assert verify_spin2_element((0, 1)).is_ok()
    assert verify_spin2_element((2, 0)).is_err()


def test_lorentz_norm_and_so3_controls() -> None:
    fd = frame_dependence_of_entrywise_l1()
    assert Fraction(str(fd["entrywise_l1_before"])) == Fraction(2)
    assert Fraction(str(fd["entrywise_l1_after_frame_rotation"])) == Fraction(14, 5)

    nogo = lorentz_homogeneous_norm_witness()
    assert [d["dimension"] for d in nogo["dimensions"]] == [3, 4]

    assert lorentz_boost_matrix(Fraction(2)).is_ok()
    assert lorentz_boost_matrix(Fraction(0)).is_err()
    assert lorentz_boost_matrix(Fraction(-1)).is_err()

    valid_so3 = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(3, 5), Fraction(-4, 5)],
        [Fraction(0), Fraction(4, 5), Fraction(3, 5)],
    ]
    assert verify_so3_frame_matrix(valid_so3).is_ok()
    refl = [[-Fraction(1), 0, 0], [0, Fraction(1), 0], [0, 0, Fraction(1)]]
    assert verify_so3_frame_matrix(refl).is_err()

    assert validate_lorentz_norm_contract(
        coefficients="lorentz_lie_algebra",
        frame_change="conjugation",
        zero_separation=True,
        homogeneity=1,
        frame_behavior="invariant",
    ).is_err()
    assert validate_lorentz_norm_contract(
        coefficients="lorentz_lie_algebra",
        frame_change="conjugation",
        zero_separation=True,
        homogeneity=1,
        frame_behavior="observer_relative",
    ).is_ok()


def test_gram_audit_relative_extension_kasner_and_wall() -> None:
    vecs = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(1), Fraction(0)],
        [Fraction(2), Fraction(1), Fraction(0)],
        [Fraction(2), Fraction(1), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(2)],
    ]
    gram = [[sum(a[k] * b[k] for k in range(3)) for b in vecs] for a in vecs]
    res = gram_residual(gram, 3)
    assert res.is_ok()
    assert res.value["rank_product"] == 2
    assert res.value["residual_gram"] == [["0", "0", "0"], ["0", "1", "2"], ["0", "2", "4"]]
    assert gram_residual([[1.0, 0.0], [0.0, 1.0]], 1).is_err()
    assert gram_residual([[1, 2], [2, 1]], 1).is_err()

    tri = triangle_attachment()
    assert (tri["dim_H1_before"], tri["dim_H1_after"], tri["phi_before"]) == (1, 0, 1)
    assert tensor_sign()["unsigned_D_squared"][3][0] == 2  # type: ignore[index]
    assert len(lattice_anisotropy()["rows"]) == 5  # type: ignore[arg-type]
    assert finite_propagation()["status"] == "CHECKED_EXACT"
    assert coarse_loss()["phi_before"] == 2
    assert verify_restriction_contractivity_and_loss()["loss_cocycle_holds"] is True

    assert snf_invariants_2x2([[2, 0], [1, 2]]).value == [1, 4]
    assert snf_invariants_2x2([[2, 0], [0, 2]]).value == [2, 2]
    assert snf_invariants_2x2([[2, 0], [0, 0]]).value == [2, 0]
    assert snf_invariants_2x2([[True, 0], [0, 1]]).is_err()
    assert integral_extensions()["nonsplit_H0"] == "Z/4"

    kas = curved_vacuum_test()
    assert Fraction(str(kas["kretschmann"])) == Fraction(64, 27)
    assert evaluate_kasner_vacuum_jet((Fraction(2, 3), Fraction(2, 3), 0), 1).is_err()
    assert evaluate_kasner_vacuum_jet((Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)), 0).is_err()

    rw = rhombus_wall(2)
    assert rw.is_ok() and rw.value["correct_total_with_boundary_over_pi"] == "2"
    assert rhombus_wall(0).is_err()
    assert refinement_diagnostic()["area_weighted_before_after_over_pi"] == ["1/3", "1/3"]
    assert phase_closure_counterexample()["sum_charges"] == 3
