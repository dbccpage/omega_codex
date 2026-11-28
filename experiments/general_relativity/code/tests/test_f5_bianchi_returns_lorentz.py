"""Unit tests for Feature F5 modules: freudenthal_bianchi and lorentz_norm."""

from __future__ import annotations

from fractions import Fraction

import pytest

from gr_l1.domain.regge.freudenthal_bianchi import (
    check_freudenthal_spd_interval,
    compare_metric_return_reversal,
    exact_metric_returns,
    four_torus_linearized_scalar_bianchi,
    ordered_dual_cell_bianchi_word,
    spin_lift_test,
    verify_spin2_element,
)
from gr_l1.domain.regge.lorentz_norm import (
    frame_dependence_of_entrywise_l1,
    lorentz_boost_matrix,
    lorentz_homogeneous_norm_witness,
    validate_lorentz_norm_contract,
    verify_so3_frame_matrix,
)


def test_freudenthal_4torus_counts_spd_and_linearized_bianchi() -> None:
    out = four_torus_linearized_scalar_bianchi()
    assert out["simplex_counts_by_dimension"] == [81, 1215, 4050, 4860, 1944]
    assert out["affected_4_simplices"] == 24
    assert out["spd_on_interval"] is True
    assert Fraction(out["smallest_checked_leading_principal_minor"]) > 0
    assert out["d2_epsilon_derivative_at_flat_metric"] == "1 + sqrt(3)/2"
    assert out["linearized_scalar_bianchi_holds"] is False

    neg = check_freudenthal_spd_interval(Fraction(-2))
    assert neg["spd"] is False
    with pytest.raises(ValueError):
        check_freudenthal_spd_interval(True)


def test_ordered_dual_cell_word_metric_returns_and_spin2() -> None:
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
    t0_inv = [[t0[c][r_idx] for c in range(3)] for r_idx in range(3)]
    u1 = [
        [
            sum(
                (
                    sum((t0[a][k] * r[k][m] for k in range(3)), Fraction(0)) * t0_inv[m][b]
                    for m in range(3)
                ),
                Fraction(0),
            )
            for b in range(3)
        ]
        for a in range(3)
    ]
    ok_word = ordered_dual_cell_bianchi_word([t0, ident], [r, u1], [1, -1])
    assert ok_word["is_identity"] is True
    bad_word = ordered_dual_cell_bianchi_word([ident, ident], [r, u1], [1, -1])
    assert bad_word["is_identity"] is False

    returns = exact_metric_returns()
    assert returns["complementary_six_sector_is_identity"] is True
    assert returns["right_angle_six_sector_is_half_turn"] is True
    assert returns["noninvolutory_distinct_from_inverse"] is True

    half_rev = compare_metric_return_reversal([[-1, 0], [0, -1]])
    assert half_rev["distinguishes_reversal"] is False
    gen_rev = compare_metric_return_reversal(returns["generic_six_sector_matrix"])
    assert gen_rev["distinguishes_reversal"] is True

    sp = spin_lift_test()
    assert sp["spin_order"] == 4 and sp["vector_order"] == 2
    assert sp["spin_lift_squared"] == (-1, 0)
    with pytest.raises(ValueError):
        verify_spin2_element((2, 0))


def test_so3_frame_l1_and_lorentz_norm_nogo() -> None:
    frame = frame_dependence_of_entrywise_l1()
    assert Fraction(frame["entrywise_l1_before"]) == 2
    assert Fraction(frame["entrywise_l1_after_frame_rotation"]) == Fraction(14, 5)
    assert Fraction(frame["Frobenius_squared_both"]) == 2

    witness = lorentz_homogeneous_norm_witness()
    assert [d["dimension"] for d in witness["dimensions"]] == [3, 4]
    for entry in witness["dimensions"]:
        assert entry["eta_skew"] is True and entry["nilpotency_index"] == 3
        assert all(
            c["metric_preserved"] and c["Ad_B_N_equals_t_N"] for c in entry["exact_boost_cases"]
        )

    assert len(lorentz_boost_matrix(Fraction(2), dimension=4)) == 4
    with pytest.raises(ValueError):
        lorentz_boost_matrix(Fraction(0))
    with pytest.raises(ValueError):
        verify_so3_frame_matrix([[-1, 0, 0], [0, 1, 0], [0, 0, 1]])

    refused = validate_lorentz_norm_contract(
        coefficients="lorentz_lie_algebra",
        frame_change="conjugation",
        zero_separation=True,
        homogeneity=1,
        frame_behavior="invariant",
    )
    assert refused.is_err() and refused.is_refusal()
    admitted = validate_lorentz_norm_contract(
        coefficients="lorentz_lie_algebra",
        frame_change="conjugation",
        zero_separation=True,
        homogeneity=1,
        frame_behavior="observer_relative",
    )
    assert admitted.is_ok()
