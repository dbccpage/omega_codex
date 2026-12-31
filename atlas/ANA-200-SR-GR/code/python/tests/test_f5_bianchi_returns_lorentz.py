"""Unit tests for Feature F5 owning modules: freudenthal, metric returns, and Lorentz norm."""

from __future__ import annotations

from fractions import Fraction

from gr_l1.domain.regge.freudenthal_bianchi import (
    check_freudenthal_spd_interval,
    four_torus_linearized_scalar_bianchi,
    ordered_dual_cell_bianchi_word,
)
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


def test_freudenthal_4torus_counts_spd_and_linearized_bianchi() -> None:
    out = four_torus_linearized_scalar_bianchi()
    assert out["simplex_counts_by_dimension"] == [81, 1215, 4050, 4860, 1944]
    assert out["affected_4_simplices"] == 24
    deriv = str(out["d2_epsilon_derivative_at_flat_metric"])
    assert "sqrt(3)/2" in deriv and "1" in deriv
    assert Fraction(str(out["smallest_checked_leading_principal_minor"])) > 0

    neg = check_freudenthal_spd_interval(Fraction(-2))
    assert neg.is_err() and neg.is_refusal()
    assert neg.error.code == "FREUDENTHAL_NON_SPD"
    refused = check_freudenthal_spd_interval(True)
    assert refused.is_err() and refused.is_refusal()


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
    assert ok_word.is_ok() and ok_word.value["is_identity"] is True
    bad_word = ordered_dual_cell_bianchi_word([ident, ident], [r, u1], [1, -1])
    assert bad_word.is_ok() and bad_word.value["is_identity"] is False

    returns = exact_metric_returns()
    assert returns["mixed_six_sector_return"] == "I_2"
    assert returns["all_right_six_sector_return"] == "-I_2"
    assert returns["noninvolutory_distinct_from_inverse"] is True

    half_rev = compare_metric_return_reversal([[-1, 0], [0, -1]])
    assert half_rev.is_ok() and half_rev.value["distinguishes_reversal"] is False
    gen_rev = compare_metric_return_reversal(returns["generic_return_matrix"])
    assert gen_rev.is_ok() and gen_rev.value["distinguishes_reversal"] is True

    sp = spin_lift_test()
    assert sp["spin_order"] == 4 and sp["vector_order"] == 2
    assert sp["spin_lift_squared"] == (-1, 0)
    bad_spin = verify_spin2_element((2, 0))
    assert bad_spin.is_err() and bad_spin.is_refusal()
    assert bad_spin.error.code == "NON_UNIT_SPIN2"


def test_so3_frame_l1_and_lorentz_norm_nogo() -> None:
    frame = frame_dependence_of_entrywise_l1()
    assert Fraction(str(frame["entrywise_l1_before"])) == 2
    assert Fraction(str(frame["entrywise_l1_after_frame_rotation"])) == Fraction(14, 5)
    assert Fraction(str(frame["Frobenius_squared_both"])) == 2

    witness = lorentz_homogeneous_norm_witness()
    assert [d["dimension"] for d in witness["dimensions"]] == [3, 4]  # type: ignore[index]
    for entry in witness["dimensions"]:  # type: ignore[union-attr]
        assert entry["eta_skew"] is True and entry["nilpotency_index"] == 3
        assert all(
            c["metric_preserved"] and c["Ad_B_N_equals_t_N"] for c in entry["exact_boost_cases"]
        )

    boost = lorentz_boost_matrix(Fraction(2), dimension=4)
    assert boost.is_ok() and len(boost.value) == 4
    zero_boost = lorentz_boost_matrix(Fraction(0))
    assert zero_boost.is_err() and zero_boost.is_refusal()
    assert zero_boost.error.code == "NONPOSITIVE_BOOST"
    improper = verify_so3_frame_matrix([[-1, 0, 0], [0, 1, 0], [0, 0, 1]])
    assert improper.is_err() and improper.is_refusal()
    assert improper.error.code == "IMPROPER_SO3_DET"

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
