"""Tests for M1-F3: Observer-covariant quotient pairing converse (`Phi(X; O)`).

Verifies exact rational joint boost/rotation invariance, zero separation,
positive/absolute homogeneity, subadditivity, missing-terms discrepancy
(`2` vs `14/5` for SO(3), `2` vs `4` for B3, `2*t` vs `2` for B4Param(t)),
ROP fail-closed negative controls, and Lean 4 parity.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction

from gr_l1.domain.regge.lorentz_norm import (
    ObserverFrameTerm,
    boost_missing_terms_discrepancy,
    evaluate_missing_terms_discrepancy,
    frame_dependence_of_entrywise_l1,
    joint_boost_transport,
    joint_frame_transport,
    lorentz_boost_matrix,
    lorentz_homogeneous_norm_witness,
    missing_terms_discrepancy,
    observer_covariant_converse_witness,
    observer_covariant_pairing,
    validate_lorentz_norm_contract,
    verify_so3_frame_matrix,
)
from gr_l1.domain.result import Err, Ok


def _n3_matrix() -> list[list[Fraction]]:
    return [
        [Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]


def _n4_matrix() -> list[list[Fraction]]:
    return [
        [Fraction(0), Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    ]


def _a3_so3_matrix() -> list[list[Fraction]]:
    return [
        [Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]


def _q3_so3_matrix() -> list[list[Fraction]]:
    return [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(3, 5), Fraction(-4, 5)],
        [Fraction(0), Fraction(4, 5), Fraction(3, 5)],
    ]


def _sheared_frame_4x4() -> list[list[Fraction]]:
    return [
        [Fraction(1), Fraction(1, 2), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(2), Fraction(1, 3), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(3, 2), Fraction(-1, 2)],
        [Fraction(1, 4), Fraction(0), Fraction(0), Fraction(1)],
    ]


def _sheared_frame_3x3() -> list[list[Fraction]]:
    return [
        [Fraction(1), Fraction(1, 3), Fraction(0)],
        [Fraction(0), Fraction(2), Fraction(-1, 2)],
        [Fraction(1, 4), Fraction(0), Fraction(3, 2)],
    ]


def _scale_matrix(mat: list[list[Fraction]], scalar: Fraction) -> tuple[tuple[Fraction, ...], ...]:
    return tuple(tuple(scalar * x for x in row) for row in mat)


def _add_matrices(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[x + y for x, y in zip(ar, br, strict=True)] for ar, br in zip(a, b, strict=True)]


def test_observer_frame_term_construction_and_identity() -> None:
    """Invariant: identity and create build exact two-sided inverse frames with holds_on terms."""
    id3_res = ObserverFrameTerm.identity(3)
    id4_res = ObserverFrameTerm.identity(4, label="ref4", holds_on=("term_a", "term_b"))
    assert isinstance(id3_res, Ok) and isinstance(id4_res, Ok)

    id3 = id3_res.value
    assert id3.dimension == 3
    assert id3.frame == (
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
    )
    assert id3.inverse_frame == id3.frame
    assert id3.holds_on == ("observer_frame_basis",)
    assert id3.authority_effect == "None"

    id4 = id4_res.value
    assert id4.dimension == 4
    assert id4.holds_on == ("term_a", "term_b")
    id4_dict = id4.to_dict()
    assert id4_dict["dimension"] == 4
    assert id4_dict["label"] == "ref4"
    assert id4_dict["authority_effect"] == "None"

    q3 = _q3_so3_matrix()
    q3_term_res = ObserverFrameTerm.create(q3, label="so3_frame")
    assert isinstance(q3_term_res, Ok)
    q3_term = q3_term_res.value
    q3_transpose = tuple(tuple(q3[r][c] for r in range(3)) for c in range(3))
    assert q3_term.inverse_frame == q3_transpose

    b4_res = lorentz_boost_matrix(2, dimension=4)
    b4_inv_res = lorentz_boost_matrix(Fraction(1, 2), dimension=4)
    assert isinstance(b4_res, Ok) and isinstance(b4_inv_res, Ok)
    explicit_res = ObserverFrameTerm.create(b4_res.value, b4_inv_res.value, label="b4")
    assert isinstance(explicit_res, Ok)
    assert explicit_res.value.dimension == 4

    sheared_res = ObserverFrameTerm.create(_sheared_frame_4x4(), label="sheared4")
    assert isinstance(sheared_res, Ok)
    assert sheared_res.value.dimension == 4


def test_joint_boost_invariance_3d_4d_and_non_identity_frames() -> None:
    """Invariant: Phi(B X B^-1; B . O) == Phi(X; O) across 3D/4D, frames, and general X."""
    id4 = ObserverFrameTerm.identity(4).value  # type: ignore[union-attr]
    sheared4 = ObserverFrameTerm.create(_sheared_frame_4x4(), label="sheared4").value  # type: ignore[union-attr]
    n4 = _n4_matrix()

    for frame in (id4, sheared4):
        for t in (
            Fraction(1, 4),
            Fraction(1, 2),
            Fraction(1),
            Fraction(2),
            Fraction(4),
            Fraction(7, 3),
        ):
            res = joint_boost_transport(n4, frame, t)
            assert isinstance(res, Ok)
            val = res.value
            assert val.is_invariant is True
            assert val.pairing_before == val.pairing_after
            assert val.transformed_x == _scale_matrix(n4, t)
            assert val.supplies_terms == (f"lorentz_boost({t})",)
            assert val.transported_frame.holds_on == frame.holds_on + (f"lorentz_boost({t})",)
            assert val.to_dict()["is_invariant"] is True

    id3 = ObserverFrameTerm.identity(3).value  # type: ignore[union-attr]
    sheared3 = ObserverFrameTerm.create(_sheared_frame_3x3(), label="sheared3").value  # type: ignore[union-attr]
    n3 = _n3_matrix()
    for frame3 in (id3, sheared3):
        for t in (Fraction(1, 2), Fraction(2), Fraction(5, 2)):
            res3 = joint_boost_transport(n3, frame3, t)
            assert isinstance(res3, Ok)
            assert res3.value.is_invariant is True
            assert res3.value.pairing_before == res3.value.pairing_after
            assert res3.value.transformed_x == _scale_matrix(n3, t)

    a3 = _a3_so3_matrix()
    q3 = _q3_so3_matrix()
    so3_id = joint_frame_transport(a3, id3, q3)
    assert isinstance(so3_id, Ok)
    assert so3_id.value.is_invariant is True
    assert so3_id.value.pairing_before == Fraction(2)
    assert so3_id.value.pairing_after == Fraction(2)

    so3_sheared = joint_frame_transport(a3, sheared3, q3)
    assert isinstance(so3_sheared, Ok)
    assert so3_sheared.value.is_invariant is True
    assert so3_sheared.value.pairing_before == so3_sheared.value.pairing_after

    general_4x4 = [
        [Fraction(2), Fraction(-1, 3), Fraction(4), Fraction(0)],
        [Fraction(1, 2), Fraction(3), Fraction(-2), Fraction(5)],
        [Fraction(0), Fraction(1), Fraction(-1), Fraction(2, 7)],
        [Fraction(-3), Fraction(0), Fraction(1, 4), Fraction(6)],
    ]
    gen_res = joint_boost_transport(general_4x4, sheared4, Fraction(3, 5))
    assert isinstance(gen_res, Ok)
    assert gen_res.value.is_invariant is True
    assert gen_res.value.pairing_before == gen_res.value.pairing_after


def test_separation_positive_homogeneity_and_subadditivity() -> None:
    """Invariant: Phi(. ; O) satisfies separation, homogeneity, and subadditivity for fixed O."""
    id4 = ObserverFrameTerm.identity(4).value  # type: ignore[union-attr]
    sheared4 = ObserverFrameTerm.create(_sheared_frame_4x4(), label="sheared4").value  # type: ignore[union-attr]
    zero4 = [[Fraction(0)] * 4 for _ in range(4)]

    for frame in (id4, sheared4):
        z_res = observer_covariant_pairing(zero4, frame)
        assert isinstance(z_res, Ok) and z_res.value == Fraction(0)

    elem_23 = [
        [Fraction(1) if (r == 2 and c == 3) else Fraction(0) for c in range(4)]
        for r in range(4)
    ]
    for mat in (_n4_matrix(), elem_23):
        for frame in (id4, sheared4):
            p_res = observer_covariant_pairing(mat, frame)
            assert isinstance(p_res, Ok) and p_res.value > Fraction(0)

    id3 = ObserverFrameTerm.identity(3).value  # type: ignore[union-attr]
    sheared3 = ObserverFrameTerm.create(_sheared_frame_3x3(), label="sheared3").value  # type: ignore[union-attr]
    for mat3 in (_n3_matrix(), _a3_so3_matrix()):
        for frame3 in (id3, sheared3):
            p3_res = observer_covariant_pairing(mat3, frame3)
            assert isinstance(p3_res, Ok) and p3_res.value > Fraction(0)

    n4 = _n4_matrix()
    for frame in (id4, sheared4):
        base = observer_covariant_pairing(n4, frame).value  # type: ignore[union-attr]
        for c in (Fraction(1, 5), Fraction(1), Fraction(3, 2), Fraction(4)):
            scaled = _scale_matrix(n4, c)
            s_res = observer_covariant_pairing(scaled, frame)
            assert isinstance(s_res, Ok) and s_res.value == c * base
        neg_scaled = _scale_matrix(n4, Fraction(-3, 2))
        neg_res = observer_covariant_pairing(neg_scaled, frame)
        assert isinstance(neg_res, Ok) and neg_res.value == Fraction(3, 2) * base

    pert = [
        [Fraction(1), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(-1, 2), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(2), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(-1)],
    ]
    sum_mat = _add_matrices(n4, pert)
    for frame in (id4, sheared4):
        phi_x = observer_covariant_pairing(n4, frame).value  # type: ignore[union-attr]
        phi_y = observer_covariant_pairing(pert, frame).value  # type: ignore[union-attr]
        phi_xy = observer_covariant_pairing(sum_mat, frame).value  # type: ignore[union-attr]
        assert phi_xy <= phi_x + phi_y
        assert phi_xy < phi_x + phi_y


def test_missing_terms_discrepancy_so3_and_boost_scaling() -> None:
    """Invariant: omitting frame transport produces exact 4/5 (SO(3)) and |t-1|*Phi (boost)."""
    id3 = ObserverFrameTerm.identity(3).value  # type: ignore[union-attr]
    a3 = _a3_so3_matrix()
    q3 = _q3_so3_matrix()
    q3_inv = [[q3[r][c] for r in range(3)] for c in range(3)]

    disc_res = missing_terms_discrepancy(a3, id3, q3, q3_inv)
    assert isinstance(disc_res, Ok) and disc_res.value == Fraction(4, 5)

    rep_res = evaluate_missing_terms_discrepancy(a3, id3, q3, q3_inv)
    assert isinstance(rep_res, Ok)
    rep = rep_res.value
    assert rep.untransported_pairing == Fraction(14, 5)
    assert rep.transported_pairing == Fraction(2)
    assert rep.signed_difference == Fraction(4, 5)
    assert rep.discrepancy == Fraction(4, 5)
    assert rep.missing_terms == ("observer_frame_transport",)
    assert rep.to_dict()["untransported_pairing"] == "14/5"

    id4 = ObserverFrameTerm.identity(4).value  # type: ignore[union-attr]
    sheared4 = ObserverFrameTerm.create(_sheared_frame_4x4(), label="sheared4").value  # type: ignore[union-attr]
    n4 = _n4_matrix()
    base_sheared = observer_covariant_pairing(n4, sheared4).value  # type: ignore[union-attr]

    for t in (Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(4)):
        b_disc = boost_missing_terms_discrepancy(n4, id4, t)
        assert isinstance(b_disc, Ok) and b_disc.value == 2 * abs(t - 1)

        b_mat = lorentz_boost_matrix(t, dimension=4).value  # type: ignore[union-attr]
        b_inv = lorentz_boost_matrix(Fraction(1) / t, dimension=4).value  # type: ignore[union-attr]
        b_rep = evaluate_missing_terms_discrepancy(n4, id4, b_mat, b_inv)
        assert isinstance(b_rep, Ok)
        assert b_rep.value.untransported_pairing == 2 * t
        assert b_rep.value.transported_pairing == Fraction(2)
        assert b_rep.value.signed_difference == 2 * (t - 1)

        s_disc = boost_missing_terms_discrepancy(n4, sheared4, t)
        assert isinstance(s_disc, Ok) and s_disc.value == abs(t - 1) * base_sheared

    witness = observer_covariant_converse_witness()
    assert witness["status"] == "CHECKED_EXACT"
    assert witness["arithmetic"] == "rational"
    assert witness["so3_rotation"] == {
        "pairing_before": "2",
        "joint_transported": "2",
        "untransported": "14/5",
        "discrepancy": "4/5",
    }
    boost_rows = witness["lorentz_boost_4d"]
    assert isinstance(boost_rows, list) and len(boost_rows) == 5
    assert all(
        row["is_invariant"] is True and row["joint_transported"] == "2"
        for row in boost_rows
    )


def test_negative_controls_fail_closed_rop() -> None:
    """Invariant: invalid frames, floats, bools, singular matrices, and bad dims refuse via Err."""
    singular = [[1, 2, 3], [2, 4, 6], [0, 1, 1]]
    sing_res = ObserverFrameTerm.create(singular)
    assert isinstance(sing_res, Err) and sing_res.is_refusal()
    assert sing_res.error.code == "SINGULAR_MATRIX"

    bad_inv_res = ObserverFrameTerm.create(
        [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
        [[2, 0, 0], [0, 1, 0], [0, 0, 1]],
    )
    assert isinstance(bad_inv_res, Err) and bad_inv_res.is_refusal()
    assert bad_inv_res.error.code == "INVALID_INVERSE_FRAME"

    bypassed_frame = ObserverFrameTerm(
        frame=((Fraction(1), Fraction(0), Fraction(0)),) * 3,
        inverse_frame=(
            (Fraction(1), Fraction(0), Fraction(0)),
            (Fraction(0), Fraction(1), Fraction(0)),
            (Fraction(0), Fraction(0), Fraction(1)),
        ),
    )
    n3 = _n3_matrix()
    id3_mat = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    for call in (
        observer_covariant_pairing(n3, bypassed_frame),
        joint_frame_transport(n3, bypassed_frame, id3_mat),
        joint_boost_transport(n3, bypassed_frame, 2),
        missing_terms_discrepancy(n3, bypassed_frame, id3_mat),
        boost_missing_terms_discrepancy(n3, bypassed_frame, 2),
    ):
        assert isinstance(call, Err) and call.is_refusal()
        assert call.error.code == "INVALID_INVERSE_FRAME"

    id3 = ObserverFrameTerm.identity(3).value  # type: ignore[union-attr]
    bad_b_inv = joint_frame_transport(n3, id3, id3_mat, [[2, 0, 0], [0, 1, 0], [0, 0, 1]])
    assert isinstance(bad_b_inv, Err) and bad_b_inv.is_refusal()
    assert bad_b_inv.error.code == "INVALID_INVERSE_TRANSFORM"

    dim_mismatch = observer_covariant_pairing(_n4_matrix(), id3)
    assert isinstance(dim_mismatch, Err) and dim_mismatch.is_refusal()
    assert dim_mismatch.error.code == "DIMENSION_MISMATCH"

    ragged = observer_covariant_pairing([[1, 0], [0, 1, 0], [0, 0, 1]], id3)
    assert isinstance(ragged, Err) and ragged.is_refusal()
    assert ragged.error.code == "INVALID_MATRIX_SHAPE"

    empty_mat = ObserverFrameTerm.create([])
    assert isinstance(empty_mat, Err) and empty_mat.is_refusal()
    assert empty_mat.error.code == "EMPTY_MATRIX"

    str_mat = observer_covariant_pairing("abc", id3)  # type: ignore[arg-type]
    assert isinstance(str_mat, Err) and str_mat.is_refusal()
    assert str_mat.error.code == "INVALID_MATRIX"

    bool_dim = ObserverFrameTerm.identity(True)
    assert isinstance(bool_dim, Err) and bool_dim.is_refusal()
    assert bool_dim.error.code == "INVALID_DIMENSION"

    bool_entry = observer_covariant_pairing([[True, 0, 0], [0, 1, 0], [0, 0, 1]], id3)
    assert isinstance(bool_entry, Err) and bool_entry.is_refusal()
    assert bool_entry.error.code == "BOOL_NOT_ALLOWED"

    float_entry = ObserverFrameTerm.create([[0.5, 0, 0], [0, 1, 0], [0, 0, 1]])
    assert isinstance(float_entry, Err) and float_entry.is_refusal()
    assert float_entry.error.code == "FLOAT_NOT_ALLOWED"

    float_t = joint_boost_transport(n3, id3, 0.5)
    assert isinstance(float_t, Err) and float_t.is_refusal()
    assert float_t.error.code == "FLOAT_NOT_ALLOWED"

    for bad_t in (0, -1, "-2/3"):
        bad_boost = joint_boost_transport(n3, id3, bad_t)
        assert isinstance(bad_boost, Err) and bad_boost.is_refusal()
        assert bad_boost.error.code == "NONPOSITIVE_BOOST"

    empty_terms = ObserverFrameTerm.identity(3, holds_on=())
    blank_terms = ObserverFrameTerm.create(id3_mat, holds_on=("  ",))
    assert isinstance(empty_terms, Err) and empty_terms.error.code == "MISSING_OBSERVER_TERMS"
    assert isinstance(blank_terms, Err) and blank_terms.error.code == "MISSING_OBSERVER_TERMS"

    id2 = ObserverFrameTerm.identity(2).value  # type: ignore[union-attr]
    dim2_boost = joint_boost_transport([[0, 1], [0, 0]], id2, 2)
    dim2_disc = boost_missing_terms_discrepancy([[0, 1], [0, 0]], id2, 2)
    assert isinstance(dim2_boost, Err) and dim2_boost.error.code == "INVALID_DIMENSION"
    assert isinstance(dim2_disc, Err) and dim2_disc.error.code == "INVALID_DIMENSION"

    bad_type = observer_covariant_pairing(n3, None)  # type: ignore[arg-type]
    assert isinstance(bad_type, Err) and bad_type.error.code == "INVALID_OBSERVER_FRAME"


def test_zero_denominator_rational_strings_fail_closed_across_entrypoints() -> None:
    """Invariant: '1/0' and '0/0' fail closed via Err(INVALID_RATIONAL, refusal=True) everywhere."""
    id3 = ObserverFrameTerm.identity(3).value  # type: ignore[union-attr]
    id4 = ObserverFrameTerm.identity(4).value  # type: ignore[union-attr]
    n3 = _n3_matrix()
    n4 = _n4_matrix()
    ident3_raw = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]

    for bad_rat in ("1/0", "0/0"):
        x_bad_3 = [[0, bad_rat, 0], [0, 0, 1], [0, 0, 0]]
        x_bad_4 = [
            [0, -1, 0, 0],
            [0, 0, 1, 0],
            [0, 0, 0, 0],
            [0, 0, bad_rat, 0],
        ]
        mat_bad_3 = [[bad_rat, 0, 0], [0, 1, 0], [0, 0, 1]]
        bypass_frame = ObserverFrameTerm(
            frame=((bad_rat, 0, 0), (0, 1, 0), (0, 0, 1)),  # type: ignore[arg-type]
            inverse_frame=((1, 0, 0), (0, 1, 0), (0, 0, 1)),  # type: ignore[arg-type]
        )

        calls = (
            lorentz_boost_matrix(bad_rat, dimension=4),
            joint_boost_transport(n4, id4, bad_rat),
            boost_missing_terms_discrepancy(n4, id4, bad_rat),
            ObserverFrameTerm.create(mat_bad_3),
            ObserverFrameTerm.create(ident3_raw, mat_bad_3),
            observer_covariant_pairing(x_bad_4, id4),
            joint_frame_transport(x_bad_4, id4, _sheared_frame_4x4()),
            joint_frame_transport(n3, id3, mat_bad_3),
            verify_so3_frame_matrix(mat_bad_3),
            validate_lorentz_norm_contract(
                coefficients="lorentz_lie_algebra",
                frame_change="conjugation",
                zero_separation=True,
                homogeneity=bad_rat,
                frame_behavior="observer_relative",
            ),
            observer_covariant_pairing(x_bad_3, id3),
            observer_covariant_pairing(n3, bypass_frame),
            joint_frame_transport(n3, bypass_frame, ident3_raw),
            joint_boost_transport(n3, bypass_frame, 2),
            missing_terms_discrepancy(n3, bypass_frame, ident3_raw),
            boost_missing_terms_discrepancy(n3, bypass_frame, 2),
        )
        for res in calls:
            assert isinstance(res, Err) and res.is_refusal()
            assert res.error.code == "INVALID_RATIONAL"


def test_bytearray_and_memoryview_sequences_fail_closed_rop() -> None:
    """Invariant: bytearray/memoryview buffers are not coerced into int matrix/term entries."""
    id3 = ObserverFrameTerm.identity(3).value  # type: ignore[union-attr]
    id4 = ObserverFrameTerm.identity(4).value  # type: ignore[union-attr]
    n3 = _n3_matrix()
    ident4 = [[1 if r == c else 0 for c in range(4)] for r in range(4)]
    ident3 = [[1 if r == c else 0 for c in range(3)] for r in range(3)]

    byte_rows = [bytearray(b"abcd")] * 4
    mem_rows = [memoryview(b"abcd")] * 4
    so3_byte_rows = [
        bytearray(b"\x01\x00\x00"),
        bytearray(b"\x00\x01\x00"),
        bytearray(b"\x00\x00\x01"),
    ]
    so3_mem_rows = [memoryview(row) for row in so3_byte_rows]

    for bad_rows in (byte_rows, mem_rows):
        for res in (
            observer_covariant_pairing(bad_rows, id4),  # type: ignore[arg-type]
            joint_frame_transport(bad_rows, id4, ident4),  # type: ignore[arg-type]
            joint_boost_transport(bad_rows, id4, 2),  # type: ignore[arg-type]
            ObserverFrameTerm.create(bad_rows),  # type: ignore[arg-type]
        ):
            assert isinstance(res, Err) and res.is_refusal()
            assert res.error.code == "INVALID_MATRIX_SHAPE"

    for bad_outer in (bytearray(b"abcd"), memoryview(b"abcd")):
        res_outer = observer_covariant_pairing(bad_outer, id4)  # type: ignore[arg-type]
        assert isinstance(res_outer, Err) and res_outer.is_refusal()
        assert res_outer.error.code == "INVALID_MATRIX"

    for bad_so3 in (so3_byte_rows, so3_mem_rows):
        so3_res = verify_so3_frame_matrix(bad_so3)  # type: ignore[arg-type]
        assert isinstance(so3_res, Err) and so3_res.is_refusal()
        assert so3_res.error.code == "INVALID_SO3_SHAPE"

    for bad_terms in (bytearray(b"term"), memoryview(b"term")):
        id_err = ObserverFrameTerm.identity(3, holds_on=bad_terms)  # type: ignore[arg-type]
        create_err = ObserverFrameTerm.create(ident3, holds_on=bad_terms)  # type: ignore[arg-type]
        bypass_terms = ObserverFrameTerm(
            frame=id3.frame,
            inverse_frame=id3.inverse_frame,
            holds_on=bad_terms,  # type: ignore[arg-type]
        )
        pairing_err = observer_covariant_pairing(n3, bypass_terms)
        for res in (id_err, create_err, pairing_err):
            assert isinstance(res, Err) and res.is_refusal()
            assert res.error.code == "MISSING_OBSERVER_TERMS"


def test_huge_rational_exponent_safe_string_conversion() -> None:
    """Invariant: huge rational values ('1e5000', 10**5000) succeed without int_max_str_digits."""
    id3 = ObserverFrameTerm.identity(3).value  # type: ignore[union-attr]
    id4 = ObserverFrameTerm.identity(4).value  # type: ignore[union-attr]
    n3 = _n3_matrix()
    n4 = _n4_matrix()

    res3 = joint_boost_transport(n3, id3, "1e5000")
    assert isinstance(res3, Ok)
    assert res3.value.is_invariant is True
    assert res3.value.pairing_before == Fraction(2)
    assert res3.value.pairing_after == Fraction(2)
    assert res3.value.boost_parameter == Fraction(10**5000, 1)
    assert res3.value.supplies_terms == (
        f"lorentz_boost(rational_bits({(10**5000).bit_length()},1))",
    )
    res3_dict = res3.value.to_dict()
    assert res3_dict["is_invariant"] is True
    assert res3_dict["pairing_after"] == "2"
    assert res3_dict["boost_parameter"] == f"rational_bits({(10**5000).bit_length()},1)"

    res4 = joint_boost_transport(n4, id4, Fraction(10**5000, 1))
    assert isinstance(res4, Ok)
    assert res4.value.is_invariant is True
    assert res4.value.to_dict()["is_invariant"] is True

    huge_frame = ObserverFrameTerm.create([["1e5000", 0, 0], [0, 1, 0], [0, 0, 1]])
    assert isinstance(huge_frame, Ok)
    assert "rational_bits(" in str(huge_frame.value.to_dict()["frame"])

    huge_rep = evaluate_missing_terms_discrepancy(
        [["1e5000", 0, 0], [0, 0, 0], [0, 0, 0]],
        id3,
        [[2, 0, 0], [0, 1, 0], [0, 0, 1]],
    )
    assert isinstance(huge_rep, Ok)
    assert huge_rep.value.to_dict()["discrepancy"] == "0"

    neg_huge_boost = joint_boost_transport(n3, id3, "-1e5000")
    assert isinstance(neg_huge_boost, Err) and neg_huge_boost.is_refusal()
    assert neg_huge_boost.error.code == "NONPOSITIVE_BOOST"


def test_backward_compatibility_and_lean4_constants_parity() -> None:
    """Invariant: existing 5 functions remain intact and numerical values match Lean 4 theorems."""
    so3 = frame_dependence_of_entrywise_l1()
    assert so3["entrywise_l1_before"] == "2"
    assert so3["entrywise_l1_after_frame_rotation"] == "14/5"

    nogo = lorentz_homogeneous_norm_witness()
    assert nogo["status"] == "CHECKED_EXACT_WITNESS"
    assert nogo["checks_passed"] == 2

    assert verify_so3_frame_matrix(_q3_so3_matrix()).is_ok()
    assert lorentz_boost_matrix(2, dimension=4).is_ok()
    assert validate_lorentz_norm_contract(
        coefficients="lorentz_lie_algebra",
        frame_change="conjugation",
        zero_separation=True,
        homogeneity=1,
        frame_behavior="observer_relative",
    ).is_ok()

    # Exact parity with GR002/ObserverCovariantPairing.lean theorems:
    # 1. so3_rotation_missing_terms_discrepancy_eq: 2 vs 14/5 -> 4/5
    id3 = ObserverFrameTerm.identity(3).value  # type: ignore[union-attr]
    so3_rep = evaluate_missing_terms_discrepancy(
        _a3_so3_matrix(),
        id3,
        _q3_so3_matrix(),
    )
    assert isinstance(so3_rep, Ok)
    assert so3_rep.value.transported_pairing == Fraction(2)
    assert so3_rep.value.untransported_pairing == Fraction(14, 5)
    assert so3_rep.value.discrepancy == Fraction(4, 5)

    # 2. boost3_missing_terms_discrepancy_eq: 2 vs 4 -> 2
    b3_rep = boost_missing_terms_discrepancy(_n3_matrix(), id3, 2)
    assert isinstance(b3_rep, Ok) and b3_rep.value == Fraction(2)

    # 3. missing_terms_discrepancy_eq: N4 under B4Param(t) -> 2*t vs 2, discrepancy 2*|t-1|
    id4 = ObserverFrameTerm.identity(4).value  # type: ignore[union-attr]
    for t in (Fraction(1, 3), Fraction(1), Fraction(5, 2)):
        b4_res = joint_boost_transport(_n4_matrix(), id4, t)
        b4_disc = boost_missing_terms_discrepancy(_n4_matrix(), id4, t)
        assert isinstance(b4_res, Ok) and isinstance(b4_disc, Ok)
        assert b4_res.value.pairing_after == Fraction(2)
        assert b4_disc.value == 2 * abs(t - 1)
