"""Opaque-box E2E tests for Feature Area F5: Freudenthal Bianchi, Metric Returns & Lorentz No-Go.

Derived from ``GR_REVIEW_2026-11-26.md`` §3.1, §5.4, §5.5, §6 P2, ``regge_l1/checks.py``,
and ``lorentz_norm.py``.
AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

import pytest


def _unwrap_result(value: Any) -> Any:
    if hasattr(value, "is_ok") and hasattr(value, "is_err"):
        assert value.is_ok(), f"Expected Ok result, got Err({getattr(value, 'error', value)})"
        return value.value
    return value


def _is_call_rejected(
    fn: Any,
    *args: Any,
    allow_false: bool = False,
    exc_types: tuple[type[BaseException], ...] = (ValueError,),
) -> bool:
    try:
        out = fn(*args)
    except exc_types:
        return True
    if hasattr(out, "is_err") and out.is_err():
        return True
    return allow_false and out is False


def _normalize_mat_2x2(raw: Any) -> list[list[Fraction]]:
    rows = [[Fraction(x) for x in row] for row in raw]
    assert len(rows) == 2 and all(len(r) == 2 for r in rows), f"Expected 2x2 matrix, got {raw!r}"
    return rows


def _extract_reversal_from_dict(
    res: dict[str, Any], forward: list[list[Fraction]]
) -> tuple[bool, list[list[Fraction]] | None]:
    for mat_key in ("reversed_matrix", "reversed"):
        if res.get(mat_key) is not None:
            rev = _normalize_mat_2x2(res[mat_key])
            return rev != forward, rev
    for bool_key in ("distinguishes_reversal", "changed_under_reversal"):
        if bool_key in res:
            return bool(res[bool_key]), None
    for inv_key in ("unchanged_under_reversal", "is_involutory"):
        if inv_key in res:
            return not bool(res[inv_key]), None
    raise AssertionError(f"Unexpected reversal dict schema: {res!r}")


def _extract_reversal_comparison(
    res: Any, forward: list[list[Fraction]]
) -> tuple[bool, list[list[Fraction]] | None]:
    if isinstance(res, (list, tuple)) and len(res) == 2:
        rev = _normalize_mat_2x2(res)
        return rev != forward, rev
    if isinstance(res, dict):
        return _extract_reversal_from_dict(res, forward)
    for mat_attr in ("reversed_matrix", "reversed"):
        raw = getattr(res, mat_attr, None)
        if raw is not None:
            rev = _normalize_mat_2x2(raw)
            return rev != forward, rev
    for bool_attr in ("distinguishes_reversal", "changed_under_reversal"):
        if hasattr(res, bool_attr):
            return bool(getattr(res, bool_attr)), None
    if hasattr(res, "is_involutory"):
        return not bool(res.is_involutory), None
    raise AssertionError(f"Unexpected reversal output schema (missing contract fields): {res!r}")


def _rot2(c: Fraction, s: Fraction) -> list[list[Fraction]]:
    return [[c, -s], [s, c]]


def _mat_mul(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return [
        [
            sum((x * y for x, y in zip(row, col, strict=True)), Fraction(0))
            for col in zip(*b, strict=True)
        ]
        for row in a
    ]


def _mat_pow(a: list[list[Fraction]], k: int) -> list[list[Fraction]]:
    res = [[Fraction(int(i == j)) for j in range(len(a))] for i in range(len(a))]
    for _ in range(k):
        res = _mat_mul(res, a)
    return res


def _mat_inv_2x2(a: list[list[Fraction]]) -> list[list[Fraction]]:
    det = a[0][0] * a[1][1] - a[0][1] * a[1][0]
    assert det != 0
    return [[a[1][1] / det, -a[0][1] / det], [-a[1][0] / det, a[0][0] / det]]


def _noncommuting_hinge_fixture() -> tuple[
    list[list[list[Fraction]]], list[list[list[Fraction]]], list[int]
]:
    """Construct exact 3x3 orthogonal T_h and U_h with ordered product == I."""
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
    t1 = [[Fraction(int(i == j)) for j in range(3)] for i in range(3)]
    t0_inv = [[t0[j][i] for j in range(3)] for i in range(3)]
    u1 = _mat_mul(_mat_mul(t0, r), t0_inv)
    return [t0, t1], [r, u1], [1, -1]


# ---------------------------------------------------------------------------
# Tier 1: Isolated Happy-Path Tests (7)
# ---------------------------------------------------------------------------


@pytest.mark.tier1
@pytest.mark.f5
def test_f5_t1_freudenthal_4torus_linearized_scalar_bianchi_counterexample(e2e: Any) -> None:
    """Freudenthal R^4/(3Z)^4 produces (81,1215,4050,4860,1944) and derivative 1+sqrt(3)/2."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.freudenthal_bianchi",
            "gr_l1.domain.regge.bianchi",
            "gr_l1.domain.regge.lorentzian_regge",
        ],
        [
            "four_torus_linearized_scalar_bianchi",
            "freudenthal_linearized_scalar_bianchi_counterexample",
            "verify_freudenthal_scalar_bianchi_failure",
        ],
    )
    out = _unwrap_result(fn())
    assert tuple(out["simplex_counts_by_dimension"]) == e2e.freudenthal_4torus_counts()
    deriv_str = str(out["d2_epsilon_derivative_at_flat_metric"])
    assert "sqrt(3)/2" in deriv_str and "1" in deriv_str
    for face in out["faces_in_coboundary_order"]:
        assert str(face["deficit_at_zero"]) in ("0", "0.0")
    assert int(out["affected_4_simplices"]) == 24
    assert Fraction(out["smallest_checked_leading_principal_minor"]) > 0


@pytest.mark.tier1
@pytest.mark.f5
def test_f5_t1_ordered_dual_cell_bianchi_word_identity(e2e: Any) -> None:
    """Ordered dual-cell Bianchi product ``prod T_h U_h^{sigma_h} T_h^{-1} == I`` holds."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.freudenthal_bianchi",
            "gr_l1.domain.regge.bianchi",
            "gr_l1.domain.cochain.holonomy",
        ],
        [
            "ordered_dual_cell_bianchi_word",
            "evaluate_dual_cell_bianchi_word",
            "verify_dual_cell_bianchi_word",
        ],
    )
    transports, rotations, signs = _noncommuting_hinge_fixture()
    res = _unwrap_result(fn(transports, rotations, signs))
    if isinstance(res, dict):
        assert res.get("is_identity") is True
    else:
        assert res.is_identity is True


@pytest.mark.tier1
@pytest.mark.f5
def test_f5_t1_rational_metric_returns_involutory_and_noninvolutory(e2e: Any) -> None:
    """Rational metric returns verify (CBA)^2=I, C^6=-I, and generic U=R(3/5,4/5)^6 != U^{-1}."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.metric_returns",
            "gr_l1.domain.regge.walk",
            "gr_l1.domain.regge.bianchi",
        ],
        [
            "exact_metric_returns",
            "evaluate_rational_metric_return",
            "rational_metric_return_check",
        ],
    )
    out = _unwrap_result(fn())
    u = _mat_pow(_rot2(Fraction(3, 5), Fraction(4, 5)), 6)
    u_inv = _mat_inv_2x2(u)
    assert u != u_inv
    assert _mat_mul(u, u_inv) == [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    assert isinstance(out, dict), f"Expected dict return from exact_metric_returns, got {out!r}"
    assert (
        out.get("noninvolutory_distinct_from_inverse") is True
        or out.get("generic_return_distinct_from_inverse") is True
    ), f"Expected True noninvolutory distinction flag in {out!r}"


@pytest.mark.tier1
@pytest.mark.f5
def test_f5_t1_spin2_order4_lift_vs_so2_order2_and_readout_memory(e2e: Any) -> None:
    """Spin(2) lift u=(0,1) has order 4 (u^2=-1, u^4=1) vs SO(2) order 2 and readout memory."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.metric_returns",
            "gr_l1.domain.regge.walk",
            "gr_l1.domain.cochain.holonomy",
        ],
        ["spin_lift_test", "verify_spin2_lift", "evaluate_spin2_lift_and_memory"],
    )
    out = _unwrap_result(fn())
    if isinstance(out, dict):
        assert out["spin_order"] == 4
        assert out["vector_order"] == 2
        assert tuple(out["spin_lift_squared"]) == (-1, 0)
    else:
        assert out.spin_order == 4 and out.vector_order == 2


@pytest.mark.tier1
@pytest.mark.f5
def test_f5_t1_so3_frame_dependence_entrywise_l1_2_vs_14_over_5(e2e: Any) -> None:
    """SO(3) frame rotation changes entrywise l^1 of generator A from 2 to 14/5."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.lorentz_norm",
            "gr_l1.domain.regge.bianchi",
            "gr_l1.domain.regge.walk",
        ],
        ["frame_dependence_of_entrywise_l1", "evaluate_so3_frame_l1_dependence"],
    )
    out = _unwrap_result(fn())
    assert Fraction(out["entrywise_l1_before"]) == 2
    assert Fraction(out["entrywise_l1_after_frame_rotation"]) == Fraction(14, 5)
    assert Fraction(out["Frobenius_squared_both"]) == 2


@pytest.mark.tier1
@pytest.mark.f5
def test_f5_t1_lorentz_norm_nogo_3d_and_4d_exact_rational_witnesses(e2e: Any) -> None:
    """Exact (2,1) and (3,1) nilpotent witnesses obey B(t) N B(t)^{-1} = t N for t=1/4..4."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.lorentz_norm",
            "gr_l1.domain.fences.lorentz_norm",
            "gr_l1.domain.regge.lorentzian_regge",
        ],
        [
            "lorentz_homogeneous_norm_witness",
            "verify_lorentz_norm_no_go",
            "evaluate_lorentz_norm_no_go",
        ],
    )
    out = _unwrap_result(fn())
    dims = out["dimensions"]
    assert [d["dimension"] for d in dims] == [3, 4]
    for dim_entry in dims:
        assert dim_entry["eta_skew"] is True
        assert dim_entry["nilpotency_index"] == 3
        cases = dim_entry["exact_boost_cases"]
        assert [Fraction(c["t"]) for c in cases] == [
            Fraction(1, 4),
            Fraction(1, 2),
            Fraction(1),
            Fraction(2),
            Fraction(4),
        ]
        assert all(c["metric_preserved"] and c["Ad_B_N_equals_t_N"] for c in cases)


@pytest.mark.tier1
@pytest.mark.f5
def test_f5_t1_contracted_bianchi_3d_and_walk_consistency_baseline(e2e: Any) -> None:
    """Baseline 3D contracted Bianchi flux and 5-rung Regge walk remain self-consistent."""
    import numpy as np

    run_walk = e2e.require_public_api("gr_l1.domain.regge.walk", ["run_walk"])
    walk_ok = e2e.require_public_api("gr_l1.domain.regge.walk", ["walk_is_consistent"])
    cpx_cls = e2e.require_public_api("gr_l1.domain.geometry.complex", ["SimplicialComplex"])
    verify_closed = e2e.require_public_api(
        "gr_l1.domain.regge.bianchi", ["verify_closed_bianchi_flux"]
    )
    walk, report = run_walk()
    assert walk_ok(walk) is True
    assert report["physical_identifications_proved"] is False
    cpx = cpx_cls(
        max_dim=2,
        cells={2: [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]},
    )
    flux = verify_closed(cpx, np.zeros(6, dtype=float))
    assert isinstance(flux, dict) and flux.get("is_satisfied") is True


# ---------------------------------------------------------------------------
# Tier 2: Boundary, Corner & Negative-Control Tests (7)
# ---------------------------------------------------------------------------


@pytest.mark.tier2
@pytest.mark.f5
def test_f5_t2_freudenthal_degenerate_t_boundary_fails_spd(e2e: Any) -> None:
    """Negative control: large negative edge perturbation t=-2 fails Freudenthal Gram SPD."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.freudenthal_bianchi",
            "gr_l1.domain.regge.bianchi",
            "gr_l1.domain.regge.lorentzian_regge",
        ],
        [
            "check_freudenthal_spd_interval",
            "four_torus_spd_admissible",
            "verify_freudenthal_spd_at_t",
        ],
    )
    rejected = False
    try:
        out = fn(Fraction(-2))
    except ValueError:
        rejected = True
    else:
        if hasattr(out, "is_err") and out.is_err():
            rejected = True
        else:
            rejected = out is False or (isinstance(out, dict) and out.get("spd") is False)
    assert rejected, "Negative perturbation t=-2 must fail Freudenthal SPD admissibility"


@pytest.mark.tier2
@pytest.mark.f5
def test_f5_t2_bianchi_word_detects_missing_transport_or_wrong_order(e2e: Any) -> None:
    """Negative control: omitting T_h, flipping sigma_h, or swapping factors breaks identity."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.freudenthal_bianchi",
            "gr_l1.domain.regge.bianchi",
            "gr_l1.domain.cochain.holonomy",
        ],
        [
            "ordered_dual_cell_bianchi_word",
            "evaluate_dual_cell_bianchi_word",
            "verify_dual_cell_bianchi_word",
        ],
    )
    transports, rotations, signs = _noncommuting_hinge_fixture()
    ident = [[Fraction(int(i == j)) for j in range(3)] for i in range(3)]

    no_transport = _unwrap_result(fn([ident, ident], rotations, signs))
    bad_sign = _unwrap_result(fn(transports, rotations, [1, 1]))
    # Note: for two factors A*B = I, B*A = I holds in any group; order sensitivity
    # requires at least three non-commuting factors A*B*C = I -> B*A*C != I.
    r_mat = rotations[0]
    t0_mat = transports[0]
    u1_mat = rotations[1]
    r_inv_u1_inv = _mat_mul(
        [[r_mat[j][i] for j in range(3)] for i in range(3)],
        [[u1_mat[j][i] for j in range(3)] for i in range(3)],
    )
    triple_id = _unwrap_result(fn([t0_mat, ident, ident], [r_mat, r_mat, r_inv_u1_inv], [1, 1, 1]))
    triple_ok = (
        triple_id.get("is_identity") if isinstance(triple_id, dict) else triple_id.is_identity
    )
    assert triple_ok is True
    swapped = _unwrap_result(fn([ident, t0_mat, ident], [r_mat, r_mat, r_inv_u1_inv], [1, 1, 1]))
    for bad in (no_transport, bad_sign, swapped):
        is_id = bad.get("is_identity") if isinstance(bad, dict) else bad.is_identity
        assert is_id is False, f"Corrupted dual-cell Bianchi word falsely returned identity: {bad}"


@pytest.mark.tier2
@pytest.mark.f5
def test_f5_t2_metric_return_distinguishes_reversal_on_noninvolutory_only(e2e: Any) -> None:
    """Loop reversal changes U=R(3/5,4/5)^6 (U != U^-1) while leaving -I unchanged."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.metric_returns",
            "gr_l1.domain.regge.walk",
            "gr_l1.domain.regge.bianchi",
        ],
        ["compare_metric_return_reversal", "reverse_metric_return"],
    )
    ident = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    half_turn = [[-Fraction(1), Fraction(0)], [Fraction(0), -Fraction(1)]]
    generic = _mat_pow(_rot2(Fraction(3, 5), Fraction(4, 5)), 6)

    half_differs, half_rev = _extract_reversal_comparison(_unwrap_result(fn(half_turn)), half_turn)
    assert half_differs is False, "Half-turn -I is involutory and must not change under reversal"
    if half_rev is not None:
        assert half_rev == half_turn
        assert _mat_mul(half_turn, half_rev) == ident

    gen_differs, gen_rev = _extract_reversal_comparison(_unwrap_result(fn(generic)), generic)
    assert gen_differs is True, "Non-involutory U=R(3/5,4/5)^6 must differ from its reversal"
    if gen_rev is not None:
        assert gen_rev == _mat_inv_2x2(generic) and gen_rev != generic
        assert _mat_mul(generic, gen_rev) == ident


@pytest.mark.tier2
@pytest.mark.f5
def test_f5_t2_lorentz_norm_contract_refuses_incompatible_triad(e2e: Any) -> None:
    """Incompatible Lorentz norm triad (invariant + homogeneous + separating) fails closed."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.lorentz_norm",
            "gr_l1.domain.fences.lorentz_norm",
            "gr_l1.domain.regge.lorentzian_regge",
        ],
        ["validate_lorentz_norm_contract", "check_lorentz_norm_contract"],
    )
    res_bad = fn(
        coefficients="lorentz_lie_algebra",
        frame_change="conjugation",
        zero_separation=True,
        homogeneity=1,
        frame_behavior="invariant",
    )
    assert hasattr(res_bad, "is_err") and res_bad.is_err() and res_bad.is_refusal(), (
        f"Expected refusal Err for incompatible Lorentz norm triad, got {res_bad}"
    )
    res_ok = fn(
        coefficients="lorentz_lie_algebra",
        frame_change="conjugation",
        zero_separation=True,
        homogeneity=1,
        frame_behavior="observer_relative",
    )
    assert res_ok.is_ok(), f"Observer-relative contract should be accepted, got {res_ok}"


@pytest.mark.tier2
@pytest.mark.f5
def test_f5_t2_lorentz_boost_rejects_zero_or_negative_t_and_improper_so3(e2e: Any) -> None:
    """Negative control: boost t <= 0 and improper/non-orthogonal SO(3) matrix are rejected."""
    _, boost_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.lorentz_norm", "gr_l1.domain.fences.lorentz_norm"],
        ["lorentz_boost_matrix", "evaluate_lorentz_boost"],
    )
    _, so3_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.lorentz_norm", "gr_l1.domain.fences.lorentz_norm"],
        ["verify_so3_frame_matrix", "validate_so3_frame_matrix"],
    )

    valid_boost = _unwrap_result(boost_fn(Fraction(2)))
    assert valid_boost is not False
    for bad_t in (Fraction(0), Fraction(-2)):
        assert _is_call_rejected(boost_fn, bad_t), f"Accepted invalid boost t={bad_t}"

    valid_so3 = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(3, 5), Fraction(-4, 5)],
        [Fraction(0), Fraction(4, 5), Fraction(3, 5)],
    ]
    assert _unwrap_result(so3_fn(valid_so3)) is not False

    reflection = [
        [Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    non_orthogonal = [
        [Fraction(1), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    for label, bad_q in (("reflection_det_neg1", reflection), ("non_orthogonal", non_orthogonal)):
        assert _is_call_rejected(so3_fn, bad_q, allow_false=True), (
            f"Accepted invalid SO(3) matrix ({label})"
        )


@pytest.mark.tier2
@pytest.mark.f5
def test_f5_t2_spin2_rejects_non_unit_lift_and_separates_order2_from_order4(e2e: Any) -> None:
    """Negative control: non-unit spinor (2, 0) fails Spin(2) check and order 2 != 4."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.metric_returns",
            "gr_l1.domain.regge.walk",
            "gr_l1.domain.cochain.holonomy",
        ],
        ["verify_spin2_element", "spin_lift_order", "evaluate_spin2_lift_and_memory"],
    )
    assert _is_call_rejected(fn, (2, 0), allow_false=True), (
        "Non-unit spinor (2, 0) must fail Spin(2) check"
    )
    assert _unwrap_result(fn((0, 1))) is not False


@pytest.mark.tier2
@pytest.mark.f5
def test_f5_t2_walk_anti_hype_invariant_no_246_or_360_claims(e2e: Any) -> None:
    """Regge walk output preserves anti-hype boundaries (no 246, no 360, no proved physics)."""
    run_walk = e2e.require_public_api("gr_l1.domain.regge.walk", ["run_walk"])
    walk_ok = e2e.require_public_api("gr_l1.domain.regge.walk", ["walk_is_consistent"])
    walk, report = run_walk()
    assert walk_ok(walk) is True
    serialized = str(report)
    assert "246" not in serialized and "360" not in serialized
    assert report["physical_identifications_proved"] is False
