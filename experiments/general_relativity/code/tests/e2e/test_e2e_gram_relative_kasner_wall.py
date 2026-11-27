"""Opaque-box E2E tests for Feature Area F6: Gram Schur, Relative Extension/SNF, Kasner & Wall.

Derived from ``GR_REVIEW_2026-11-26.md`` §§3.2–3.4, §5.2–5.3, §5.6, §6 P5/P6/P8,
``gram_audit.py``, ``scaling_spectral/checks.py``, ``wall/checks.py``, and ``PROJECT.md``.
AuthorityEffect: None.
"""

from __future__ import annotations

import math
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from typing import Any

import pytest


def _unwrap_result(value: Any) -> Any:
    if hasattr(value, "is_ok") and hasattr(value, "is_err"):
        assert value.is_ok(), f"Expected Ok result, got Err({getattr(value, 'error', value)})"
        return value.value
    return value


def _dot_gram(vectors: list[list[Fraction]]) -> list[list[Fraction]]:
    return [
        [sum((x * y for x, y in zip(a, b, strict=True)), Fraction(0)) for b in vectors]
        for a in vectors
    ]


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


def _call_kasner_checked(
    e2e: Any, fn: Any, exponents: tuple[Fraction, ...], t: Fraction
) -> Any:
    try:
        return fn(exponents=exponents, t=t)
    except TypeError:
        _, v_fn = e2e.require_module_any(
            ["gr_l1.domain.regge.kasner", "gr_l1.domain.regge.lorentzian_regge"],
            ["evaluate_kasner_jet", "validate_kasner_exponents"],
        )
        return v_fn(exponents, t)


# ---------------------------------------------------------------------------
# Tier 1: Isolated Happy-Path Tests (11)
# ---------------------------------------------------------------------------


@pytest.mark.tier1
@pytest.mark.f6
def test_f6_t1_gram_completeness_singular_gpp_and_reordering(e2e: Any) -> None:
    """Exact rational ``gram_residual`` handles singular G_PP and basis reordering."""
    _, gram_fn = e2e.require_module_any(
        [
            "gr_l1.domain.solvers.gram_audit",
            "gr_l1.domain.cochain.gram_audit",
            "gr_l1.domain.regge.gram_audit",
            "gr_l1.application.solvers.gram_audit",
        ],
        ["gram_residual"],
    )
    payload = e2e.singular_gram_example_payload()
    incomplete = _unwrap_result(gram_fn(payload["gram"], payload["product_count"]))
    assert incomplete["rank_product"] == 2
    assert incomplete["rank_total"] == 3
    assert incomplete["additional_independent_directions"] == 1
    assert incomplete["complete_for_supplied_connected_preparations"] is False
    assert incomplete["residual_gram"] == [["0", "0", "0"], ["0", "1", "2"], ["0", "2", "4"]]

    products = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(1), Fraction(0)],
    ]
    fillings = [
        [Fraction(2), Fraction(1), Fraction(0)],
        [Fraction(2), Fraction(1), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(2)],
    ]
    complete = _unwrap_result(gram_fn(_dot_gram(products + fillings[:1]), 3))
    assert complete["residual_gram"] == [["0"]]
    assert complete["complete_for_supplied_connected_preparations"] is True

    reordered_vecs = [products[2], products[0], products[1]] + fillings
    reordered = _unwrap_result(gram_fn(_dot_gram(reordered_vecs), 3))
    assert reordered["residual_gram"] == incomplete["residual_gram"]


@pytest.mark.tier1
@pytest.mark.f6
def test_f6_t1_relative_triangle_attachment_and_connecting_class(e2e: Any) -> None:
    """Hollow -> filled triangle drops H^1 1->0 while Phi=1 and d_1(omega)=1 persists."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.cochain.relative_extension",
            "gr_l1.domain.cochain.l1_functor",
            "gr_l1.domain.geometry.finite_cochain_complex",
        ],
        ["triangle_attachment", "relative_triangle_attachment", "check_triangle_attachment"],
    )
    out = _unwrap_result(fn())
    assert out["dim_H1_before"] == 1
    assert out["dim_H1_after"] == 0
    assert out["phi_before"] == 1
    assert out["phi_after_face_attachment"] == 1
    assert out["d1_witness_after_attachment"] == 1


@pytest.mark.tier1
@pytest.mark.f6
def test_f6_t1_restriction_contractivity_and_compositional_loss_cocycle(e2e: Any) -> None:
    """``Phi_K(i* w') <= Phi_{K'}(w')`` and ``L_{G o F}(w) == L_F(w) + L_G(F w)`` hold."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.cochain.relative_extension",
            "gr_l1.domain.cochain.l1_functor",
            "gr_l1.domain.geometry.finite_cochain_complex",
        ],
        ["verify_restriction_contractivity_and_loss", "coarse_loss", "loss_cocycle"],
    )
    out = _unwrap_result(fn())
    if isinstance(out, dict) and "phi_before" in out:
        assert out["phi_before"] == 2 and out["phi_after"] == 0
    else:
        assert bool(out) is True


@pytest.mark.tier1
@pytest.mark.f6
def test_f6_t1_integral_snf_distinguishes_z4_from_z2_plus_z2(e2e: Any) -> None:
    """Integral Smith Normal Form separates [[2,0],[1,2]] (Z/4) from [[2,0],[0,2]] (Z/2+Z/2)."""
    _, snf_fn = e2e.require_module_any(
        [
            "gr_l1.domain.cochain.relative_extension",
            "gr_l1.domain.geometry.finite_cochain_complex",
            "gr_l1.domain.cochain.l1_functor",
        ],
        ["snf_invariants_2x2", "integral_extensions"],
    )
    a = _unwrap_result(snf_fn([[2, 0], [1, 2]]))
    b = _unwrap_result(snf_fn([[2, 0], [0, 2]]))
    if isinstance(a, dict):
        assert a["nonsplit_Smith_invariants"] == [1, 4]
        assert a["split_Smith_invariants"] == [2, 2]
    else:
        assert list(a) == [1, 4]
        assert list(b) == [2, 2]


@pytest.mark.tier1
@pytest.mark.f6
def test_f6_t1_graded_tensor_sign_minus_one_to_p_gives_d_squared_zero(e2e: Any) -> None:
    """Graded tensor differential (-1)^p yields D^2 == 0 while unsigned yields D^2[3][0] == 2."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.cochain.relative_extension",
            "gr_l1.domain.cochain.l1_functor",
            "gr_l1.domain.geometry.finite_cochain_complex",
        ],
        ["tensor_sign", "check_graded_tensor_sign"],
    )
    out = _unwrap_result(fn())
    assert out["unsigned_D_squared"][3][0] == 2
    assert all(x == 0 for row in out["graded_D_squared"] for x in row)


@pytest.mark.tier1
@pytest.mark.f6
def test_f6_t1_lattice_anisotropy_and_diffusive_propagation(e2e: Any) -> None:
    """Square-grid l^1 energy stays 1 vs 7/5 across n=1..16; diffusive h/dt == N."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.cochain.relative_extension",
            "gr_l1.domain.regge.scaling_anisotropy",
            "gr_l1.domain.cochain.l1_functor",
        ],
        ["lattice_anisotropy", "check_lattice_anisotropy"],
    )
    out = _unwrap_result(fn())
    rows = out["rows"]
    assert [int(r["n"]) for r in rows] == [1, 2, 4, 8, 16]
    for r in rows:
        assert Fraction(r["axis_energy"]) == Fraction(1)
        assert Fraction(r["rotated_energy"]) == Fraction(7, 5)


@pytest.mark.tier1
@pytest.mark.f6
def test_f6_t1_kasner_curved_vacuum_benchmark(e2e: Any) -> None:
    """Kasner metric (2/3, 2/3, -1/3) at t=1 gives Ricci == 0 and Kretschmann == 64/27."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.kasner",
            "gr_l1.domain.regge.lorentzian_regge",
            "gr_l1.domain.regge.alpha_wall",
        ],
        ["curved_vacuum_test", "evaluate_kasner_vacuum_jet", "kasner_vacuum_benchmark"],
    )
    out = _unwrap_result(fn())
    assert [Fraction(x) for x in out["kasner_exponents"]] == [
        Fraction(2, 3),
        Fraction(2, 3),
        Fraction(-1, 3),
    ]
    assert all(Fraction(x) == 0 for row in out["ricci"] for x in row)
    assert int(out["nonzero_lower_riemann_components"]) > 0
    assert Fraction(out["kretschmann"]) == Fraction(64, 27)


@pytest.mark.tier1
@pytest.mark.f6
def test_f6_t1_rhombus_alpha_wall_boundary_turning_2pi(e2e: Any) -> None:
    """Equilateral rhombus wall n=1..20 gives 2*pi total with boundary turning vs (2+4n)*pi."""
    _, fn = e2e.require_module_any(
        ["gr_l1.domain.regge.alpha_wall", "gr_l1.domain.regge.deficit_hexwall"],
        ["rhombus_wall", "rhombus_wall_turning_report"],
    )
    for n in (1, 2, 3, 5, 10, 20):
        out = _unwrap_result(fn(n))
        assert out["euler_characteristic"] == 1
        assert Fraction(out["intrinsic_deficit_over_pi"]) == 0
        assert Fraction(out["correct_total_with_boundary_over_pi"]) == 2
        assert Fraction(out["naive_2pi_at_every_vertex_total_over_pi"]) == 2 + 4 * n


@pytest.mark.tier1
@pytest.mark.f6
def test_f6_t1_c0_flat_ray_and_fixed_theta_phase_closure(e2e: Any) -> None:
    """Exact c=0 ray minimizes at 0 for all t; fixed theta=2*pi/3 allows sum(q)=3 != 0."""
    exact_lp = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["exact_rational_l1_quotient"]
    )
    d0 = [[-1, 1, 0], [0, -1, 1], [1, 0, -1]]
    for t in (Fraction(-7, 3), Fraction(0), Fraction(1), Fraction(4, 7)):
        res = exact_lp([t, -2 * t, t], d0)
        assert res.primal_obj == 0 and res.is_closed is True

    _, pc_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.alpha_wall", "gr_l1.domain.regge.deficit_hexwall"],
        ["phase_closure_counterexample"],
    )
    pc = _unwrap_result(pc_fn())
    assert int(pc["sum_charges"]) == 3
    assert Fraction(pc["product_phase_turns"]).denominator == 1


@pytest.mark.tier1
@pytest.mark.f6
def test_f6_t1_ponzano_regge_radical_and_j80_exterior_convention(e2e: Any) -> None:
    """wigner_6j_exact(1,1,1,1,1,1)==1/6 and j=80 exterior phase < 2e-5."""
    w6j = e2e.require_public_api("gr_l1.domain.regge.ponzano_regge_6j", ["wigner_6j_exact"])
    assert w6j(1, 1, 1, 1, 1, 1) == Fraction(1, 6)
    _, pr_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.ponzano_regge", "gr_l1.domain.regge.ponzano_regge_6j"],
        ["ponzano_regge_convention", "evaluate_roberts_exterior_convention"],
    )
    out = _unwrap_result(pr_fn())
    j80 = next(row for row in out["asymptotic_examples"] if int(row["j"]) == 80)
    assert float(j80["exterior_plus_pi4_error"]) < 2e-5
    assert float(j80["interior_plus_pi4_error"]) > 0.9


@pytest.mark.tier1
@pytest.mark.f6
def test_f6_t1_partial_delta4_wdw_normalization_51_8061411(e2e: Any) -> None:
    """Regular ∂Δ⁴ has 4 edges/vertex and ||H_perp||_1 == 20*(2*pi - 3*arccos(1/3)) ~ 51.8061411."""
    curv_fn = e2e.require_public_api(
        "gr_l1.application.regge.wdw_constraint", ["compute_discrete_scalar_curvature"]
    )
    ham_fn = e2e.require_public_api(
        "gr_l1.application.regge.wdw_constraint", ["build_hamiltonian_scalar_constraint"]
    )
    vertices = list(range(5))
    edges = list(combinations(vertices, 2))
    tets = list(combinations(vertices, 4))
    eps_val = 2.0 * math.pi - 3.0 * math.acos(1.0 / 3.0)
    lengths = {e: 1.0 for e in edges}
    deficits = {e: eps_val for e in edges}
    momenta = {e: 0.0 for e in edges}
    h_map = ham_fn(vertices, edges, tets, lengths, momenta, dual_vertex_volume=1.0)
    total = 0.0
    for v in vertices:
        inc = [e for e in edges if v in e]
        assert len(inc) == 4
        r_v = curv_fn(v, inc, lengths, deficits, dual_volume=1.0)
        assert abs(r_v - (4.0 * eps_val)) < 1e-6, (
            f"Expected R(v)=4*(2pi-3acos(1/3))={4.0 * eps_val:.6f} per vertex, got {r_v:.6f}"
        )
        assert abs(h_map[v] - (-4.0 * eps_val)) < 1e-6, (
            f"Expected H_perp(v)=-4*(2pi-3acos(1/3))={-4.0 * eps_val:.6f} per vertex, "
            f"got {h_map[v]:.6f}"
        )
        total += abs(h_map[v])
    expected_total = 20.0 * eps_val
    assert abs(total - 51.8061411) < 1e-5
    assert abs(total - expected_total) < 1e-9


# ---------------------------------------------------------------------------
# Tier 2: Boundary, Corner & Negative-Control Tests (11)
# ---------------------------------------------------------------------------


@pytest.mark.tier2
@pytest.mark.f6
@pytest.mark.parametrize(
    ("bad_gram", "bad_p"),
    [
        ([[1.0, 0.0], [0.0, 1.0]], 1),
        ([[1, 2], [2, 1]], 1),
        ([[1, 1], [0, 1]], 1),
        ([[0, 1], [1, 1]], 1),
        ([[1, 0], [0, 1]], True),
        ([[1, 0], [0, 1]], -1),
        ([[1, 0], [0, 1]], 3),
    ],
    ids=["float", "indefinite", "asymmetric", "zero_pivot_offdiag", "bool_p", "neg_p", "gt_n_p"],
)
def test_f6_t2_gram_audit_rejects_floats_indefinite_asymmetric_zero_pivot(
    e2e: Any, bad_gram: list[list[Any]], bad_p: Any
) -> None:
    """``gram_residual`` rejects float, indefinite, asymmetric, zero-pivot, and bad p inputs."""
    _, gram_fn = e2e.require_module_any(
        [
            "gr_l1.domain.solvers.gram_audit",
            "gr_l1.domain.cochain.gram_audit",
            "gr_l1.domain.regge.gram_audit",
            "gr_l1.application.solvers.gram_audit",
        ],
        ["gram_residual"],
    )
    assert _is_call_rejected(gram_fn, bad_gram, bad_p), (
        f"Accepted invalid Gram input ({bad_gram}, {bad_p})"
    )


@pytest.mark.tier2
@pytest.mark.f6
def test_f6_t2_gram_edge_cases_p_zero_and_p_equals_n(e2e: Any) -> None:
    """``gram_residual`` handles boundary p=0 and p=n cleanly on valid PSD Gram."""
    _, gram_fn = e2e.require_module_any(
        [
            "gr_l1.domain.solvers.gram_audit",
            "gr_l1.domain.cochain.gram_audit",
            "gr_l1.domain.regge.gram_audit",
            "gr_l1.application.solvers.gram_audit",
        ],
        ["gram_residual"],
    )
    g = [[1, 0], [0, 2]]
    res0 = _unwrap_result(gram_fn(g, 0))
    assert res0["rank_product"] == 0
    assert res0["residual_gram"] == [["1", "0"], ["0", "2"]]
    assert res0["complete_for_supplied_connected_preparations"] is False

    res_n = _unwrap_result(gram_fn(g, 2))
    assert res_n["residual_gram"] == []
    assert res_n["additional_independent_directions"] == 0
    assert res_n["complete_for_supplied_connected_preparations"] is True


@pytest.mark.tier2
@pytest.mark.f6
def test_f6_t2_nonmonotone_schlafli_path_0_1_0_and_varying_angles(e2e: Any) -> None:
    """Out-and-back path [0,1,0] has TV=2 > endpoint=0; varying-angle Schlafli distinguishes."""
    schlafli_fn = e2e.require_public_api(
        "gr_l1.domain.regge.ponzano_regge", ["evaluate_schlafli_path_bound"]
    )
    phase_fn = e2e.require_public_api(
        "gr_l1.domain.regge.ponzano_regge", ["evaluate_semiclassical_regge_phase"]
    )
    angles_fn = e2e.require_public_api(
        "gr_l1.domain.geometry.simplex", ["compute_simplex_dihedral_angles"]
    )

    j0 = [2.5, 2.5, 2.5, 2.5, 2.5, 2.5]
    j1 = [3.5, 2.5, 2.5, 2.5, 2.5, 2.5]
    j2 = [2.5, 2.5, 2.5, 2.5, 2.5, 2.5]

    seg1 = schlafli_fn(j0, j1, math.pi)
    seg2 = schlafli_fn(j1, j2, math.pi)
    endpoint = schlafli_fn(j0, j2, math.pi)
    path_tv = seg1["l1_length_difference"] + seg2["l1_length_difference"]
    path_bound_total = seg1["path_bound"] + seg2["path_bound"]
    assert path_tv == pytest.approx(2.0, abs=1e-12)
    assert endpoint["l1_length_difference"] == pytest.approx(0.0, abs=1e-12)
    assert path_bound_total == pytest.approx(2.0 * math.pi, abs=1e-12)
    assert endpoint["path_bound"] == pytest.approx(0.0, abs=1e-12)
    assert path_bound_total > endpoint["path_bound"]

    edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    ang0 = list(angles_fn((0, 1, 2, 3), dict(zip(edges, j0, strict=True)), 3).values())
    ang1 = list(angles_fn((0, 1, 2, 3), dict(zip(edges, j1, strict=True)), 3).values())
    delta_s = abs(phase_fn(j1, ang1) - phase_fn(j0, ang0))
    bound_at_j0_angle = schlafli_fn(j0, j1, max(ang0))
    bound_at_sup_angle = schlafli_fn(j0, j1, max(max(ang0), max(ang1)))
    assert delta_s > bound_at_j0_angle["path_bound"]
    assert delta_s <= bound_at_sup_angle["path_bound"] <= bound_at_sup_angle["pi_universal_bound"]


@pytest.mark.tier2
@pytest.mark.f6
@pytest.mark.parametrize("bad_n", [0, -1], ids=["n_zero", "n_neg"])
def test_f6_t2_rhombus_wall_invalid_n_rejected(e2e: Any, bad_n: int) -> None:
    """``rhombus_wall`` fails closed for n < 1."""
    _, fn = e2e.require_module_any(
        ["gr_l1.domain.regge.alpha_wall", "gr_l1.domain.regge.deficit_hexwall"],
        ["rhombus_wall", "rhombus_wall_turning_report"],
    )
    assert _is_call_rejected(fn, bad_n), f"Expected ValueError or Err for invalid n={bad_n}"


@pytest.mark.tier2
@pytest.mark.f6
def test_f6_t2_equilateral_interior_deficit_pi_over_3_discreteness(e2e: Any) -> None:
    """Every nonzero equilateral interior deficit satisfies |eps| >= pi/3."""
    deficit_2d = e2e.require_public_api("gr_l1.domain.regge.deficit_hexwall", ["deficit_angle_2d"])
    for k in range(1, 10):
        eps = float(deficit_2d(k))
        if k == 6:
            assert abs(eps) < 1e-12
        else:
            assert abs(eps) >= math.pi / 3.0 - 1e-12


@pytest.mark.tier2
@pytest.mark.f6
def test_f6_t2_kasner_rejected_if_exponents_violate_kasner_or_t_nonpositive(e2e: Any) -> None:
    """Non-Kasner exponents (2/3, 2/3, 0) yield Ricci != 0 or reject; t <= 0 fails closed."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.kasner",
            "gr_l1.domain.regge.lorentzian_regge",
            "gr_l1.domain.regge.alpha_wall",
        ],
        ["evaluate_kasner_vacuum_jet", "kasner_vacuum_jet", "curved_vacuum_test"],
    )
    bad_exp = (Fraction(2, 3), Fraction(2, 3), Fraction(0))
    rejected_exp = False
    try:
        out = _call_kasner_checked(e2e, fn, bad_exp, Fraction(1))
    except ValueError:
        rejected_exp = True
    else:
        if hasattr(out, "is_err") and out.is_err():
            rejected_exp = True
        elif isinstance(out, dict) and "ricci" in out:
            rejected_exp = any(Fraction(x) != 0 for row in out["ricci"] for x in row)
        else:
            rejected_exp = out is False
    assert rejected_exp, f"Non-Kasner exponents {bad_exp} were accepted with Ricci == 0"

    valid_exp = (Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3))
    rejected_t0 = False
    try:
        out_t0 = _call_kasner_checked(e2e, fn, valid_exp, Fraction(0))
    except (ValueError, ZeroDivisionError):
        rejected_t0 = True
    else:
        rejected_t0 = (hasattr(out_t0, "is_err") and bool(out_t0.is_err())) or out_t0 is False
    assert rejected_t0, "Singular t=0 must be rejected for Kasner metric jet"


@pytest.mark.tier2
@pytest.mark.f6
def test_f6_t2_snf_rank_deficient_zero_determinant_handled_without_divzero(e2e: Any) -> None:
    """Rank-deficient 2x2 integer differential [[2,0],[0,0]] produces [2, 0] cleanly."""
    _, snf_fn = e2e.require_module_any(
        [
            "gr_l1.domain.cochain.relative_extension",
            "gr_l1.domain.geometry.finite_cochain_complex",
            "gr_l1.domain.cochain.l1_functor",
        ],
        ["snf_invariants_2x2"],
    )
    out = _unwrap_result(snf_fn([[2, 0], [0, 0]]))
    assert list(out) == [2, 0]


@pytest.mark.tier2
@pytest.mark.f6
def test_f6_t2_ponzano_regge_triangle_violation_and_irrational_prefactor(e2e: Any) -> None:
    """``wigner_6j_exact`` returns 0 on triangle failure and rejects irrational Racah."""
    w6j = e2e.require_public_api("gr_l1.domain.regge.ponzano_regge_6j", ["wigner_6j_exact"])
    assert w6j(1, 1, 5, 1, 1, 1) == Fraction(0)
    with pytest.raises(ValueError):
        w6j(0, 0, 0, 1, 1, 1)


@pytest.mark.tier2
@pytest.mark.f6
def test_f6_t2_alpha_wall_hex_wall_deficit_units_boundary_artifact_fixed(e2e: Any) -> None:
    """``alpha_wall`` / ``deficit_hexwall`` separate 2*pi disk turning from naive 2*pi+6*pi*R."""
    hex_disk = e2e.require_public_api(
        "gr_l1.domain.regge.deficit_hexwall", ["hexagonal_disk_deficit"]
    )
    hex_units = e2e.require_public_api("gr_l1.domain.regge.alpha_wall", ["hex_wall_deficit_units"])
    for r in (1, 5, 10):
        d = hex_disk(r)
        assert d["gauss_bonnet_turning"] == pytest.approx(2.0 * math.pi, abs=1e-12)
        assert d["gauss_bonnet_is_2pi"] is True
        assert d["total_deficit_radians"] == pytest.approx(2.0 * math.pi + 6.0 * math.pi * r)
        units_r = hex_units(r)
        assert type(units_r) is int
        assert units_r == 6 + 18 * r == d["total_deficit_units"]
    with pytest.raises(ValueError):
        hex_units(-1)


@pytest.mark.tier2
@pytest.mark.f6
def test_f6_t2_hinge_area_partition_weighted_invariant_vs_unweighted_double(e2e: Any) -> None:
    """Splitting hinge area 1 -> [1/4, 3/4] preserves area-weighted total pi/3."""
    _, fn = e2e.require_module_any(
        ["gr_l1.domain.regge.alpha_wall", "gr_l1.domain.regge.deficit_hexwall"],
        ["refinement_diagnostic", "hinge_area_partition_diagnostic"],
    )
    out = _unwrap_result(fn())
    assert [Fraction(x) for x in out["area_weighted_before_after_over_pi"]] == [
        Fraction(1, 3),
        Fraction(1, 3),
    ]
    assert [Fraction(x) for x in out["unweighted_before_after_over_pi"]] == [
        Fraction(1, 3),
        Fraction(2, 3),
    ]


@pytest.mark.tier2
@pytest.mark.f6
def test_f6_t2_domain_fences_package_has_init_and_zero_import_errors(
    e2e: Any, exp_root: Path
) -> None:
    """``gr_l1.domain.fences`` is an explicit package with ``__init__.py``."""
    init_py = exp_root / "src" / "gr_l1" / "domain" / "fences" / "__init__.py"
    assert init_py.is_file(), f"Missing package initializer: {init_py}"
    mod = e2e.require_public_api("gr_l1.domain.fences", ["__name__"])
    assert mod == "gr_l1.domain.fences"
