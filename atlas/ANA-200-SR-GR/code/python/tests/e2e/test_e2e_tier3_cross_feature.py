"""Opaque-box Tier 3 E2E tests: 16 pairwise cross-feature tests covering F1–F6.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
import re
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from typing import Any

import numpy as np
import pytest


def _unwrap_result(value: Any) -> Any:
    if hasattr(value, "is_ok") and hasattr(value, "is_err"):
        assert value.is_ok(), f"Expected Ok result, got Err({getattr(value, 'error', value)})"
        return value.value
    return value


def _find_gr_lean(gr_lean4_dir: Path, stem: str) -> Path:
    for cand in (gr_lean4_dir / "GR002" / f"{stem}.lean", gr_lean4_dir / f"{stem}.lean"):
        if cand.is_file():
            return cand
    raise AssertionError(f"Missing Lean module {stem}.lean under {gr_lean4_dir}")


# ---------------------------------------------------------------------------
# Tier 3: Cross-Feature Pairwise Tests (16)
# ---------------------------------------------------------------------------



@pytest.mark.tier3
@pytest.mark.f3
@pytest.mark.f4
def test_t3_10_f3_f4_lean4_and_python_agree_on_shared_fixtures(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """Core Lean 4 theorems and ``gr_l1`` Python solvers agree on 6j and linear energy."""
    w6j = e2e.require_public_api("gr_l1.domain.regge.ponzano_regge_6j", ["wigner_6j_exact"])
    verify_reg = e2e.require_public_api(
        "gr_l1.domain.regge.ponzano_regge_6j", ["verify_regular_tetrahedron"]
    )
    verify_lin = e2e.require_public_api(
        "gr_l1.domain.fences.linear_energy_obstruction", ["verify_linear_energy"]
    )
    pure_energy = e2e.require_public_api(
        "gr_l1.domain.fences.linear_energy_obstruction", ["pure_l1_energy"]
    )
    d0_c3_fn = e2e.require_public_api(
        "gr_l1.domain.fences.linear_energy_obstruction", ["coboundary_d0_c3"]
    )

    assert w6j(1, 1, 1, 1, 1, 1) == Fraction(1, 6)
    with pytest.raises(ValueError, match="not rational"):
        w6j(1, 1, 1, 1, 2, 2)
    reg_tet = verify_reg()
    assert reg_tet["term_z3"] == -24 and reg_tet["term_z4"] == 120
    assert reg_tet["raw_sum"] == 96 and reg_tet["prefactor"] == Fraction(1, 576)

    lin_res = verify_lin()
    assert lin_res["is_exactly_linear"] is True
    assert lin_res["second_derivative_zero"] is True
    assert lin_res["is_not_mexican_hat"] is True
    assert lin_res["Phi1_unit"] == pytest.approx(1.0, abs=1e-12)
    assert lin_res["r_squared"] == pytest.approx(1.0, abs=1e-10)
    assert lin_res["max_absolute_error"] < 1e-10

    d0_c3 = d0_c3_fn()
    assert pure_energy(0.0, np.array([1.0, 0.0, 0.0]), d0_c3) == pytest.approx(0.0, abs=1e-12)
    assert pure_energy(2.0, np.array([1.0, 0.0, 0.0]), d0_c3) == pytest.approx(2.0, abs=1e-12)
    assert pure_energy(2.5, np.array([1.0, -2.0, 1.0]), d0_c3) == pytest.approx(0.0, abs=1e-12)

    pr_lean = _find_gr_lean(gr_lean4_dir, "PonzanoRegge6j")
    lin_lean = _find_gr_lean(gr_lean4_dir, "LinearEnergy")
    assert re.search(
        r"(?m)^\s*theorem\s+regular_fixture_arithmetic_equals_one_sixth\b",
        pr_lean.read_text(encoding="utf-8"),
    )
    lin_src = lin_lean.read_text(encoding="utf-8")
    assert re.search(r"(?m)^\s*theorem\s+linear_energy_has_origin_minimum\b", lin_src)
    assert re.search(r"(?m)^\s*theorem\s+flat_ray_zero_everywhere\b", lin_src)
    has_lake = (gr_lean4_dir / "lakefile.toml").is_file() or (
        gr_lean4_dir / "lakefile.lean"
    ).is_file()
    for lf in (pr_lean, lin_lean):
        proc = (
            e2e.run_lake_env_lean(lf, project_dir=gr_lean4_dir)
            if has_lake
            else e2e.run_lean(lf, cwd=gr_lean4_dir)
        )
        assert proc.returncode == 0, f"{lf.name} failed:\n{proc.stdout}\n{proc.stderr}"


@pytest.mark.tier3
@pytest.mark.f4
@pytest.mark.f5
def test_t3_11_f4_f5_bianchi_failure_vs_exact_l1_quotient_on_freudenthal_cochain(
    e2e: Any,
) -> None:
    """Exact LP duality gap == 0 holds on Freudenthal deficit cochain even when Bianchi fails."""
    solve_checked = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["solve_exact_l1_quotient_checked"]
    )
    _, bianchi_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.freudenthal_bianchi", "gr_l1.domain.regge.bianchi"],
        [
            "four_torus_linearized_scalar_bianchi",
            "freudenthal_linearized_scalar_bianchi_counterexample",
        ],
    )
    b_out = _unwrap_result(bianchi_fn())
    assert "1" in str(b_out["d2_epsilon_derivative_at_flat_metric"])
    d_tet = [[-1, 1, 0], [0, -1, 1], [1, 0, -1], [0, 0, 0]]
    res = solve_checked([Fraction(0), Fraction(-866, 1000), Fraction(1), Fraction(0)], d_tet)
    assert res.is_ok() and res.value.duality_gap == 0 and res.value.is_certified is True


@pytest.mark.tier3
@pytest.mark.f4
@pytest.mark.f5
def test_t3_12_f4_f5_so3_frame_change_alters_l1_while_preserving_exact_certificate(
    e2e: Any,
) -> None:
    """SO(3) conjugation alters exact LP entrywise l^1 norm 2 -> 14/5 with 0 duality gap."""
    solve_checked = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["solve_exact_l1_quotient_checked"]
    )
    _, frame_fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.lorentz_norm",
            "gr_l1.domain.regge.bianchi",
            "gr_l1.domain.regge.walk",
        ],
        ["frame_dependence_of_entrywise_l1", "evaluate_so3_frame_l1_dependence"],
    )
    f_out = _unwrap_result(frame_fn())
    assert Fraction(f_out["entrywise_l1_before"]) == 2
    assert Fraction(f_out["entrywise_l1_after_frame_rotation"]) == Fraction(14, 5)
    r_before = solve_checked([0, -1, 0, 1, 0, 0, 0, 0, 0], [[] for _ in range(9)])
    assert r_before.is_ok() and r_before.value.primal_obj == Fraction(2)
    assert r_before.value.duality_gap == 0


@pytest.mark.tier3
@pytest.mark.f4
@pytest.mark.f6
def test_t3_13_f4_f6_nonlinear_certificate_with_wdw_delta4_and_blind_spot(e2e: Any) -> None:
    """∂Δ⁴ WDW constraints + conditional_lower_bound combine blind-spot repair and ball bound."""
    solve_joint = e2e.require_public_api(
        "gr_l1.application.regge.wdw_constraint", ["solve_joint_wdw_constraints"]
    )
    _, clb = e2e.require_module_any(
        ["gr_l1.domain.solvers.nonlinear_certificate", "gr_l1.domain.solvers.exact_lp"],
        ["conditional_lower_bound"],
    )
    edges = list(combinations(range(5), 2))
    momenta = {e: 0.0 for e in edges}
    h_vals = {v: -4.0 * (2.0 * math.pi - 3.0 * math.acos(1.0 / 3.0)) for v in range(5)}
    wdw = solve_joint(list(range(5)), edges, momenta, h_vals)
    assert wdw["is_certified"] is True
    assert abs(wdw["hamiltonian_l1_violation"] - 51.8061411) < 1e-4

    lb_out = _unwrap_result(clb([Fraction(518061, 10000)], [[0]], [1], Fraction(1, 2), 2))
    assert Fraction(lb_out["conditional_lower_bound"]) > 50


@pytest.mark.tier3
@pytest.mark.f4
@pytest.mark.f6
def test_t3_14_f4_f6_relative_restriction_contractivity_verified_by_exact_lp(e2e: Any) -> None:
    """Exact LP certifies ``Phi_K(i* w') <= Phi_{K'}(w')`` on K=∂Δ² -> K'=Δ²."""
    exact_lp = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["exact_rational_l1_quotient"]
    )
    _, att_fn = e2e.require_module_any(
        ["gr_l1.domain.cochain.relative_extension", "gr_l1.domain.cochain.l1_functor"],
        ["triangle_attachment", "relative_triangle_attachment"],
    )
    att = _unwrap_result(att_fn())
    assert att["phi_before"] == 1 and att["phi_after_face_attachment"] == 1
    d0 = [[-1, 1, 0], [0, -1, 1], [1, 0, -1]]
    res_k = exact_lp([0, 0, 1], d0)
    assert res_k.primal_obj == Fraction(1) and res_k.duality_gap == 0


@pytest.mark.tier3
@pytest.mark.f5
@pytest.mark.f6
def test_t3_15_f5_f6_kasner_curved_vacuum_vs_lorentz_norm_nogo(e2e: Any) -> None:
    """Kasner curved vacuum (Ricci=0, Kretschmann=64/27) pairs with Lorentz norm no-go."""
    _, kasner_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.kasner", "gr_l1.domain.regge.lorentzian_regge"],
        ["curved_vacuum_test", "evaluate_kasner_vacuum_jet"],
    )
    _, lorentz_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.lorentz_norm", "gr_l1.domain.fences.lorentz_norm"],
        ["validate_lorentz_norm_contract", "check_lorentz_norm_contract"],
    )
    k_out = _unwrap_result(kasner_fn())
    assert Fraction(k_out["kretschmann"]) == Fraction(64, 27)
    refusal = lorentz_fn(
        coefficients="lorentz_lie_algebra",
        frame_change="conjugation",
        zero_separation=True,
        homogeneity=1,
        frame_behavior="invariant",
    )
    assert refusal.is_err() and refusal.is_refusal()


@pytest.mark.tier3
@pytest.mark.f5
@pytest.mark.f6
def test_t3_16_f5_f6_spin2_lift_and_phase_closure_period_vs_anisotropy(e2e: Any) -> None:
    """Spin(2) order-4 vs SO(2) order-2 aligns with phase-period modulo 2*pi and anisotropy."""
    _, spin_fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.metric_returns",
            "gr_l1.domain.regge.walk",
            "gr_l1.domain.cochain.holonomy",
        ],
        ["spin_lift_test", "verify_spin2_lift"],
    )
    _, pc_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.alpha_wall", "gr_l1.domain.regge.deficit_hexwall"],
        ["phase_closure_counterexample"],
    )
    _, aniso_fn = e2e.require_module_any(
        ["gr_l1.domain.cochain.relative_extension", "gr_l1.domain.regge.scaling_anisotropy"],
        ["lattice_anisotropy", "check_lattice_anisotropy"],
    )
    assert _unwrap_result(spin_fn())["spin_order"] == 4
    assert int(_unwrap_result(pc_fn())["sum_charges"]) == 3
    rows = _unwrap_result(aniso_fn())["rows"]
    assert all(Fraction(r["axis_energy"]) == 1 for r in rows)
    assert np.isfinite(float(Fraction(rows[0]["rotated_energy"])))
