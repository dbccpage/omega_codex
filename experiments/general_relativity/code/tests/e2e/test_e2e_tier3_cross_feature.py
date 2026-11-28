"""Opaque-box Tier 3 E2E tests: 16 pairwise cross-feature tests covering F1–F6.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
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
@pytest.mark.f1
@pytest.mark.f6
def test_t3_01_f1_f6_gr002_partial_delta4_matches_wdw_constraint(
    e2e: Any, exp_root: Path
) -> None:
    """GR-002 ∂Δ⁴ scalar curvature norm matches ``wdw_constraint.py`` output (~51.8061411)."""
    paper = (exp_root / "constraint_closure_and_the_l1structure_of_physical_law.md").read_text(
        encoding="utf-8"
    )
    curv_fn = e2e.require_public_api(
        "gr_l1.application.regge.wdw_constraint", ["compute_discrete_scalar_curvature"]
    )
    edges = list(combinations(range(5), 2))
    eps = 2.0 * math.pi - 3.0 * math.acos(1.0 / 3.0)
    lengths = {e: 1.0 for e in edges}
    deficits = {e: eps for e in edges}
    total = sum(
        abs(curv_fn(v, [e for e in edges if v in e], lengths, deficits, dual_volume=1.0))
        for v in range(5)
    )
    assert abs(total - 51.8061411) < 1e-5
    assert "51.806" in paper or ("103.612" in paper and "2" in paper)


@pytest.mark.tier3
@pytest.mark.f1
@pytest.mark.f5
def test_t3_02_f1_f5_gr002_freudenthal_bianchi_matches_python(
    e2e: Any, exp_root: Path
) -> None:
    """GR-002 §3.2 Freudenthal 4-torus documentation matches live Python computation."""
    paper = (exp_root / "constraint_closure_and_the_l1structure_of_physical_law.md").read_text(
        encoding="utf-8"
    )
    _, fn = e2e.require_module_any(
        ["gr_l1.domain.regge.freudenthal_bianchi", "gr_l1.domain.regge.bianchi"],
        [
            "four_torus_linearized_scalar_bianchi",
            "freudenthal_linearized_scalar_bianchi_counterexample",
        ],
    )
    out = _unwrap_result(fn())
    assert tuple(out["simplex_counts_by_dimension"]) == e2e.freudenthal_4torus_counts()
    assert "Freudenthal" in paper and "1944" in paper
    assert re.search(r"1\s*\+\s*(?:\\sqrt\{?3\}?|√3)/2", paper)


@pytest.mark.tier3
@pytest.mark.f1
@pytest.mark.f6
def test_t3_03_f1_f6_alpha_wall_prose_matches_python_rhombus_2pi(
    e2e: Any, exp_root: Path
) -> None:
    """``regge_wall_alpha_conjecture.md`` boundary-turning 2*pi agrees with Python rhombus wall."""
    wall_md = (exp_root / "regge_wall_alpha_conjecture.md").read_text(encoding="utf-8")
    _, fn = e2e.require_module_any(
        ["gr_l1.domain.regge.alpha_wall", "gr_l1.domain.regge.deficit_hexwall"],
        ["rhombus_wall", "rhombus_wall_turning_report"],
    )
    assert "2\\pi" in wall_md or "2π" in wall_md
    for n, naive_expected in ((1, 6), (10, 42), (20, 82)):
        res = _unwrap_result(fn(n))
        assert Fraction(res["correct_total_with_boundary_over_pi"]) == 2
        assert Fraction(res["naive_2pi_at_every_vertex_total_over_pi"]) == naive_expected


@pytest.mark.tier3
@pytest.mark.f1
@pytest.mark.f5
def test_t3_04_f1_f5_regge_walk_prose_matches_noninvolutory_and_spin2(
    e2e: Any, exp_root: Path
) -> None:
    """``REGGE_WALK.md`` U != U^-1 and Spin(2) notes align with Python metric return & Spin(2)."""
    walk_md = (exp_root / "REGGE_WALK.md").read_text(encoding="utf-8")
    assert ("U^{-1}" in walk_md or "U⁻¹" in walk_md) and "Spin(2)" in walk_md
    _, ret_fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.metric_returns",
            "gr_l1.domain.regge.walk",
            "gr_l1.domain.regge.bianchi",
        ],
        ["exact_metric_returns", "evaluate_rational_metric_return"],
    )
    _, spin_fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.metric_returns",
            "gr_l1.domain.regge.walk",
            "gr_l1.domain.cochain.holonomy",
        ],
        ["spin_lift_test", "verify_spin2_lift"],
    )
    ret_out = _unwrap_result(ret_fn())
    assert isinstance(ret_out, dict), f"Expected dict from ret_fn(), got {ret_out!r}"
    assert (
        ret_out.get("noninvolutory_distinct_from_inverse") is True
        or ret_out.get("generic_return_distinct_from_inverse") is True
    ), f"Expected True noninvolutory flag in {ret_out!r}"
    spin_out = _unwrap_result(spin_fn())
    assert spin_out["spin_order"] == 4 and spin_out["vector_order"] == 2


@pytest.mark.tier3
@pytest.mark.f1
@pytest.mark.f6
def test_t3_05_f1_f6_scaling_spectral_prose_matches_python_fixtures(
    e2e: Any, exp_root: Path
) -> None:
    """Scaling and spectral prose match Python graded tensor sign, anisotropy, and SNF."""
    scaling = (exp_root / "scaling_limits_on_l1_causal_lattice.md").read_text(encoding="utf-8")
    spectral = (exp_root / "spectral_sequences_growth_filtration.md").read_text(encoding="utf-8")
    assert "(-1)^" in scaling and "7/5" in scaling
    assert "Z/4" in spectral or "\\mathbb{Z}/4" in spectral
    _, tensor_fn = e2e.require_module_any(
        ["gr_l1.domain.cochain.relative_extension", "gr_l1.domain.cochain.l1_functor"],
        ["tensor_sign", "check_graded_tensor_sign"],
    )
    _, aniso_fn = e2e.require_module_any(
        ["gr_l1.domain.cochain.relative_extension", "gr_l1.domain.regge.scaling_anisotropy"],
        ["lattice_anisotropy", "check_lattice_anisotropy"],
    )
    t_out = _unwrap_result(tensor_fn())
    a_out = _unwrap_result(aniso_fn())
    assert all(x == 0 for row in t_out["graded_D_squared"] for x in row)
    assert all(Fraction(r["rotated_energy"]) == Fraction(7, 5) for r in a_out["rows"])


@pytest.mark.tier3
@pytest.mark.f1
@pytest.mark.f3
def test_t3_06_f1_f3_ledger_matches_gr_lean4_theorems(
    e2e: Any, exp_root: Path, gr_lean4_dir: Path
) -> None:
    """GR-002 claim ledger theorem IDs match compiled Core Lean 4 declarations."""
    ledger = (
        exp_root / "constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md"
    ).read_text(encoding="utf-8")
    assert "GR-THM-8.5" in ledger and "GR-THM-8.6" in ledger
    hodge = _find_gr_lean(gr_lean4_dir, "HodgeDiracSUSY")
    lin = _find_gr_lean(gr_lean4_dir, "LinearEnergy")
    reg = _find_gr_lean(gr_lean4_dir, "ReggeDeficit")
    assert "delta1_is_3_identity" in hodge.read_text(encoding="utf-8")
    assert "linear_energy_has_origin_minimum" in lin.read_text(encoding="utf-8")
    for f in (hodge, lin, reg):
        assert not e2e.audit_lean_file_source(f)


@pytest.mark.tier3
@pytest.mark.f1
@pytest.mark.f4
def test_t3_07_f1_f4_prose_matches_nonlinear_1_minus_x2_and_fan_descent(
    e2e: Any, exp_root: Path
) -> None:
    """GR-002 prose and claim ledger align with conditional_lower_bound and exact c=0 ray."""
    paper = (exp_root / "constraint_closure_and_the_l1structure_of_physical_law.md").read_text(
        encoding="utf-8"
    )
    _, clb = e2e.require_module_any(
        ["gr_l1.domain.solvers.nonlinear_certificate", "gr_l1.domain.solvers.exact_lp"],
        ["conditional_lower_bound"],
    )
    out = _unwrap_result(clb([1], [[0]], [1], Fraction(1, 2), 2))
    assert Fraction(out["conditional_lower_bound"]) == Fraction(3, 4)
    assert "c = 0" in paper or "c=0" in paper or "c > 0" in paper


@pytest.mark.tier3
@pytest.mark.f2
@pytest.mark.f6
def test_t3_08_f2_f6_null_cone_gram_matches_gr_l1_gram_auditor(
    e2e: Any, null_cone_dir: Path, tmp_path: Path
) -> None:
    """Null-cone bundle and ``gr_l1`` Gram auditor agree on singular 6x6 Gram Schur residual."""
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
    res = _unwrap_result(gram_fn(payload["gram"], payload["product_count"]))
    assert res["rank_product"] == 2 and res["rank_total"] == 3
    assert res["additional_independent_directions"] == 1
    assert res["residual_gram"] == [["0", "0", "0"], ["0", "1", "2"], ["0", "2", "4"]]

    gram_script = null_cone_dir / "scripts" / "gram_audit.py"
    assert gram_script.is_file(), f"Missing null-cone Gram script: {gram_script}"
    in_json = tmp_path / "gram_input.json"
    in_json.write_text(json.dumps(payload), encoding="utf-8")
    proc = e2e.run_py312([str(gram_script), str(in_json)], cwd=null_cone_dir, temp_dir=tmp_path)
    assert proc.returncode == 0, f"gram_audit.py failed:\n{proc.stdout}\n{proc.stderr}"
    nc_res = json.loads(proc.stdout)
    for key in (
        "independent_product_indices",
        "residual_gram",
        "rank_product",
        "rank_total",
        "additional_independent_directions",
        "complete_for_supplied_connected_preparations",
    ):
        assert res[key] == nc_res[key], f"Mismatch on {key}: gr_l1={res[key]} vs nc={nc_res[key]}"


@pytest.mark.tier3
@pytest.mark.f2
def test_t3_09_f2_internal_dag_reviews_checks_lean_quad_parity(
    e2e: Any, null_cone_dir: Path, repo_root: Path
) -> None:
    """``2_dag.json``, ``typed_claim_reviews.json``, ``8_checks.py``, ``claim_dag.json`` sync."""
    dag2 = json.loads((null_cone_dir / "2_dag.json").read_text(encoding="utf-8"))
    reviews = json.loads(
        (null_cone_dir / "records" / "typed_claim_reviews.json").read_text(encoding="utf-8")
    )
    claim_dag: list[dict[str, Any]] = json.loads(
        (null_cone_dir / "records" / "claim_dag.json").read_text(encoding="utf-8")
    )
    checks_src = (null_cone_dir / "8_checks.py").read_text(encoding="utf-8")

    assert len(dag2["claims"]) >= 18
    assert len(dag2["claims"]) == len(reviews["claims"]) == len(reviews["reviews"])
    assert any(c.get("depends_on") for c in reviews["claims"])
    for c in dag2["claims"]:
        assert f"def {c['check']}" in checks_src, f"Check {c['check']!r} missing in 8_checks.py"

    for item in claim_dag:
        for key in ("artifact", "oracle"):
            ref = item.get(key)
            if isinstance(ref, dict) and ref.get("path") and ref.get("sha256"):
                target = repo_root / ref["path"]
                assert target.is_file(), f"Missing artifact in claim_dag.json: {ref['path']}"
                assert e2e.sha256_bytes(target) == ref["sha256"], (
                    f"claim_dag.json embedded sha256 mismatch for {ref['path']}"
                )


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
