"""Opaque-box Tier 4 E2E tests: 8 real-world multi-step application workflows.

Derived from ``TEST_INFRA.md § Real-World Application Scenarios (Tier 4)`` and
both Spec-Miner handoffs.
AuthorityEffect: None.
"""

from __future__ import annotations

import inspect
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest


def _unwrap_result(value: Any) -> Any:
    if hasattr(value, "is_ok") and hasattr(value, "is_err"):
        assert value.is_ok(), f"Expected Ok result, got Err({getattr(value, 'error', value)})"
        return value.value
    return value


def _invoke_regge_helper(fn: Any, lengths: list[Fraction], step: list[Fraction]) -> Any:
    params = [
        p
        for p in inspect.signature(fn).parameters.values()
        if p.default is inspect.Parameter.empty
        and p.kind in (inspect.Parameter.POSITIONAL_ONLY, inspect.Parameter.POSITIONAL_OR_KEYWORD)
    ]
    if len(params) <= 1:
        return fn([a + b for a, b in zip(lengths, step, strict=True)])
    return fn(lengths, step)


def _all_gr_lean_files(gr_lean4_dir: Path) -> list[Path]:
    return [
        p
        for p in sorted(gr_lean4_dir.rglob("*.lean"))
        if ".lake" not in p.parts and p.name != "lakefile.lean"
    ]


def _extract_residual_norm(res_val: Any) -> float:
    assert res_val is not None, "Regge step output missing residual value"
    if isinstance(res_val, (list, tuple)):
        norm = sum(abs(float(x)) for x in res_val)
    else:
        norm = abs(float(res_val))
    assert math.isfinite(norm) and norm >= 0.0, f"Non-finite Regge residual: {norm}"
    return norm


def _assert_regge_step_valid(step_out: Any) -> float:
    if isinstance(step_out, dict):
        is_valid = (
            step_out.get("is_nondegenerate") is True or step_out.get("admissible") is True
        )
        assert is_valid, f"Regge step failed admissibility/nondegeneracy: {step_out}"
        for key in ("residual_norm", "nonlinear_residual", "residual"):
            if key in step_out:
                return _extract_residual_norm(step_out[key])
        raise AssertionError(f"Regge step dict missing residual key: {step_out}")
    is_valid = getattr(step_out, "is_nondegenerate", getattr(step_out, "admissible", None)) is True
    assert is_valid, f"Regge step object failed admissibility/nondegeneracy: {step_out!r}"
    for attr in ("residual_norm", "nonlinear_residual", "residual"):
        if hasattr(step_out, attr):
            return _extract_residual_norm(getattr(step_out, attr))
    raise AssertionError(f"Regge step object missing residual attribute: {step_out!r}")


def _assert_loss_out_valid(loss_out: Any) -> None:
    assert isinstance(loss_out, dict), f"Expected dict from loss_fn(), got {type(loss_out)}"
    checked = False
    if "phi_before" in loss_out and "phi_after" in loss_out:
        assert int(loss_out["phi_before"]) == 2 and int(loss_out["phi_after"]) == 0
        checked = True
    if "loss_GF" in loss_out and "loss_F" in loss_out and "loss_G" in loss_out:
        assert Fraction(loss_out["loss_GF"]) == (
            Fraction(loss_out["loss_F"]) + Fraction(loss_out["loss_G"])
        )
        checked = True
    if "cocycle_holds" in loss_out:
        assert loss_out["cocycle_holds"] is True
        checked = True
    if "restriction_contractive" in loss_out:
        assert loss_out["restriction_contractive"] is True
        checked = True
    assert checked, f"Unexpected loss_fn() schema lacking contract keys: {loss_out}"


# ---------------------------------------------------------------------------
# Tier 4: Real-World End-to-End Application Workflows (8)
# ---------------------------------------------------------------------------


@pytest.mark.tier4
@pytest.mark.f4
@pytest.mark.f6
def test_t4_w1_regge_nonlinear_solver_certification_pipeline(e2e: Any) -> None:
    """T4-W1: Regge residual -> exact LP dual -> conditional lower bound -> Pipeline receipt."""
    solve_checked = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["solve_exact_l1_quotient_checked"]
    )
    verify_dual = e2e.require_public_api(
        "gr_l1.domain.cochain.dual_certificate", ["verify_exact_dual_witness"]
    )
    bag_cls = e2e.require_public_api("gr_l1.application.pipelines.certified", ["FingerprintedBag"])
    step_cls = e2e.require_public_api("gr_l1.application.pipelines.certified", ["Step"])
    pipe_cls = e2e.require_public_api("gr_l1.application.pipelines.certified", ["Pipeline"])
    _, clb = e2e.require_module_any(
        ["gr_l1.domain.solvers.nonlinear_certificate", "gr_l1.domain.solvers.exact_lp"],
        ["conditional_lower_bound"],
    )
    _, regge_step = e2e.require_module_any(
        [
            "gr_l1.domain.regge.regge_residual",
            "gr_l1.application.regge.l1_regge",
            "gr_l1.domain.solvers.nonlinear_certificate",
        ],
        [
            "evaluate_regge_equations",
            "solve_regge_l1_step",
            "evaluate_regge_equation_step",
            "regge_equation_residual",
            "compute_regge_equation_residual",
        ],
    )

    step_out = _unwrap_result(
        _invoke_regge_helper(regge_step, [Fraction(1)] * 6, [Fraction(1, 50)] + [Fraction(0)] * 5)
    )
    step_residual = _assert_regge_step_valid(step_out)

    d0 = [[-1, 1, 0], [0, -1, 1], [1, 0, -1]]
    lp_res = solve_checked([1, 0, 0], d0)
    assert lp_res.is_ok() and lp_res.value.duality_gap == 0
    assert verify_dual(d0, lp_res.value.dual_witness).is_ok()

    lb_out = _unwrap_result(clb([1], [[0]], [1], Fraction(1, 2), 2))
    assert Fraction(lb_out["conditional_lower_bound"]) == Fraction(3, 4)

    bag = bag_cls(
        name="regge_cert",
        entries=(
            ("phi1", str(lp_res.value.primal_obj)),
            ("regge_step_residual", f"{step_residual:.12g}"),
        ),
    )
    pipe = pipe_cls(
        name="t4_w1",
        steps=[
            step_cls(
                name="record_lb",
                transform=lambda b: bag_cls(
                    name=b.name,
                    entries=b.entries + (("lb", str(lb_out["conditional_lower_bound"])),),
                ),
            )
        ],
    )
    pipe_res = pipe.run_checked(bag)
    assert pipe_res.is_ok()
    final_bag, certs = pipe_res.value
    assert len(certs) == 1 and dict(final_bag.entries)["lb"] == "3/4"


@pytest.mark.tier4
@pytest.mark.f5
def test_t4_w2_freudenthal_bianchi_metric_walk_spin2_and_lorentz_workflow(e2e: Any) -> None:
    """T4-W2: Regge walk -> U != U^-1 & Spin(2) -> Freudenthal & Bianchi word -> Lorentz no-go."""
    run_walk = e2e.require_public_api("gr_l1.domain.regge.walk", ["run_walk"])
    walk_ok = e2e.require_public_api("gr_l1.domain.regge.walk", ["walk_is_consistent"])
    _, bianchi_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.freudenthal_bianchi", "gr_l1.domain.regge.bianchi"],
        [
            "four_torus_linearized_scalar_bianchi",
            "freudenthal_linearized_scalar_bianchi_counterexample",
        ],
    )
    _, word_fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.freudenthal_bianchi",
            "gr_l1.domain.regge.bianchi",
            "gr_l1.domain.cochain.holonomy",
        ],
        ["ordered_dual_cell_bianchi_word", "evaluate_dual_cell_bianchi_word"],
    )
    _, spin_fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.metric_returns",
            "gr_l1.domain.regge.walk",
            "gr_l1.domain.cochain.holonomy",
        ],
        ["spin_lift_test", "verify_spin2_lift"],
    )
    _, lorentz_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.lorentz_norm", "gr_l1.domain.fences.lorentz_norm"],
        ["validate_lorentz_norm_contract", "check_lorentz_norm_contract"],
    )

    w, w_rep = run_walk()
    assert walk_ok(w) and w_rep["physical_identifications_proved"] is False
    assert _unwrap_result(spin_fn())["spin_order"] == 4
    b_out = _unwrap_result(bianchi_fn())
    assert tuple(b_out["simplex_counts_by_dimension"]) == e2e.freudenthal_4torus_counts()
    ident = [[Fraction(int(i == j)) for j in range(3)] for i in range(3)]
    w_res = _unwrap_result(word_fn([ident], [ident], [1]))
    assert (w_res.get("is_identity") if isinstance(w_res, dict) else w_res.is_identity) is True
    assert lorentz_fn(
        coefficients="lorentz_lie_algebra",
        frame_change="conjugation",
        zero_separation=True,
        homogeneity=1,
        frame_behavior="invariant",
    ).is_err()


@pytest.mark.tier4
@pytest.mark.f4
@pytest.mark.f6
def test_t4_w3_relative_extension_ddc_cascade_loss_and_snf_workflow(e2e: Any) -> None:
    """T4-W3: Hollow triangle -> DDC cascade -> relative attachment -> loss cocycle -> SNF."""
    net_cls = e2e.require_public_api("gr_l1.domain.cochain.network", ["Network"])
    cascade_cls = e2e.require_public_api("gr_l1.application.ddc.cascade_solver", ["CascadeSolver"])
    _, att_fn = e2e.require_module_any(
        ["gr_l1.domain.cochain.relative_extension", "gr_l1.domain.cochain.l1_functor"],
        ["triangle_attachment", "relative_triangle_attachment"],
    )
    _, loss_fn = e2e.require_module_any(
        ["gr_l1.domain.cochain.relative_extension", "gr_l1.domain.cochain.l1_functor"],
        ["verify_restriction_contractivity_and_loss", "coarse_loss"],
    )
    _, snf_fn = e2e.require_module_any(
        [
            "gr_l1.domain.cochain.relative_extension",
            "gr_l1.domain.geometry.finite_cochain_complex",
        ],
        ["snf_invariants_2x2"],
    )

    net = net_cls(nodes=(0, 1, 2), edges=((0, 1), (1, 2), (2, 0)), faces=())
    receipt = cascade_cls(net).solve(
        {(0, 1): 0.0, (1, 2): 0.0, (2, 0): 1.0}, enable_cell_attachment=True
    )
    assert receipt.carrier_nodes == 3 and receipt.carrier_edges == 3
    assert receipt.initial_residual_size == pytest.approx(1.0, abs=1e-8)
    assert receipt.final_residual_size == pytest.approx(0.0, abs=1e-8)
    assert receipt.terminal_status == "ExactCellAttached"
    assert receipt.attached_cells == [(0, 1, 2)]
    assert "HomologicalCellAttachment" in receipt.stages_executed
    assert receipt.admitted_complex_verified is True
    assert receipt.is_certified is True
    assert receipt.duality_gap is not None and receipt.duality_gap <= 1e-8
    assert receipt.is_solved() is True

    att = _unwrap_result(att_fn())
    assert att["dim_H1_before"] == 1 and att["dim_H1_after"] == 0
    assert att["phi_after_face_attachment"] == 1
    _assert_loss_out_valid(_unwrap_result(loss_fn()))
    assert list(_unwrap_result(snf_fn([[2, 0], [1, 2]]))) == [1, 4]
    assert list(_unwrap_result(snf_fn([[2, 0], [0, 2]]))) == [2, 2]


@pytest.mark.tier4
@pytest.mark.f2
@pytest.mark.f6
def test_t4_w4_null_cone_gram_completeness_rust_parity_and_kasner_workflow(
    e2e: Any, repo_root: Path
) -> None:
    """T4-W4: Gram Schur completeness -> Rust regge_4d_receipt parity -> Kasner curved vacuum."""
    _, gram_fn = e2e.require_module_any(
        [
            "gr_l1.domain.solvers.gram_audit",
            "gr_l1.domain.cochain.gram_audit",
            "gr_l1.domain.regge.gram_audit",
            "gr_l1.application.solvers.gram_audit",
        ],
        ["gram_residual"],
    )
    load_4d = e2e.require_public_api(
        "gr_l1.infrastructure.rust_bridge.regge_4d_receipt", ["load_and_verify_regge_4d_receipt"]
    )
    verify_4d = e2e.require_public_api(
        "gr_l1.infrastructure.rust_bridge.regge_4d_receipt", ["verify_orthogonal_pentatope_parity"]
    )
    _, kasner_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.kasner", "gr_l1.domain.regge.lorentzian_regge"],
        ["curved_vacuum_test", "evaluate_kasner_vacuum_jet"],
    )

    payload = e2e.singular_gram_example_payload()
    g_out = _unwrap_result(gram_fn(payload["gram"], payload["product_count"]))
    assert g_out["rank_product"] == 2 and g_out["rank_total"] == 3
    assert g_out["additional_independent_directions"] == 1

    raw_fixture = e2e.load_regge_4d_fixture(repo_root)
    assert raw_fixture is not None
    r4d = load_4d()
    assert r4d.is_ok()
    assert verify_4d(r4d.value).is_ok()

    k_out = _unwrap_result(kasner_fn())
    assert Fraction(k_out["kretschmann"]) == Fraction(64, 27)


@pytest.mark.tier4
@pytest.mark.f1
@pytest.mark.f2
def test_t4_w5_null_cone_full_audit_and_replay_pipeline(
    e2e: Any, null_cone_dir: Path, repo_root: Path
) -> None:
    """T4-W5: Pinned source -> 8_checks -> --selftest -> 7_paper -> 8_proofs.lean -> Rust DAG."""
    assert e2e.sha256_bytes(null_cone_dir / "3_paper.pdf") == e2e.PINNED_3_PAPER_SHA256

    p_self = e2e.run_py312(["8_checks.py", "--selftest"], cwd=null_cone_dir, timeout=420.0)
    assert p_self.returncode == 0
    lines = [ln.strip() for ln in p_self.stdout.splitlines() if ln.strip()]
    assert lines and lines[-1] == "ALL PASS"
    assert not any(ln.startswith("FAIL ") for ln in lines)

    p7 = e2e.run_py312(["7_paper_rewritten_checks.py"], cwd=null_cone_dir)
    assert p7.returncode == 0 and "ALL PASS" in p7.stdout

    p_lean = e2e.run_lean(null_cone_dir / "8_proofs.lean", cwd=null_cone_dir)
    assert p_lean.returncode == 0
    assert not e2e.audit_lean_axioms_output(p_lean.stdout, p_lean.stderr)

    p_dag = e2e.run_validate_claim_dag(
        null_cone_dir / "records" / "claim_dag.json", repo_root=repo_root
    )
    assert p_dag.returncode == 0
    dag_out = json.loads(p_dag.stdout)
    assert all(dag_out["negative_controls"].values())


@pytest.mark.tier4
@pytest.mark.f1
@pytest.mark.f3
@pytest.mark.f4
@pytest.mark.f5
@pytest.mark.f6
def test_t4_w6_gr002_prose_python_lean_triad_consistency(
    e2e: Any, exp_root: Path, gr_lean4_dir: Path
) -> None:
    """T4-W6: GR-002 prose + claim ledger <-> gr_l1 Python solvers <-> Core lean4/ triad."""
    paper = (exp_root / "constraint_closure_and_the_l1structure_of_physical_law.md").read_text(
        encoding="utf-8"
    )
    assert "Freudenthal" in paper
    w6j = e2e.require_public_api("gr_l1.domain.regge.ponzano_regge_6j", ["wigner_6j_exact"])
    assert w6j(1, 1, 1, 1, 1, 1) == Fraction(1, 6)

    for lf in _all_gr_lean_files(gr_lean4_dir):
        assert not e2e.audit_lean_file_source(lf)
    has_lake = (gr_lean4_dir / "lakefile.toml").is_file() or (
        gr_lean4_dir / "lakefile.lean"
    ).is_file()
    if has_lake:
        assert e2e.run_lake_build(gr_lean4_dir).returncode == 0
        audit_target = gr_lean4_dir / "GR002" / "AxiomAudit.lean"
        if not audit_target.is_file():
            audit_target = gr_lean4_dir / "GR002.lean"
        proc = e2e.run_lake_env_lean(audit_target, project_dir=gr_lean4_dir)
        assert proc.returncode == 0, f"{audit_target.name} failed:\n{proc.stdout}\n{proc.stderr}"
        assert not e2e.audit_lean_axioms_output(proc.stdout, proc.stderr)
    else:
        lean_paths = [gr_lean4_dir]
        for lf in _all_gr_lean_files(gr_lean4_dir):
            proc = e2e.run_lean(lf, cwd=gr_lean4_dir, extra_lean_path=lean_paths)
            assert proc.returncode == 0, f"{lf.name} failed:\n{proc.stdout}\n{proc.stderr}"


@pytest.mark.tier4
@pytest.mark.f1
@pytest.mark.f4
@pytest.mark.f6
def test_t4_w7_entrypoints_cli_quarantine_and_alpha_wall_workflow(
    e2e: Any, exp_root: Path, tmp_path: Path
) -> None:
    """T4-W7: Entrypoints (claim_vs_reality, run_notebook) + quarantine + alpha-wall 2*pi."""
    out_png = tmp_path / "claim_vs_reality.png"
    script = (
        "from pathlib import Path\n"
        "from gr_l1.entrypoints.claim_vs_reality import generate_claim_vs_reality_plots\n"
        f"p = generate_claim_vs_reality_plots(Path({str(out_png)!r}))\n"
        "assert p.is_file() and p.stat().st_size > 0\n"
    )
    p_plot = e2e.run_py312(
        ["-c", script],
        cwd=exp_root,
        env_overrides={"PYTHONPATH": str(exp_root / "src")},
        temp_dir=tmp_path,
    )
    assert p_plot.returncode == 0, f"claim_vs_reality failed:\n{p_plot.stdout}\n{p_plot.stderr}"
    assert out_png.is_file() and out_png.stat().st_size > 0

    nb_ok = tmp_path / "valid.ipynb"
    nb_payload = {
        "cells": [
            {
                "cell_type": "code",
                "execution_count": None,
                "metadata": {},
                "outputs": [],
                "source": ["x = 1 + 1\n", "assert x == 2\n"],
            }
        ],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    nb_ok.write_text(json.dumps(nb_payload), encoding="utf-8")
    nb_script = (
        "import asyncio, sys\n"
        "from pathlib import Path\n"
        "if hasattr(asyncio, 'WindowsSelectorEventLoopPolicy'):\n"
        "    asyncio.set_event_loop_policy(asyncio.WindowsSelectorEventLoopPolicy())\n"
        "from gr_l1.entrypoints.run_notebook import execute_notebook, main\n"
        "assert execute_notebook(timeout=0).is_err()\n"
        "assert execute_notebook(kernel_name='').is_err()\n"
        f"sys.exit(main(Path({str(nb_ok)!r})))\n"
    )
    p_nb_ok = e2e.run_py312(
        ["-c", nb_script],
        cwd=exp_root,
        env_overrides={"PYTHONPATH": str(exp_root / "src")},
        temp_dir=tmp_path,
    )
    assert p_nb_ok.returncode == 0, (
        f"run_notebook valid.ipynb failed:\n{p_nb_ok.stdout}\n{p_nb_ok.stderr}"
    )
    p_nb_miss = e2e.invoke_entrypoint_subprocess(
        "run_notebook",
        [str(tmp_path / "missing_notebook.ipynb")],
        exp_root=exp_root,
        temp_dir=tmp_path,
    )
    assert p_nb_miss.returncode == 1 and "MISSING_NOTEBOOK" in p_nb_miss.stdout

    reg_cls = e2e.require_public_api(
        "gr_l1.domain.fences.high_energy", ["HighEnergyQuarantineRegister"]
    )
    receipts = reg_cls.get_all_receipts()
    assert len(receipts) >= 5
    for r in receipts.values() if isinstance(receipts, dict) else receipts:
        assert "QUARANTINED" in str(getattr(r, "status", r)).upper()

    hex_disk = e2e.require_public_api(
        "gr_l1.domain.regge.deficit_hexwall", ["hexagonal_disk_deficit"]
    )
    assert hex_disk(5)["gauss_bonnet_turning"] == pytest.approx(2.0 * math.pi, abs=1e-12)


@pytest.mark.tier4
@pytest.mark.f1
@pytest.mark.f2
@pytest.mark.f3
@pytest.mark.f4
@pytest.mark.f5
@pytest.mark.f6
def test_t4_w8_clean_arch_ast_ruff_mypy_docs_ps1_and_custody(
    e2e: Any, exp_root: Path, null_cone_dir: Path
) -> None:
    """T4-W8: AST domain purity, ruff, mypy strict, valid .ps1/README, and pinned custody."""
    ast_violations = e2e.check_domain_purity_ast(exp_root)
    assert not ast_violations, "Clean Architecture domain purity violations:\n" + "\n".join(
        ast_violations
    )

    ruff_proc = e2e.run_ruff_check(["src", "code/tests"], cwd=exp_root)
    assert ruff_proc.returncode == 0, f"ruff check failed:\n{ruff_proc.stdout}\n{ruff_proc.stderr}"

    mypy_proc = e2e.run_mypy_check(["src/gr_l1/domain", "src/gr_l1/application"], cwd=exp_root)
    assert mypy_proc.returncode == 0, f"mypy check failed:\n{mypy_proc.stdout}\n{mypy_proc.stderr}"

    ps1 = (exp_root / "code" / "run_notebook.ps1").read_text(encoding="utf-8")
    assert "py -3.12" in ps1 and "$PSScriptRoot\\run_notebook.py" not in ps1
    assert e2e.sha256_bytes(exp_root / "GR_REVIEW_2026-11-26.md") == e2e.PINNED_GR_REVIEW_SHA256
    assert e2e.sha256_bytes(null_cone_dir / "3_paper.pdf") == e2e.PINNED_3_PAPER_SHA256
