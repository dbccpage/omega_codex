"""Negative and positive regressions for PR #591 review and OMC-GR-2026-11-26-07..14.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib.util
import inspect
import json
import os
import socket
import subprocess
import sys
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

import gr_l1.entrypoints.run_notebook as run_notebook
from gr_l1.application.ddc.engine import DDCEngine, DDCStepCert
from gr_l1.application.ddc.growth_iterator import CellGrowthIterator
from gr_l1.application.ddc.router import DdcCascadeRouter
from gr_l1.application.pipelines.higgs_certificate import generate_certificate
from gr_l1.application.regge.l1_regge import compute_3d_regge_action_minimization
from gr_l1.application.regge.wdw_constraint import solve_joint_wdw_constraints
from gr_l1.application.solvers.network_lp import (
    _solve_l1_lp,
    multi_cycle_l1_joint,
    residual_after_gauge_fix,
    residual_c2_after_gauge_fix,
    vector_residual_after_gauge_fix,
)
from gr_l1.application.solvers.phi_l1_lp import solve_phi
from gr_l1.domain.cochain.dual_certificate import DivergenceFreeDual, PhiCertificate
from gr_l1.domain.cochain.l1_seminorm import EdgeCochain
from gr_l1.domain.cochain.network import Network
from gr_l1.domain.fences.barbero_immirzi import mcmc_valency_demo
from gr_l1.domain.fences.causal_regge_cdt import mcmc_causal_comparison
from gr_l1.domain.geometry.poset import Poset
from gr_l1.domain.geometry.simplex import compute_simplex_dihedral_angles
from gr_l1.domain.presheaf.basic_matrix import BasicMatrix, GaussianRational
from gr_l1.domain.presheaf.causal_set import CausalEvent, CausalSet
from gr_l1.domain.presheaf.decoherence import DecoherenceFunctional
from gr_l1.domain.presheaf.density import DensityMatrix, DensityMatrixCandidate
from gr_l1.domain.presheaf.quantum_presheaf import QuantumPresheaf
from gr_l1.domain.regge.monte_carlo import ReggeMonteCarloSolverAdapter, SolverInput
from gr_l1.domain.solvers.evidence import (
    Certificate,
    CertificateKind,
    SolverDiagnostics,
    SolverResult,
)
from gr_l1.domain.solvers.exact_lp import solve_exact_l1_quotient_checked
from gr_l1.domain.solvers.finite_obstruction import (
    FiniteCochainComplex,
    try_analyze_finite_cochain,
)
from gr_l1.infrastructure.rust_bridge.regge_4d_receipt import (
    default_regge_4d_receipt_path,
    load_and_verify_regge_4d_receipt,
    verify_orthogonal_pentatope_parity,
)
from gr_l1.infrastructure.trace_recorder import DDCTraceRecorder

TRIANGLE_B = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])


def test_pr591_review1_phi_certificate_requires_primal_repair_witness() -> None:
    """PR #591 #1 [P1]: Coordinated zero-residual forgery without primal witness must fail."""
    omega = np.array([1.0, 1.0, 1.0])
    _, _, cert = solve_phi(TRIANGLE_B, omega)
    assert cert.alpha is not None
    assert cert.phi1 == pytest.approx(3.0, abs=1e-9)
    assert cert.verify() is True

    forged_zero = replace(
        cert,
        phi1=0.0,
        dual_value=0.0,
        residual=EdgeCochain(np.zeros(3)),
        dual=DivergenceFreeDual(np.zeros(3)),
    )
    assert forged_zero.verify() is False

    missing_alpha = replace(cert, alpha=None)
    assert missing_alpha.verify() is False

    wrong_alpha = replace(cert, alpha=np.array([1.0, 0.0, 0.0]))
    assert wrong_alpha.verify() is False

    forged_standalone = PhiCertificate(
        phi1=0.0,
        residual=EdgeCochain(np.zeros(3)),
        dual=DivergenceFreeDual(np.zeros(3)),
        dual_value=0.0,
        B=TRIANGLE_B,
        omega=EdgeCochain(omega),
        alpha=np.zeros(3),
    )
    assert forged_standalone.verify() is False


def test_pr591_review2_certificate_and_dual_reject_nan_and_inf() -> None:
    """PR #591 #2 [P2]: Nonfinite arrays in dual factory, feasibility, or certificate must fail."""
    nan_res = DivergenceFreeDual.try_create(TRIANGLE_B, np.full(3, np.nan))
    assert nan_res.is_err() and nan_res.is_refusal()
    assert nan_res.error.code == "NON_FINITE_INPUT"

    inf_w = DivergenceFreeDual.try_create(
        TRIANGLE_B,
        np.array([1.0, 1.0, 1.0]),
        weights=np.array([np.inf, 1.0, 1.0]),
    )
    assert inf_w.is_err() and inf_w.error.code == "NON_FINITE_INPUT"

    nan_dual = DivergenceFreeDual(np.full(3, np.nan))
    assert nan_dual.is_feasible(TRIANGLE_B) is False

    _, _, cert = solve_phi(TRIANGLE_B, np.array([1.0, 1.0, 1.0]))
    assert replace(cert, dual=nan_dual).verify() is False
    assert replace(cert, residual=EdgeCochain(np.full(3, np.nan))).verify() is False
    assert replace(cert, omega=EdgeCochain(np.array([np.inf, 0.0, 0.0]))).verify() is False
    assert replace(cert, alpha=np.full(3, np.nan)).verify() is False


def test_pr591_review3_and_omc07_receipt_invariants_zero_div_and_fraction_parity(
    tmp_path: Path,
) -> None:
    """PR #591 #3 [P2] & OMC-07: Receipt enforces closed_s4/refinement, 1/0, and Fraction V^2."""
    ok_res = load_and_verify_regge_4d_receipt()
    assert ok_res.is_ok()
    receipt = ok_res.value
    parity = verify_orthogonal_pentatope_parity(receipt)
    assert parity.is_ok()
    assert type(parity.value) is Fraction
    assert parity.value == Fraction(1, 576)

    base = json.loads(default_regge_4d_receipt_path().read_text(encoding="utf-8"))

    mutations = [
        ("s4_closure.json", lambda d: d["closed_s4"].__setitem__("closure", False)),
        ("s4_nondeg.json", lambda d: d["closed_s4"].__setitem__("nondegenerate", False)),
        ("s4_simple.json", lambda d: d["closed_s4"].__setitem__("simple", False)),
        ("s4_small_v.json", lambda d: d["closed_s4"].__setitem__("vertices", 1)),
        ("ref_bound.json", lambda d: d["refinement"].__setitem__("defect_bound_holds", False)),
        ("holonomy.json", lambda d: d.__setitem__("holonomy_identity", False)),
        ("div_zero.json", lambda d: d["orthogonal_pentatope"].__setitem__("signed_volume", "1/0")),
    ]
    for filename, mutate in mutations:
        mutated = json.loads(json.dumps(base))
        mutate(mutated)
        target = tmp_path / filename
        target.write_text(json.dumps(mutated), encoding="utf-8")
        res = load_and_verify_regge_4d_receipt(target)
        assert res.is_err() and res.is_refusal(), f"Expected refusal for {filename}"


def test_pr591_review4_notebook_runner_import_does_not_require_matplotlib(
    tmp_path: Path,
) -> None:
    """PR #591 #4 [P2]: Importing gr_l1.entrypoints.run_notebook must not load matplotlib."""
    exp_dir = Path(__file__).resolve().parents[3]
    code_dir = Path(__file__).resolve().parents[1]
    shim = tmp_path / "gr_l1"
    shim.mkdir()
    (shim / "__init__.py").write_text(f"__path__ = [{str(code_dir)!r}]\n", encoding="utf-8")
    env = dict(os.environ)
    env["PYTHONPATH"] = str(tmp_path)
    cmd = [
        sys.executable,
        "-c",
        (
            "import sys; sys.modules['matplotlib'] = None; "
            "import gr_l1.entrypoints.run_notebook as rn; "
            "assert callable(rn.main)"
        ),
    ]
    proc = subprocess.run(
        cmd,
        cwd=str(exp_dir),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr


def test_pr591_review5_higgs_zero_ray_verdict_matches_computation(tmp_path: Path) -> None:
    """PR #591 #5 [P2]: Exact coboundary zero-ray verdict must match R2_linear=0.0."""
    triangle_d0 = (
        (Fraction(-1), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(-1), Fraction(1)),
        (Fraction(1), Fraction(0), Fraction(-1)),
    )
    zero_cert = generate_certificate(
        tmp_path / "zero_ray.json",
        d0=triangle_d0,
        omega_unit=(1, -1, 0),
    )
    assert zero_cert["r2_scores"]["r2_linear"] == 0.0
    assert zero_cert["ray_classification"] == "exact_coboundary_zero_ray"
    assert "R2_linear = 0.000000" in zero_cert["verdict"]
    assert "V-shaped" not in zero_cert["verdict"]

    nontrivial = generate_certificate(
        tmp_path / "nontrivial.json",
        d0=triangle_d0,
        omega_unit=(2, 0, 0),
    )
    assert nontrivial["ray_classification"] == "nontrivial_homogeneous_ray"
    assert "R2_linear = 1.000000" in nontrivial["verdict"]
    assert "V-shaped" in nontrivial["verdict"]


def test_omc_08_exact_lp_rejects_nonfinite_and_bounds_iterations() -> None:
    """OMC-08: solve_exact_l1_quotient_checked catches OverflowError/NaN and bounds pivots."""
    inf_res = solve_exact_l1_quotient_checked([float("inf")], [[1]])
    assert inf_res.is_err() and inf_res.is_refusal()
    assert inf_res.error.code == "INVALID_SCALAR"

    nan_res = solve_exact_l1_quotient_checked([float("nan")], [[1]])
    assert nan_res.is_err() and nan_res.is_refusal()
    assert nan_res.error.code == "INVALID_SCALAR"

    bounded_res = solve_exact_l1_quotient_checked([1, 1, 2], [[1], [1], [1]], max_iterations=0)
    assert bounded_res.is_err() and bounded_res.is_refusal()
    assert bounded_res.error.code == "MAX_ITERATIONS_EXCEEDED"


def test_omc_09_network_lp_empty_and_decoherence_unitary_invariance() -> None:
    """OMC-09: Empty vector mapping, nonfinite LP refusal, and basis-invariant decoherence."""
    net = Network(nodes=[0, 1], edges=[(0, 1)], faces=())
    vec_res = vector_residual_after_gauge_fix(net, {})
    assert vec_res["residual_size"] == 0.0
    assert vec_res["is_pure_gauge"] is True

    with pytest.raises(ValueError, match="finite"):
        _solve_l1_lp(np.array([[np.nan]]), np.array([1.0]))

    e0, e1 = CausalEvent(0), CausalEvent(1)
    cs = CausalSet.from_relations((e0, e1), ((0, 1),))
    qp = (
        QuantumPresheaf(cs)
        .assign_state(e0, DensityMatrix.maximally_mixed(2))
        .assign_state(e1, DensityMatrix.maximally_mixed(2))
    )
    df_zero = DecoherenceFunctional(qp, DensityMatrix.pure_state((1, 0)))
    df_one = DecoherenceFunctional(qp, DensityMatrix.pure_state((0, 1)))
    eval_zero = df_zero.evaluate((e0, e1), (e0, e1))
    eval_one = df_one.evaluate((e0, e1), (e0, e1))
    assert eval_zero.is_ok() and eval_one.is_ok()
    assert eval_one.value.norm_sq() > Fraction(0, 1)
    assert eval_one.value == eval_zero.value

    # With non-scalar local states (|0><0|), bilinear contraction distinguishes |0><0| vs |1><1|
    proj0 = DensityMatrix.pure_state((1, 0))
    qp_proj = QuantumPresheaf(cs).assign_state(e0, proj0).assign_state(e1, proj0)
    proj_zero = DecoherenceFunctional(qp_proj, DensityMatrix.pure_state((1, 0))).evaluate(
        (e0, e1), (e0, e1)
    )
    proj_one = DecoherenceFunctional(qp_proj, DensityMatrix.pure_state((0, 1))).evaluate(
        (e0, e1), (e0, e1)
    )
    assert proj_zero.is_ok() and proj_one.is_ok()
    assert proj_zero.value != proj_one.value
    assert proj_zero.value == GaussianRational.one()
    assert proj_one.value == GaussianRational.zero()

    eye2 = BasicMatrix.identity(2, GaussianRational.zero(), GaussianRational.one()).value
    op_res = df_one.evaluate_operators(eye2, eye2)
    assert op_res.is_ok()
    assert op_res.value == GaussianRational.one()

    non_herm = DensityMatrixCandidate.from_raw(
        dim=2, entries=(Fraction(1, 2), 1, 0, Fraction(1, 2))
    )
    bad_df = DecoherenceFunctional(qp, non_herm).evaluate((e0,), (e0,))
    assert bad_df.is_err() and bad_df.is_refusal()
    assert bad_df.error.code == "INVALID_DENSITY_MATRIX"


def test_omc_10_and_11_wdw_ddc_moves_router_and_growth_steps() -> None:
    """OMC-10 & OMC-11: Model scope tags, invalid move_type, nilpotency, and early-exit steps."""
    regge_res = compute_3d_regge_action_minimization()
    assert regge_res["model_scope"] == "fixed_valency_zero_dof_l1_evaluation"

    wdw_res = solve_joint_wdw_constraints(
        [0, 1], [(0, 1)], {(0, 1): 0.0}, {0: 1.0, 1: -1.0}, tol=1e-10
    )
    assert wdw_res["constraint_model"] == "diagonal_kinetic_proxy_uncoupled_h_perp"
    assert wdw_res["is_certified"] is True

    mc_res = ReggeMonteCarloSolverAdapter().solve(
        SolverInput(problem_id="mc", data={"n_hinges": 4, "n_steps": 20, "seed": 1})
    )
    assert mc_res.certificate.witness_data["equilibrium_certified"] is False

    net = Network(nodes=[0, 1, 2], edges=[(0, 1), (1, 2), (2, 0)], faces=())
    engine = DDCEngine(net)
    engine.run_foundation({(0, 1): 1.0, (1, 2): 0.0, (2, 0): -1.0})
    with pytest.raises(ValueError, match="Unknown DDC move_type"):
        engine.step_ddc(move_type="bogus")

    bad_step_cert = DDCStepCert(
        before_hash="z" * 64,
        after_hash="z" * 64,
        move_type="exact_d0",
        delta_phi1=0.0,
        delta_gamma2=0.0,
    )
    assert bad_step_cert.is_valid() is False

    with pytest.raises(ValueError, match="nilpotency"):
        DdcCascadeRouter(TRIANGLE_B, np.array([[1.0, 1.0, 0.0]]))

    poset = Poset(num_vertices=3, edges=[(0, 1), (1, 2), (2, 0)])
    it_res = CellGrowthIterator(max_steps=50).iterate(poset, np.array([1.0, 0.0, -1.0]))
    assert it_res.steps < 50


def test_omc_12_to_14_bounds_notebook_evidence_and_trace_sink(tmp_path: Path) -> None:
    """OMC-12..14: k_range bounds, bool guard, nbclient runner, certified evidence, atomic trace."""
    bi_res = mcmc_valency_demo(n_steps=20, k_range=(10, 15), seed=42)
    assert set(bi_res["fractions"].keys()) == {10, 11, 12, 13, 14, 15}
    cdt_res = mcmc_causal_comparison(n_steps=20, k_range=(10, 15), seed=42)
    assert cdt_res["k_range"] == (10, 15)

    with pytest.raises(ValueError, match="positive and finite"):
        compute_simplex_dihedral_angles([0, 1], {(0, 1): True}, 1)  # type: ignore[dict-item]

    nb_res = run_notebook.execute_notebook(tmp_path / "does_not_exist.ipynb")
    assert nb_res.is_err() and nb_res.error.code == "MISSING_NOTEBOOK"
    assert "exec(" not in inspect.getsource(run_notebook)

    with pytest.raises(ValueError, match="converged"):
        SolverResult.new_certified(object(), SolverDiagnostics(converged=False))
    with pytest.raises(ValueError, match="Certificate"):
        SolverResult.new_certified(object(), SolverDiagnostics(converged=True, certificates=()))
    valid_cert_res = SolverResult.new_certified(
        42,
        SolverDiagnostics(
            converged=True,
            primal_dual_gap=0.0,
            tolerance=1e-6,
            certificates=(Certificate(CertificateKind.DualWitness, b"witness"),),
        ),
    )
    assert valid_cert_res.value == 42

    bad_complex = FiniteCochainComplex.from_rows(
        (3, 3, 1), ((-1, 1, 0), (0, -1, 1), (-1, 0, 1)), ((1, 1, -1),)
    )
    analysis_res = try_analyze_finite_cochain(bad_complex, (1, 2, 3))
    assert analysis_res.is_ok()

    recorder = DDCTraceRecorder(trace_dir=str(tmp_path / "trace"))
    recorder.emit(
        {
            "operation_type": "TEST",
            "tape_token": "E",
            "residual_before": 1.0,
            "residual_after": 0.5,
        }
    )
    assert (tmp_path / "trace" / "latest_ddc_trace.json").is_file()
    assert not (tmp_path / "trace" / ".write_probe").exists()


def test_pr591_round3_finding1_small_nonzero_rational_ray_is_not_zero_coboundary(
    tmp_path: Path,
) -> None:
    """PR #591 R3 #1: Small nonzero Fraction rays (1e-14, 1e-400) are not zero coboundaries."""
    tiny_cert = generate_certificate(
        tmp_path / "tiny_ray.json",
        omega_unit=(Fraction(1, 10**14), 0, 0),
    )
    assert tiny_cert["exact_unit_quotient"] == str(Fraction(1, 10**14))
    assert tiny_cert["ray_classification"] == "nontrivial_homogeneous_ray"
    assert tiny_cert["fits"]["linear_coeffs"][0] == pytest.approx(1e-14, rel=1e-6)
    assert tiny_cert["r2_scores"]["r2_linear"] == pytest.approx(1.0, abs=1e-6)
    assert "exact coboundary" not in tiny_cert["verdict"]
    assert "V-shaped" in tiny_cert["verdict"]

    underflow_cert = generate_certificate(
        tmp_path / "underflow_ray.json",
        omega_unit=(Fraction(1, 10**400), 0, 0),
    )
    assert underflow_cert["exact_unit_quotient"] == str(Fraction(1, 10**400))
    assert underflow_cert["ray_classification"] == "nontrivial_homogeneous_ray"
    assert underflow_cert["r2_scores"]["r2_linear"] == pytest.approx(1.0, abs=1e-6)
    assert underflow_cert["fits"]["scaled_by_exact_unit_quotient"] is True
    assert underflow_cert["fits"]["linear_coeffs"][0] == pytest.approx(1.0, abs=1e-6)
    assert "exact coboundary" not in underflow_cert["verdict"]


def test_pr591_round3_finding2_decoherence_rejects_invalid_and_unnormalized_local_states() -> None:
    """PR #591 R3 #2: Float inputs, indefinite candidates, and unnormalized local states fail."""
    e0, e1 = CausalEvent(0), CausalEvent(1)
    cs = CausalSet.from_relations((e0, e1), ((0, 1),))
    init_zero = DensityMatrix.pure_state((1, 0))

    float_nan_res = DensityMatrix.try_from_raw(2, (float("nan"), 0, 0, 0))
    assert float_nan_res.is_err() and float_nan_res.is_refusal()
    assert float_nan_res.error.code == "FLOAT_FORBIDDEN"

    indef_local = DensityMatrixCandidate.from_raw(2, (2, 0, 0, -1))
    assert QuantumPresheaf(cs).try_assign_state(e0, indef_local).is_err()

    qp_indef = QuantumPresheaf(cs).assign_state(e0, indef_local).assign_state(e1, indef_local)
    df_indef = DecoherenceFunctional(qp_indef, init_zero)
    indef_eval = df_indef.evaluate((e0, e1), (e0, e1))
    assert indef_eval.is_err() and indef_eval.is_refusal()
    assert indef_eval.error.code == "INVALID_DENSITY_MATRIX"
    assert df_indef.try_born_probability((e0, e1)).is_err()
    with pytest.raises(ValueError, match="INVALID_DENSITY_MATRIX"):
        df_indef.born_probability((e0, e1))

    unnorm_local = DensityMatrixCandidate.from_raw(2, (4, 0, 0, 0))
    assert QuantumPresheaf(cs).try_assign_state(e0, unnorm_local).is_err()
    qp_unnorm = QuantumPresheaf(cs).assign_state(e0, unnorm_local).assign_state(e1, unnorm_local)
    df_unnorm = DecoherenceFunctional(qp_unnorm, init_zero)
    unnorm_eval = df_unnorm.evaluate((e0, e1), (e0, e1))
    assert unnorm_eval.is_err() and unnorm_eval.is_refusal()
    assert unnorm_eval.error.code == "UNNORMALIZED_STATE"


def test_pr591_round3_finding3_receipt_loader_enforces_orthogonal_pentatope_parity(
    tmp_path: Path,
) -> None:
    """PR #591 R3 #3: Loader enforces orthogonal-pentatope parity before claiming parity scope."""
    base = json.loads(default_regge_4d_receipt_path().read_text(encoding="utf-8"))
    base["orthogonal_pentatope"]["signed_volume"] = "1/12"
    base["orthogonal_pentatope"]["volume_squared"] = "1/144"
    bad_parity_path = tmp_path / "wrong_pentatope_parity.json"
    bad_parity_path.write_text(json.dumps(base), encoding="utf-8")

    res = load_and_verify_regge_4d_receipt(bad_parity_path)
    assert res.is_err() and res.is_refusal()
    assert res.error.code == "PARITY_MISMATCH"


def test_pr591_round3_finding4_notebook_missing_kernel_and_trivial_execution(
    tmp_path: Path,
) -> None:
    """PR #591 R3 #4: Missing kernel returns Err(MISSING_KERNEL); valid 1-cell notebook executes."""
    assert "type: ignore" not in inspect.getsource(run_notebook)

    nb_payload = {
        "cells": [
            {
                "cell_type": "code",
                "execution_count": None,
                "id": "cell-1",
                "metadata": {},
                "outputs": [],
                "source": ["val = 1 + 1\n", "print(val)\n"],
            }
        ],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    nb_path = tmp_path / "trivial_ok.ipynb"
    nb_path.write_text(json.dumps(nb_payload), encoding="utf-8")

    has_runner = all(
        importlib.util.find_spec(pkg) is not None
        for pkg in ("nbformat", "nbclient", "jupyter_client")
    )
    missing_kernel_res = run_notebook.execute_notebook(
        nb_path,
        timeout=5,
        kernel_name="nonexistent_kernel_xyz_999",
    )
    assert missing_kernel_res.is_err() and missing_kernel_res.is_refusal()
    if has_runner:
        assert missing_kernel_res.error.code == "MISSING_KERNEL"
        from jupyter_client.kernelspec import KernelSpecManager

        specs = KernelSpecManager().find_kernel_specs()
        can_bind_loopback = True
        try:
            with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as probe_sock:
                probe_sock.bind(("127.0.0.1", 0))
        except OSError:
            can_bind_loopback = False

        live_res = run_notebook.execute_notebook(nb_path, timeout=30, kernel_name="python3")
        if "python3" in specs and can_bind_loopback:
            assert live_res.is_ok()
            assert live_res.value == nb_path
        elif "python3" in specs:
            assert live_res.is_err() and live_res.is_refusal()
            assert live_res.error.code == "NOTEBOOK_EXECUTION_FAILED"
        else:
            assert live_res.is_err() and live_res.error.code == "MISSING_KERNEL"
    else:
        assert missing_kernel_res.error.code == "MISSING_NOTEBOOK_RUNNER"


def test_pr591_round3_finding5_finite_cochain_try_analyze_catches_zero_division() -> None:
    """PR #591 R3 #5: Zero-denominator rational string returns Err instead of ZeroDivisionError."""
    cpx = FiniteCochainComplex.from_rows((1, 1, 0), ((1,),), ())
    zero_div_res = try_analyze_finite_cochain(cpx, ("1/0",))
    assert zero_div_res.is_err() and zero_div_res.is_refusal()
    assert zero_div_res.error.code == "COCHAIN_ANALYSIS_FAILED"

    bad_str_res = try_analyze_finite_cochain(cpx, ("bad",))
    assert bad_str_res.is_err() and bad_str_res.is_refusal()
    assert bad_str_res.error.code == "COCHAIN_ANALYSIS_FAILED"


def test_finite_indefinite_extreme_density_state_and_operator_overflow_refusals() -> None:
    """PR #593 P2: Exact 10**308 indefinite state and float/complex inputs return typed Err."""
    chain = (CausalEvent(0), CausalEvent(1))
    causal_set = CausalSet.from_relations(chain, ((0, 1),))

    float_try = DensityMatrix.try_from_raw(3, (1e308 + 0j, 0j, 0j, 0j, -1e308 + 0j, 0j, 0j, 0j, 1))
    assert float_try.is_err() and float_try.is_refusal()
    assert float_try.error.code == "FLOAT_FORBIDDEN"

    local = DensityMatrixCandidate.from_raw(
        3,
        (
            10**308,
            0,
            0,
            0,
            -(10**308),
            0,
            0,
            0,
            1,
        ),
    )
    assert local.is_hermitian() is True
    assert local.trace() == GaussianRational.one()
    assert local.is_positive_semidefinite() is False
    assert local.is_valid_state() is False
    assert QuantumPresheaf(causal_set).try_assign_state(chain[0], local).is_err()

    presheaf = QuantumPresheaf(causal_set, states=((0, local), (1, local)))
    initial = DensityMatrix.pure_state((1, 0, 0))
    functional = DecoherenceFunctional(presheaf, initial)

    result = functional.evaluate(chain, chain)
    assert result.is_err() and result.is_refusal()
    assert result.error.code == "INVALID_DENSITY_MATRIX"

    for scalar_call in (
        lambda: functional.amplitude(chain),
        lambda: functional.born_probability(chain),
        lambda: functional.interference(chain, chain),
        lambda: functional.sorkin_third_order(chain, chain[:1], chain[1:]),
    ):
        with pytest.raises(ValueError, match="INVALID_DENSITY_MATRIX"):
            scalar_call()

    bad_initial_func = DecoherenceFunctional(QuantumPresheaf(causal_set), local)
    assert bad_initial_func.evaluate(chain, chain).error.code == "INVALID_DENSITY_MATRIX"

    valid_func = DecoherenceFunctional(
        QuantumPresheaf(causal_set),
        DensityMatrix.maximally_mixed(2),
    )
    float_ops = ((1e308, 1e308), (1e308, 1e308))
    op_float_refusal = valid_func.evaluate_operators(float_ops, float_ops)
    assert op_float_refusal.is_err() and op_float_refusal.is_refusal()
    assert op_float_refusal.error.code == "FLOAT_FORBIDDEN"

    exact_huge_ops = ((10**308, 10**308), (10**308, 10**308))
    exact_op_ok = valid_func.evaluate_operators(exact_huge_ops, exact_huge_ops)
    assert exact_op_ok.is_ok()
    assert exact_op_ok.value == GaussianRational(Fraction(2 * 10**616, 1), Fraction(0, 1))


def test_presheaf_negative_tolerance_and_network_lp_unknown_method_refusals() -> None:
    """Reject negative tolerance in QuantumPresheaf and unknown method strings in network_lp."""
    e0, e1 = CausalEvent(0), CausalEvent(1)
    cs = CausalSet.from_relations((e0, e1), ((0, 1),))
    qp = (
        QuantumPresheaf(cs, event_indexed_qubits=True)
        .assign_state(e0, DensityMatrix.maximally_mixed(2))
        .assign_state(e1, DensityMatrix.maximally_mixed(4))
    )
    ok_overlap = qp.try_overlap_compatibility()
    assert ok_overlap.is_ok() and ok_overlap.value.is_compatible is True
    assert qp.is_consistent() == (True, [])

    neg_overlap = qp.try_overlap_compatibility(tolerance=-1)
    assert neg_overlap.is_err() and neg_overlap.is_refusal()
    assert neg_overlap.error.code == "INVALID_TOLERANCE"

    with pytest.raises(ValueError, match="INVALID_TOLERANCE"):
        qp.is_consistent(tolerance=Fraction(-1, 2))

    net = Network(nodes=[0, 1, 2], edges=[(0, 1), (1, 2), (0, 2)], faces=())
    with pytest.raises(ValueError, match="Unknown gauge-fix method"):
        residual_after_gauge_fix(net, {(0, 1): 1.0, (1, 2): 1.0, (0, 2): 0.0}, method="bogus")
    with pytest.raises(ValueError, match="Unknown vector gauge-fix method"):
        vector_residual_after_gauge_fix(
            net,
            {(0, 1): np.array([1.0, 0.0])},
            method="bogus",
        )
    empty_net = Network(nodes=[0], edges=[], faces=())
    with pytest.raises(ValueError, match="Unknown gauge-fix method"):
        residual_after_gauge_fix(empty_net, {}, method="L1")
    with pytest.raises(ValueError, match="Unknown vector gauge-fix method"):
        vector_residual_after_gauge_fix(empty_net, {}, method="l2")


def test_network_lp_residual_after_gauge_fix_rejects_nonfinite_and_bool() -> None:
    """residual_after_gauge_fix must reject NaN, Inf, and bool edge values across l1 and l2."""
    net = Network(nodes=[0, 1, 2], edges=[(0, 1), (1, 2), (0, 2)], faces=())
    empty_net = Network(nodes=[0], edges=[], faces=())
    for bad_val in (float("nan"), float("inf"), -float("inf"), True, False, np.bool_(True)):
        for method in ("l1", "l2"):
            with pytest.raises(ValueError, match="finite"):
                residual_after_gauge_fix(net, {(0, 1): bad_val}, method=method)
            with pytest.raises(ValueError, match="finite"):
                residual_after_gauge_fix(empty_net, {(0, 1): bad_val}, method=method)


def test_network_lp_sibling_solvers_reject_nonfinite_bool_and_handle_zero_dim() -> None:
    """Sibling network_lp entrypoints enforce finite/non-bool contracts and k_dim == 0."""
    net_tri = Network(nodes=[0, 1, 2], edges=[(0, 1), (1, 2), (0, 2)], faces=[(0, 1, 2)])
    net_nofaces = Network(nodes=[0, 1, 2], edges=[(0, 1), (1, 2), (0, 2)], faces=())
    net_empty = Network(nodes=[0], edges=[], faces=())

    for bad_val in (float("nan"), float("inf"), -float("inf"), True, False, np.bool_(True)):
        for target_net in (net_tri, net_nofaces, net_empty):
            with pytest.raises(ValueError, match="finite"):
                multi_cycle_l1_joint(target_net, {(0, 1): bad_val})
        for target_net in (net_tri, net_nofaces):
            with pytest.raises(ValueError, match="finite"):
                residual_c2_after_gauge_fix(target_net, {(0, 1, 2): bad_val})

    bad_vecs = (
        np.array([True, False]),
        np.array([True, 1.0], dtype=object),
        np.array([np.bool_(False), 1.0], dtype=object),
        np.array([float("nan"), 0.0]),
        np.array([float("inf"), 0.0]),
        np.array([-float("inf"), 0.0]),
    )
    for bad_vec in bad_vecs:
        for method in ("so_k_l2", "so_k_l1"):
            for target_net in (net_tri, net_nofaces, net_empty):
                with pytest.raises(ValueError, match="finite"):
                    vector_residual_after_gauge_fix(
                        target_net, {(0, 1): bad_vec}, method=method
                    )

    for method in ("so_k_l2", "so_k_l1"):
        zero_res = vector_residual_after_gauge_fix(
            net_nofaces, {(0, 1): np.zeros(0, dtype=float)}, method=method
        )
        assert zero_res["residual_size"] == 0.0
        assert zero_res["is_pure_gauge"] is True
        assert all(arr.shape == (0,) for arr in zero_res["residual"].values())
        assert all(arr.shape == (0,) for arr in zero_res["potentials"].values())


def test_default_notebook_path_is_shipped() -> None:
    """PR #593: Default reviewer notebook path resolves to a shipped file."""
    path = run_notebook.default_notebook_path()
    assert path.is_file()
