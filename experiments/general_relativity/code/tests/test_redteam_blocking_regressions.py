"""Failing-first negative regression tests for OMC-GR-2026-11-26-01..06.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

from gr_l1.application.ddc.cascade_solver import CascadeSolver
from gr_l1.application.fences.l1_topological_defects import (
    derive_cosmological_constant_residual,
    evaluate_c3_hodge_split_inflation,
)
from gr_l1.application.pipelines.higgs_certificate import generate_certificate
from gr_l1.application.solvers.dual_witness import DualCertifiedL1Solver
from gr_l1.domain.cochain.holonomy import verify_u3_gauge_d_invariance
from gr_l1.domain.cochain.network import Network
from gr_l1.infrastructure.legacy_quarantine.regge_susy_saturation_solver import (
    ReggeSUSYSaturationSolverAdapter,
)
from gr_l1.infrastructure.legacy_quarantine.solver import SolverCertificate, SolverOutput


def test_omc_06_u3_gauge_invariance_nonscalar_diagonal_link() -> None:
    """OMC-GR-2026-11-26-06: Non-scalar diagonal U(3) link must remain D-invariant."""
    diag_link = np.diag([0.9, 0.5, 0.2]).astype(complex)
    t_expected = diag_link @ diag_link @ diag_link
    d_expected = float(np.trace(np.eye(3) - t_expected.conj().T @ t_expected).real / 3.0)

    inv = verify_u3_gauge_d_invariance(seed=17, link_matrix=diag_link)
    assert abs(inv.d_baseline - d_expected) < 1e-12
    assert inv.invariant_within_tol is True
    assert inv.difference < 1e-12


def test_omc_02_hollow_3cycle_attach_normal_cell_syncs_ddc_engine() -> None:
    """OMC-GR-2026-11-26-02: Hollow 3-cycle attachment syncs CascadeSolver and DDCEngine."""
    net = Network(nodes=[0, 1, 2], edges=[(0, 1), (1, 2), (2, 0)], faces=())
    omega = {(0, 1): 1.0, (1, 2): 1.0, (2, 0): 1.0}

    solver = CascadeSolver(net)
    receipt = solver.solve(omega, enable_cell_attachment=True)

    assert receipt.attached_cells == [(0, 1, 2)]
    assert solver.network.faces == ((0, 1, 2),)
    assert solver.ddc_engine.network.faces == ((0, 1, 2),)
    assert receipt.terminal_status == "ExactCellAttached"
    assert receipt.final_residual_size == pytest.approx(0.0, abs=1e-9)
    assert receipt.is_solved() is True


def test_omc_03_dual_certified_solver_strict_tol_failure() -> None:
    """OMC-GR-2026-11-26-03: Dual witness checker must enforce caller tol strictly."""
    from gr_l1.application.solvers.degree2_dual_witness import (
        verify_degree2_primal_dual_witness,
    )
    from gr_l1.application.solvers.dual_witness import verify_primal_dual_witness

    d0 = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])
    omega = np.array([1.0, 1.0, 1.0])
    alpha = np.array([0.0, 0.0, 0.0])

    # Positive control: exact triangle dual witness passes at strict tol=1e-10
    assert (
        verify_primal_dual_witness(omega, d0, alpha, np.array([1.0, 1.0, 1.0]), tol=1e-10)
        is True
    )
    assert (
        verify_degree2_primal_dual_witness(omega, d0, alpha, np.array([1.0, 1.0, 1.0]), tol=1e-10)
        is True
    )

    # Negative controls: 5e-8 violations previously masked by max(1e-7, tol * 10) floor
    assert (
        verify_primal_dual_witness(omega, d0, alpha, np.array([1.0, 1.0, 1.0 + 5e-8]), tol=1e-10)
        is False
    )
    assert (
        verify_primal_dual_witness(
            omega, d0, alpha, np.array([1.0 - 5e-8, 1.0, 1.0]), tol=1e-10
        )
        is False
    )
    assert (
        verify_degree2_primal_dual_witness(
            omega, d0, alpha, np.array([1.0, 1.0, 1.0 - 5e-8]), tol=1e-10
        )
        is False
    )

    res = DualCertifiedL1Solver(tol=1e-10).solve(omega, d0)
    assert res.is_certified is True
    assert res.dual_divergence_norm <= 1e-10
    assert res.duality_gap <= 1e-10


def test_omc_01_c3_hodge_split_inflation_and_signed_regge_action() -> None:
    """OMC-GR-2026-11-26-01: Live phi_1 computation and signed Regge action preservation."""
    split_res = evaluate_c3_hodge_split_inflation([0.0, 2.0, 0.0])
    assert split_res["phi_1"] == pytest.approx(2.0, abs=1e-12)
    assert split_res["r_rep"] == pytest.approx(1.0, abs=1e-12)

    cosmo_res = derive_cosmological_constant_residual([6, 6, 6, 6])
    assert cosmo_res["signed_mean_action"] < 0.0
    assert cosmo_res["is_dark_energy_derived"] is False


def test_omc_04_higgs_certificate_live_cochain_coupling(tmp_path: Path) -> None:
    """OMC-GR-2026-11-26-04: Higgs certificate evaluates live L1 quotient along rays."""
    triangle_d0 = (
        (Fraction(-1), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(-1), Fraction(1)),
        (Fraction(1), Fraction(0), Fraction(-1)),
    )

    exact_cert = generate_certificate(
        tmp_path / "exact_coboundary.json",
        d0=triangle_d0,
        omega_unit=(1, -1, 0),
    )
    assert exact_cert["live_quotient_evaluated"] is True
    assert max(abs(c) for c in exact_cert["fits"]["linear_coeffs"]) < 1e-12

    scaled_cert = generate_certificate(
        tmp_path / "scaled_cycle.json",
        d0=triangle_d0,
        omega_unit=(2, 0, 0),
    )
    assert scaled_cert["live_quotient_evaluated"] is True
    assert scaled_cert["fits"]["linear_coeffs"][0] == pytest.approx(2.0, abs=1e-6)
    assert scaled_cert["r2_scores"]["r2_linear"] == pytest.approx(1.0, abs=1e-6)


def test_omc_05_quarantine_verifier_fail_closed() -> None:
    """OMC-GR-2026-11-26-05: Quarantine BaseSolver.verify_output rejects invalid status/hash."""
    adapter = ReggeSUSYSaturationSolverAdapter()
    witness = {"ok": 1}
    good_hash = hashlib.sha256(
        json.dumps(witness, sort_keys=True, default=str).encode("utf-8")
    ).hexdigest()

    obstructed_output = SolverOutput(
        problem_id="p-obs",
        solver_id=adapter.solver_id,
        status="OBSTRUCTED",
        residual_mass=3.0,
        residual_vector=(1.0, 1.0, 1.0),
        certificate=SolverCertificate("RESIDUAL_BOUND", witness, True, good_hash),
        metadata={},
        authority_effect="None",
    )
    checked_obs = adapter.verify_output(obstructed_output)
    assert checked_obs.is_valid is False

    tampered_output = SolverOutput(
        problem_id="p-tamper",
        solver_id=adapter.solver_id,
        status="SOLVED",
        residual_mass=0.0,
        residual_vector=(0.0, 0.0, 0.0),
        certificate=SolverCertificate("RESIDUAL_BOUND", witness, True, "f" * 64),
        metadata={},
        authority_effect="None",
    )
    checked_tamper = adapter.verify_output(tampered_output)
    assert checked_tamper.is_valid is False
