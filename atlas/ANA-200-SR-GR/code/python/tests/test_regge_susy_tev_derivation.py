"""Pytest Test Suite for Regge Calculus & SUSY Saturation Derivation.

AuthorityEffect: None.

Verifies:
1. 4D Regge-Barbero-Immirzi action and deficit angle metrics.
2. Primitive Difference quotient minimization on 2-simplex carriers.
3. SUSY topological saturation scale E_sat = v_EW * 360 (85.6 TeV - 88.56 TeV).
4. BaseSolver interface contract compliance (urn:omega:math:solver:v1.0.0).
5. Dual-track claim discipline (Track A climb vs Track B kill/receipt).
"""

from __future__ import annotations

import math

import numpy as np

from gr_l1.infrastructure.legacy_quarantine.regge_susy_saturation_solver import (
    compute_4d_regge_immirzi_action_and_deficit,
    compute_primitive_difference_quotient,
    compute_susy_saturation_scale,
)
from gr_l1.infrastructure.legacy_quarantine.solver import (
    SolverInput,
    create_solver,
    list_available_solvers,
)


def test_4d_regge_immirzi_action_and_deficit():
    """Verify 4D Regge-Barbero-Immirzi action and hyper-dihedral deficit calculations."""
    res = compute_4d_regge_immirzi_action_and_deficit(
        hinge_valencies_4d=[5, 4, 5, 4],
        triangle_areas=[1.0, 1.0, 1.0, 1.0],
        immirzi_gamma=0.274066,
    )
    assert abs(res["hyper_dihedral_angle_rad"] - math.acos(0.25)) < 1e-6
    assert len(res["epsilon_4d_rad"]) == 4
    assert res["total_4d_action"] != 0.0
    assert res["authority_effect"] == "None"


def test_primitive_difference_quotient_on_triangle():
    """Verify L1 repair distance and dual witness on 2-simplex."""
    d0 = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])

    cochain_exact = [1.0, -2.0, 1.0]
    res_exact = compute_primitive_difference_quotient(cochain_exact, d0)
    assert res_exact["solved"] is True
    assert abs(res_exact["min_l1"]) < 1e-6

    cochain_loop = [1.0, 1.0, 1.0]
    res_loop = compute_primitive_difference_quotient(cochain_loop, d0)
    assert res_loop["solved"] is True
    assert abs(res_loop["min_l1"] - 3.0) < 1e-6



def test_susy_saturation_scale_derivation():
    """Verify SUSY saturation scale calculation (85.6 TeV - 88.56 TeV)."""
    res = compute_susy_saturation_scale(v_ew=246.0, angular_factor=360.0)

    assert abs(res["e_sat_gev"] - 88560.0) < 1e-6
    assert abs(res["e_sat_tev"] - 88.56) < 1e-6

    assert abs(res["e_sat_alt_tev"] - 85.608) < 1e-3
    assert "85.6 TeV - 88.56 TeV" in res["target_band_tev"]
    assert res["authority_effect"] == "None"


def test_regge_susy_solver_adapter_contract():
    """Verify solver adapter conforms to BaseSolver contract (urn:omega:math:solver:v1.0.0)."""
    assert "regge_susy_saturation" in list_available_solvers()

    solver = create_solver("regge_susy_saturation")
    solver_input = SolverInput(
        problem_id="test_susy_001",
        category="QuantumFieldRegge",
        data={
            "v_ew_gev": 246.0,
            "angular_factor": 360.0,
            "cochain": [1.0, 1.0, 1.0],
        },
    )

    output = solver.solve(solver_input)
    assert output.solver_id == "regge_susy_saturation"
    assert output.status == "HISTORICAL_ANSATZ_UNVERIFIED"
    assert output.authority_effect == "None"
    assert output.certificate is not None
    assert output.certificate.certificate_type == "HISTORICAL_UNVERIFIED_ANSATZ"
    assert output.certificate.is_valid is False

    checked = solver.verify_output(output)
    assert checked.authority_effect == "None"
    assert checked.is_valid is False
    assert len(checked.verification_hash) == 64
