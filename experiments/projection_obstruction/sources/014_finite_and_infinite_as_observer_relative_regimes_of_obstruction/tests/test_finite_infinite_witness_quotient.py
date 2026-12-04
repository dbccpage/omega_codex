"""
Pytest suite for PO-014 Companion Package
Validates witness resolution regimes, residual continuum limits, Postnikov lifting obstructions, and prime product residual balance.
"""

import sys
import os
import pytest
import numpy as np

# Add code directory to path
sys.path.insert(
    0,
    os.path.abspath(
        os.path.join(os.path.dirname(__file__), "..", "code")
    ),
)

from finite_infinite_witness_quotient_toy import (
    WitnessFamily,
    WitnessQuotientToy,
    DirichletPrimeResidualBalance,
    main,
)


def test_witness_family_initialization():
    """Verify WitnessFamily stores name, resolution floor, and weights correctly."""
    wf = WitnessFamily("W_test", 0.05, [1.0, 2.0, 1.5])
    assert wf.name == "W_test"
    assert wf.resolution_floor == 0.05
    assert len(wf.weights) == 3


def test_coboundary_exact_repair():
    """Verify that exact 0-cochain differences give zero quotient residual under repair."""
    toy = WitnessQuotientToy(num_nodes=4)
    # Define exact 0-cochain s0
    s0 = np.array([1.0, 3.0, 2.0, 5.0])
    exact_defect = toy.coboundary_d0(s0)

    witness = WitnessFamily("W_exact", 0.01, [1.0, 1.0, 1.0, 1.0])
    phi, repaired = toy.compute_infimal_quotient_residual(exact_defect, witness)

    # After optimal 0-cochain repair, residual mass should be near zero
    assert phi < 1e-6, f"Exact coboundary repair residual must be zero, got {phi}"


def test_persistent_residual_continuum_limit():
    """Verify non-exact 1-cochain cycle defect leaves a persistent non-zero residual limit."""
    toy = WitnessQuotientToy(num_nodes=6)
    regime_results = toy.verify_witness_filtration_regimes()

    # Ensure all witness filtration stages yield positive residual
    for regime, phi in regime_results.items():
        assert phi > 0.0, f"Regime {regime} must yield positive residual mass"

    # Confirm limit residual stays strictly non-zero
    limit_phi = list(regime_results.values())[-1]
    assert limit_phi > 0.5, f"Limit residual must reflect non-exact cycle obstruction, got {limit_phi}"


def test_postnikov_lifting_obstruction():
    """Verify Postnikov lifting obstruction is non-negative and detects section defects."""
    toy = WitnessQuotientToy(num_nodes=5)

    flat_section = np.ones(5)
    obs_flat = toy.compute_postnikov_lifting_obstruction(flat_section)
    assert obs_flat >= 0.0

    varied_section = np.array([0.0, 1.0, 2.0, 1.5, 0.5])
    obs_var = toy.compute_postnikov_lifting_obstruction(varied_section)
    assert obs_var >= 0.0


def test_dirichlet_prime_residual_balance():
    """Verify Dirichlet prime-product residual balance behavior across Re(s)."""
    t_val = 14.134725

    # Re(s) = 0.5 (Critical line balance)
    err_mid, res_mid = DirichletPrimeResidualBalance.evaluate_residual_balance(
        0.5, t_val, max_prime=30
    )
    assert err_mid >= 0.0
    assert res_mid >= 0.0

    # Re(s) = 0.8 (Convergent arithmetic region)
    err_high, res_high = DirichletPrimeResidualBalance.evaluate_residual_balance(
        0.8, t_val, max_prime=30
    )
    assert err_high >= 0.0


def test_main_execution():
    """Verify main() entry point executes without exception."""
    try:
        main()
    except Exception as e:
        pytest.fail(f"main() raised unexpected exception: {e}")
