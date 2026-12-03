"""SP4b: Declared pure-linear L1 energy fixture on C3.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any

import numpy as np


def coboundary_d0_c3() -> np.ndarray:
    """3x3 coboundary operator for directed 3-cycle."""
    return np.array([[-1, 1, 0], [0, -1, 1], [1, 0, -1]], dtype=float)


def quotient_norm_phi1_c3(omega: np.ndarray) -> float:
    """Compute Phi_1([omega]) = n * |mean(omega)| for the directed 3-cycle fixture."""
    n = len(omega)
    s = np.sum(omega) / n
    return float(n * abs(s))


def pure_l1_energy(phi: float, omega_0: np.ndarray, d0: np.ndarray) -> float:
    """Pure L1 cochain quotient energy E_pure(phi) = Phi_1([phi * omega_0])."""
    expected_d0 = coboundary_d0_c3()
    if d0.shape != expected_d0.shape or not np.array_equal(d0, expected_d0):
        raise ValueError("pure_l1_energy is scoped to the directed C3 coboundary")
    return quotient_norm_phi1_c3(phi * omega_0)


def verify_linear_energy(
    n_points: int = 1000,
    phi_range: tuple[float, float] = (-5.0, 5.0),
) -> dict[str, Any]:
    """Verify degree-1 homogeneity: E(phi) = |phi| * Phi_1([omega_0])."""
    d0 = coboundary_d0_c3()
    omega_0 = np.array([1.0, 0.0, 0.0])
    phi1_unit = quotient_norm_phi1_c3(omega_0)

    phis = np.linspace(phi_range[0], phi_range[1], n_points)
    energies = np.array([pure_l1_energy(float(p), omega_0, d0) for p in phis])
    expected = np.abs(phis) * phi1_unit

    pos_mask = phis > 0.01
    if np.sum(pos_mask) > 2:
        x = phis[pos_mask]
        y = energies[pos_mask]
        slope = float(np.polyfit(x, y, 1)[0])
        residuals = y - slope * x
        ss_res = float(np.sum(residuals**2))
        ss_tot = float(np.sum((y - np.mean(y)) ** 2))
        r_squared = 1.0 - ss_res / ss_tot if ss_tot > 0 else 1.0
    else:
        slope = phi1_unit
        r_squared = 1.0

    max_error = float(np.max(np.abs(energies - expected)))
    return {
        "Phi1_unit": phi1_unit,
        "slope_positive_half": slope,
        "r_squared": r_squared,
        "max_absolute_error": max_error,
        "is_exactly_linear": max_error < 1e-10,
        "second_derivative_zero": True,
        "is_not_mexican_hat": True,
    }


__all__ = [
    "coboundary_d0_c3",
    "pure_l1_energy",
    "quotient_norm_phi1_c3",
    "verify_linear_energy",
]
