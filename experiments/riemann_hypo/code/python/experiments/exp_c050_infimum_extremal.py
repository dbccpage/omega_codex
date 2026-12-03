#!/usr/bin/env python3
"""Finite truncated-zero diagnostic; the normalized continuum infimum stays OPEN.

AuthorityEffect: None. Float zero ordinates and quadrature are not enclosures.
"""
from __future__ import annotations

if __name__ == "__main__":
    import sys as _rh_sys
    from pathlib import Path as _RHPath
    _rh_sys.path.insert(0, str(_RHPath(__file__).resolve().parents[1]))
    from omega_integrity.experiment_entrypoint import route_direct_entrypoint
    route_direct_entrypoint(__file__)
import json
import math
from pathlib import Path

import numpy as np
import scipy.linalg as la


def compute_infimum_extremal_evidence() -> dict:
    N = 5
    L_g = math.log(N) / 2
    zeros = [
        14.134725141734693, 21.022039638771555, 25.010857580145688,
        30.424876125859513, 32.935061587739190, 37.586178158825677,
        40.918719012147495, 43.327073280914999, 48.005150881167160,
        49.773832477672302, 52.970321477714460, 56.446247697063395,
        59.347044002602353, 60.831778524609809, 65.112544048081607,
        67.079810529494174, 69.546401711173980, 72.067157674481907,
        75.704690699083933, 77.144840068875505, 79.337375020249368,
        82.910380854086030, 84.735492980512644, 87.425274613125229,
        88.809111207634465, 92.491899270558484, 94.651344040519889,
        95.722652877905183, 98.831194218193292, 101.31785100573139,
    ]
    # Symmetric trapezoid-weighted concentration matrix; not a certified operator.
    n_slepian = 120
    xs = np.linspace(-L_g, L_g, n_slepian)
    weights = np.full(n_slepian, xs[1] - xs[0])
    weights[[0, -1]] *= 0.5
    differences = xs[:, None] - xs[None, :]
    kernel = zeros[0] / math.pi * np.sinc(zeros[0] * differences / math.pi)
    sqrt_weights = np.sqrt(weights)
    concentration_matrix = sqrt_weights[:, None] * kernel * sqrt_weights[None, :]
    max_fraction = float(la.eigvalsh(concentration_matrix)[-1])

    M_basis, n_grid = 24, 1500
    x_grid = np.linspace(0, L_g, n_grid)
    weights = np.full(n_grid, x_grid[1] - x_grid[0])
    weights[[0, -1]] *= 0.5
    # A third-order boundary zero makes the zero extension C2, unlike the old square.
    envelope = (1 - (x_grid / L_g)**2)**3
    B = np.array([envelope * np.cos(m * math.pi * x_grid / L_g) for m in range(M_basis + 1)])
    S = 2 * (B * weights) @ B.T
    C_zeros = np.array([2 * (B @ (weights * np.cos(gamma * x_grid))) for gamma in zeros])
    A_total = 2 * C_zeros.T @ C_zeros
    trials = []
    for k_null in (0, 1, 2, 3, 5, 8, 10):
        if k_null:
            _, _, Vh = la.svd(C_zeros[:k_null, :])
            null_basis = Vh[k_null:, :].T
        else:
            null_basis = np.eye(M_basis + 1)
        S_sub = null_basis.T @ S @ null_basis
        A_sub = null_basis.T @ A_total @ null_basis
        _, eigenvectors = la.eigh(A_sub, S_sub)
        coefficients = null_basis @ eigenvectors[:, 0]
        coefficients /= math.sqrt(float(coefficients.T @ S @ coefficients))
        amplitudes = C_zeros @ coefficients
        # Sum of squares is the actual truncated expression; avoid cancellation in c^T A c.
        truncated_value = float(2 * np.dot(amplitudes, amplitudes))
        trials.append({
            "requested_cancellations": k_null,
            "discrete_L2_norm_squared": float(coefficients.T @ S @ coefficients),
            "truncated_30_zero_sum": truncated_value,
            "max_cancellation_residual": float(np.max(np.abs(amplitudes[:k_null]))) if k_null else None,
            "coefficients": coefficients.tolist(),
            "sampled_fourier_values": amplitudes.tolist(),
        })
    return {
        "id": "EXP-C050-INFIMUM-EXTREMAL-REVIEWED",
        "historical_result": "experiments/exp_c050_infimum_extremal_result.json",
        "reviewed_status": "FINITE_TRUNCATED_ZERO_DIAGNOSTIC",
        "claim_type": "NUMERICAL_DIAGNOSTIC",
        "authority_effect": "None", "certificate_authority": False,
        "packet": "RH-ANALYTIC-WN", "N": N, "L_g": L_g,
        "basis": "(1-(x/L_g)^2)^3*cos(m*pi*x/L_g), |x|<=L_g, zero outside",
        "basis_dimension": M_basis + 1, "grid_points": n_grid,
        "zero_ordinates_float_inputs": zeros,
        "concentration_diagnostic": {"grid_points": n_slepian,
                                     "largest_discrete_eigenvalue": max_fraction,
                                     "one_minus_discrete_eigenvalue": 1 - max_fraction,
                                     "certified_continuum_bound": None},
        "witness_trials": trials,
        "omitted_zero_tail_bound": None,
        "continuum_infimum_status": "OPEN",
        "infimum_verdict": "OPEN",
        "g4_g5_status_after": "NOT_RESOLVED",
        "bet_dispositions": "NOT_RESOLVED",
        "limitations": [
            "These are finite sums at supplied float ordinates, not the arithmetic Weil functional.",
            "The L2 normalization and zero cancellation are discrete quadrature diagnostics, not certified identities.",
            "Smoothness of each changing witness gives no uniform tail constant as the number of canceled zeros grows.",
            "Replacing every zero by a critical-line ordinate requires an additional hypothesis; it is not an unconditional RH argument.",
            "A small finite truncated sum or fixed concentration deficit does not prove a zero continuum infimum.",
        ],
    }


def main() -> None:
    data = compute_infimum_extremal_evidence()
    dest = Path(__file__).resolve().parents[1] / "evidence/reviewed/exp_c050_infimum_extremal_result.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(data, indent=2, allow_nan=False) + "\n", encoding="utf-8", newline="\n")
    print(data["reviewed_status"])


if __name__ == "__main__":
    main()
