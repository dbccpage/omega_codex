"""SP1: L1 Hodge-split calculations on the directed 3-cycle C3.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any

import numpy as np


def coboundary_d0_cycle(n: int) -> np.ndarray:
    """Build the n x n coboundary operator d0 for the directed n-cycle C_n."""
    mat = np.zeros((n, n), dtype=float)
    for i in range(n):
        mat[i, i] = -1.0
        mat[i, (i + 1) % n] = 1.0
    return mat


def hodge_decomposition_cn(
    omega: np.ndarray, n: int | None = None
) -> dict[str, Any]:
    """Compute the L2 Hodge decomposition on the directed n-cycle."""
    if n is None:
        n = len(omega)
    omega = np.asarray(omega, dtype=float)
    s = float(np.sum(omega) / n)
    h = np.full(n, s)
    exact = omega - h
    return {"s": s, "h_L2": h, "exact_L2": exact}


def compute_split_inflation(omega: np.ndarray) -> dict[str, float]:
    """Compute R_split, R_rep, Phi_1, Phi_2, and their ratio on C3."""
    omega = np.asarray(omega, dtype=float)
    if len(omega) != 3:
        raise ValueError("omega must be a 3-vector for C3")

    norm1_omega = float(np.sum(np.abs(omega)))
    if norm1_omega == 0:
        return {
            "R_split": float("nan"),
            "R_rep": float("nan"),
            "Phi1": 0.0,
            "Phi2": 0.0,
            "ratio": float("nan"),
        }

    decomp = hodge_decomposition_cn(omega, 3)
    s = decomp["s"]
    h = decomp["h_L2"]
    exact = decomp["exact_L2"]

    norm1_h = float(np.sum(np.abs(h)))
    norm1_exact = float(np.sum(np.abs(exact)))
    r_split = (norm1_exact + norm1_h) / norm1_omega
    phi1 = 3.0 * abs(s)
    phi2 = float(np.sqrt(3.0) * abs(s))

    if abs(s) < 1e-15:
        r_rep = float("nan")
        ratio = float("nan")
    else:
        r_rep = norm1_h / phi1
        ratio = phi1 / phi2

    return {
        "R_split": r_split,
        "R_rep": r_rep,
        "Phi1": phi1,
        "Phi2": phi2,
        "ratio": ratio,
    }


def compute_split_inflation_cn(omega: np.ndarray, n: int) -> dict[str, Any]:
    """Compute R_split on the directed n-cycle C_n."""
    omega = np.asarray(omega, dtype=float)
    if len(omega) != n:
        raise ValueError(f"omega length {len(omega)} must equal cycle size {n}")

    norm1_omega = float(np.sum(np.abs(omega)))
    if norm1_omega == 0:
        return {"R_split": float("nan"), "n": n}

    decomp = hodge_decomposition_cn(omega, n)
    norm1_h = float(np.sum(np.abs(decomp["h_L2"])))
    norm1_exact = float(np.sum(np.abs(decomp["exact_L2"])))
    return {"R_split": (norm1_exact + norm1_h) / norm1_omega, "n": n}


def sample_split_bound_c3(
    n_samples: int = 100_000, seed: int = 42
) -> dict[str, Any]:
    """Search random normalized cochains for a counterexample to 7/3."""
    rng = np.random.default_rng(seed)
    max_r = 0.0
    max_omega = None

    for _ in range(n_samples):
        omega = rng.standard_normal(3)
        norm = float(np.sum(np.abs(omega)))
        if norm < 1e-15:
            continue
        omega /= norm
        result = compute_split_inflation(omega)
        if result["R_split"] > max_r:
            max_r = result["R_split"]
            max_omega = omega.copy()

    return {
        "scope": "random_sample_only",
        "n_samples": n_samples,
        "max_R_split": max_r,
        "ceiling_7_3": 7.0 / 3.0,
        "satisfies_bound": max_r <= 7.0 / 3.0 + 1e-10,
        "maximizer": max_omega,
    }


__all__ = [
    "coboundary_d0_cycle",
    "compute_split_inflation",
    "compute_split_inflation_cn",
    "hodge_decomposition_cn",
    "sample_split_bound_c3",
]
