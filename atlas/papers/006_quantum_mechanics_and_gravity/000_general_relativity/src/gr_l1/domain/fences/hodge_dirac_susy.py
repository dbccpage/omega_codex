"""SP2: Finite Hodge-Dirac fixtures on one and two filled triangles.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any

import numpy as np


def build_operators_single_simplex() -> tuple[np.ndarray, np.ndarray]:
    """Build d0 (3x3) and d1 (1x3) for the filled 2-simplex Delta^2."""
    d0 = np.array([[-1, 1, 0], [0, -1, 1], [1, 0, -1]], dtype=float)
    d1 = np.array([[1, 1, 1]], dtype=float)
    return d0, d1


def build_operators_glued_triangles() -> tuple[np.ndarray, np.ndarray]:
    """Build d0 (5x4) and d1 (2x5) for two triangles sharing edge e0."""
    d0 = np.array(
        [
            [-1, 1, 0, 0],
            [0, -1, 1, 0],
            [1, 0, -1, 0],
            [0, -1, 0, 1],
            [1, 0, 0, -1],
        ],
        dtype=float,
    )
    d1 = np.array(
        [
            [1, 1, 1, 0, 0],
            [1, 0, 0, 1, 1],
        ],
        dtype=float,
    )
    return d0, d1


def build_dirac_operator(d0: np.ndarray, d1: np.ndarray) -> np.ndarray:
    """Build finite-dimensional matrix D = d + d* on filled (C^0 (+) C^2) (+) C^1."""
    n_edge, n_vert = d0.shape
    n_face = d1.shape[0]
    n_even = n_vert + n_face
    n_total = n_even + n_edge

    dirac = np.zeros((n_total, n_total), dtype=float)
    dirac[:n_vert, n_even:] = d0.T
    dirac[n_vert:n_even, n_even:] = d1
    dirac[n_even:, :n_vert] = d0
    dirac[n_even:, n_vert:n_even] = d1.T
    return dirac


def compute_laplacians(d0: np.ndarray, d1: np.ndarray) -> dict[str, Any]:
    """Compute Hodge Laplacians and their sorted eigenvalues."""
    delta_0 = d0.T @ d0
    delta_2 = d1 @ d1.T
    delta_1_hollow = d0 @ d0.T
    delta_1_curl = d1.T @ d1
    delta_1_filled = delta_1_hollow + delta_1_curl

    evals_0 = np.sort(np.linalg.eigvalsh(delta_0))
    evals_2 = np.sort(np.linalg.eigvalsh(delta_2))
    evals_1 = np.sort(np.linalg.eigvalsh(delta_1_filled))
    evals_even = np.sort(np.concatenate([evals_0, evals_2]))

    n_zero_even = int(np.sum(np.abs(evals_even) < 1e-10))
    n_zero_odd = int(np.sum(np.abs(evals_1) < 1e-10))
    return {
        "Delta_0": delta_0,
        "Delta_2": delta_2,
        "Delta_1_filled": delta_1_filled,
        "Delta_1_hollow": delta_1_hollow,
        "Delta_1_curl": delta_1_curl,
        "evals_0": evals_0,
        "evals_2": evals_2,
        "evals_1": evals_1,
        "evals_even": evals_even,
        "witten_index": n_zero_even - n_zero_odd,
    }


def verify_susy_single_simplex() -> dict[str, Any]:
    """Verify Hodge-Dirac supersymmetry relations on Delta^2."""
    d0, d1 = build_operators_single_simplex()
    nilpotent = bool(np.allclose(d1 @ d0, 0))
    laps = compute_laplacians(d0, d1)

    dirac = build_dirac_operator(d0, d1)
    d2 = dirac @ dirac
    n_vert, n_face, n_edge = 3, 1, 3
    n_even = n_vert + n_face
    d2_expected = np.block(
        [
            [laps["Delta_0"], np.zeros((n_vert, n_face)), np.zeros((n_vert, n_edge))],
            [np.zeros((n_face, n_vert)), laps["Delta_2"], np.zeros((n_face, n_edge))],
            [np.zeros((n_edge, n_vert)), np.zeros((n_edge, n_face)), laps["Delta_1_filled"]],
        ]
    )

    gamma = np.diag([1] * n_even + [-1] * n_edge)
    rank_d0 = int(np.linalg.matrix_rank(d0))
    rank_d1 = int(np.linalg.matrix_rank(d1))
    return {
        "nilpotent": nilpotent,
        "D2_matches_block_diagonal": bool(np.allclose(d2, d2_expected)),
        "self_adjoint": bool(np.allclose(dirac, dirac.T)),
        "anticommutes_with_grading": bool(np.allclose(dirac @ gamma + gamma @ dirac, 0)),
        "Delta_1_filled_is_3I": bool(np.allclose(laps["Delta_1_filled"], 3 * np.eye(3))),
        "evals_even": laps["evals_even"].tolist(),
        "evals_odd": laps["evals_1"].tolist(),
        "witten_index": laps["witten_index"],
        "h1_hollow": n_edge - rank_d0,
        "h1_filled": n_edge - rank_d0 - rank_d1,
    }


def verify_spectral_splitting_glued() -> dict[str, Any]:
    """Verify spectral splitting on two glued triangles."""
    d0, d1 = build_operators_glued_triangles()
    laps = compute_laplacians(d0, d1)
    evals_1 = laps["evals_1"]
    return {
        "evals_1": np.sort(np.round(evals_1, 10)).tolist(),
        "mass_gap": float(np.min(evals_1[evals_1 > 1e-10])),
        "is_scalar_isotropic": bool(
            np.allclose(
                laps["Delta_1_filled"],
                laps["Delta_1_filled"][0, 0] * np.eye(len(laps["Delta_1_filled"])),
            )
        ),
    }


__all__ = [
    "build_dirac_operator",
    "build_operators_glued_triangles",
    "build_operators_single_simplex",
    "compute_laplacians",
    "verify_spectral_splitting_glued",
    "verify_susy_single_simplex",
]
