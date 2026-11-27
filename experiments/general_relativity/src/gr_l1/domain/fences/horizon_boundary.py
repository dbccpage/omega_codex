"""SP5c: Wheel-disk cohomology and boundary-capacity fixtures.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any

import numpy as np


def build_wheel_disk(n_outer: int = 6) -> tuple[np.ndarray, np.ndarray]:
    """Build a contractible 2-disk: wheel graph with center + n_outer boundary vertices."""
    n_verts = 1 + n_outer
    n_radial = n_outer
    n_edges = n_radial + n_outer
    n_faces = n_outer

    d0 = np.zeros((n_edges, n_verts), dtype=float)
    for i in range(n_outer):
        d0[i, 0] = -1
        d0[i, i + 1] = 1

    for i in range(n_outer):
        src = i + 1
        tgt = (i + 1) % n_outer + 1
        d0[n_radial + i, src] = -1
        d0[n_radial + i, tgt] = 1

    d1 = np.zeros((n_faces, n_edges), dtype=float)
    for i in range(n_outer):
        d1[i, i] = 1
        d1[i, n_radial + i] = 1
        d1[i, (i + 1) % n_outer] = -1

    return d0, d1


def absolute_h1_dimension(d0: np.ndarray, d1: np.ndarray) -> dict[str, Any]:
    """Compute dim H^1 of the supplied finite cochain complex by ranks."""
    n_edges = d0.shape[0]
    rank_d0 = int(np.linalg.matrix_rank(d0))
    rank_d1 = int(np.linalg.matrix_rank(d1))
    dim_h1 = n_edges - rank_d0 - rank_d1
    return {
        "n_edges": n_edges,
        "rank_d0": rank_d0,
        "rank_d1": rank_d1,
        "dim_H1": dim_h1,
        "is_zero": dim_h1 == 0,
    }


def boundary_capacity_triangle() -> dict[str, Any]:
    """Compute boundary capacity C_dOmega = sup_{||alpha||_inf <= 1} ||d0 alpha||_1 on C3."""
    d0 = np.array([[-1, 1, 0], [0, -1, 1], [1, 0, -1]], dtype=float)
    max_cap = 0.0
    max_alpha = None

    for a0 in (-1, 1):
        for a1 in (-1, 1):
            for a2 in (-1, 1):
                alpha = np.array([a0, a1, a2], dtype=float)
                cap = float(np.sum(np.abs(d0 @ alpha)))
                if cap > max_cap:
                    max_cap = cap
                    max_alpha = alpha.copy()

    return {
        "capacity": max_cap,
        "claimed_2E": 6,
        "capacity_is_4_not_6": abs(max_cap - 4.0) < 1e-10,
        "maximizer": max_alpha.tolist() if max_alpha is not None else None,
    }


def verify_horizon_fence() -> dict[str, Any]:
    """Evaluate the wheel-disk and triangle-capacity fixtures."""
    d0, d1 = build_wheel_disk(6)
    return {
        "nilpotent": bool(np.allclose(d1 @ d0, 0)),
        "absolute_h1": absolute_h1_dimension(d0, d1),
        "relative_h1_status": "requires_external_duality_transport",
        "boundary_capacity": boundary_capacity_triangle(),
        "scope": (
            "Absolute H1 of the supplied wheel disk is zero and the declared "
            "C3 capacity is 4. Relative H1 needs an external duality bridge."
        ),
    }


__all__ = [
    "absolute_h1_dimension",
    "boundary_capacity_triangle",
    "build_wheel_disk",
    "verify_horizon_fence",
]
