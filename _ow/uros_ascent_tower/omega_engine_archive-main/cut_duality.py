"""Paper 003 cut-duality solver."""

from __future__ import annotations

from typing import Dict

import numpy as np
from scipy.optimize import linprog

from omega_homology.discrete_derham import DiscreteDeRham


class CutDuality:
    """Compute candidate optimal dual circulation via bounded divergence-free methods."""

    def __init__(self, graph: DiscreteDeRham):
        self.graph = graph

    def solve_dual(self, delta: np.ndarray) -> Dict:
        """Solve max <phi, delta> with B^T phi = 0 and ||phi||_inf <= 1."""
        delta = np.asarray(delta, dtype=float)
        if delta.shape != (self.graph.E,):
            raise ValueError("delta length must match number of edges")

        vertices, edges, incidence = self.graph.V, self.graph.E, self.graph.B

        result = linprog(
            -delta,
            A_eq=incidence.T,
            b_eq=np.zeros(vertices),
            bounds=[(-1, 1)] * edges,
            method="highs",
        )

        if not result.success or result.x is None or result.fun is None:
            raise RuntimeError(f"Dual LP failed: {result.message}")

        return {
            "phi_star": result.x,
            "dual_value": -result.fun,
            "divergence_norm": float(
                np.linalg.norm(incidence.T @ result.x, ord=np.inf)
            ),
            "linf_norm": float(np.max(np.abs(result.x))),
        }
