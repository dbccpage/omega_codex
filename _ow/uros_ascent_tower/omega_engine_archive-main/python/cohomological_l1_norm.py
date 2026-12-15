"""Paper 003 cohomological L1 quotient norm solver."""

from __future__ import annotations

from typing import Dict

import numpy as np
from scipy.optimize import linprog

from omega_homology.discrete_derham import DiscreteDeRham


class CohomologicalNorm:
    """Compute Phi([delta]) = min_f ||delta - d_0 f||_1."""

    def __init__(self, graph: DiscreteDeRham):
        self.graph = graph

    def compute_phi(self, delta: np.ndarray) -> Dict:
        """Solve the primal quotient-norm LP."""
        vertices, edges, incidence = self.graph.V, self.graph.E, self.graph.B
        n_vars = vertices + edges

        objective = np.zeros(n_vars)
        objective[vertices:] = 1.0

        a_ub = []
        b_ub = []
        for edge in range(edges):
            row_upper = np.zeros(n_vars)
            row_upper[:vertices] = -incidence[edge, :]
            row_upper[vertices + edge] = -1
            a_ub.append(row_upper)
            b_ub.append(-delta[edge])

            row_lower = np.zeros(n_vars)
            row_lower[:vertices] = incidence[edge, :]
            row_lower[vertices + edge] = -1
            a_ub.append(row_lower)
            b_ub.append(delta[edge])

        bounds = [(None, None)] * vertices + [(0, None)] * edges
        result = linprog(
            objective,
            A_ub=a_ub,
            b_ub=b_ub,
            bounds=bounds,
            method="highs",
        )

        if not result.success or result.x is None:
            raise RuntimeError(f"Primal LP failed: {result.message}")

        f_star = result.x[:vertices]
        r_star = delta - incidence @ f_star

        return {
            "f_star": f_star,
            "r_star": r_star,
            "Phi": result.fun,
        }
