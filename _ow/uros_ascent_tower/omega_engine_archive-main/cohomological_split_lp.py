"""LP-certified L1 cohomological split."""

from typing import Dict, List, Tuple

import numpy as np
from scipy.optimize import linprog

from omega_operator_algebra.coboundary import compute_coboundary  # noqa: E402


class CohomologicalSplit:
    """L1-optimal decomposition delta = d0 f* + h1."""

    def __init__(self, nodes: List[str], edges: List[Tuple[str, str]]):
        self.nodes = nodes
        self.edges = edges
        self.node_idx = {n: i for i, n in enumerate(nodes)}
        self.B = self._incidence()

    def _incidence(self) -> np.ndarray:
        m, n = len(self.edges), len(self.nodes)
        B = np.zeros((m, n))
        for i, (u, v) in enumerate(self.edges):
            B[i, self.node_idx[u]] = -1.0
            B[i, self.node_idx[v]] = 1.0
        return B

    def decompose(self, section: Dict[str, float]) -> Dict:
        delta_dict = compute_coboundary(section, self.edges)
        delta = np.array([delta_dict[e] for e in self.edges])
        m, n = self.B.shape

        c = np.concatenate([np.zeros(n), np.ones(m)])
        A_ub = np.vstack(
            [
                np.hstack([-self.B, -np.eye(m)]),
                np.hstack([self.B, -np.eye(m)]),
            ]
        )
        b_ub = np.concatenate([-delta, delta])
        bounds = [(None, None)] * n + [(0, None)] * m

        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        f_star = (
            res.x[:n]
            if (res.success and res.x is not None)
            else np.linalg.lstsq(self.B, delta, rcond=None)[0]
        )
        bf = self.B @ f_star
        tau = delta - bf
        return {
            "f_star": f_star,
            "bf": bf,
            "tau": tau,
            "delta": delta,
            "betti_1": max(0, len(self.edges) - len(self.nodes) + 1),
        }
