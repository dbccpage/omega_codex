"""Paper Alpha primal-dual L1 observability."""

from typing import Dict, Tuple

import numpy as np
from scipy.optimize import linprog


class DualObservability:
    """Primal-dual L1/L-infinity correspondence."""

    @staticmethod
    def build_incidence(poset) -> np.ndarray:
        idx = {n: i for i, n in enumerate(poset.nodes)}
        B = np.zeros((len(poset.edges), len(poset.nodes)))
        for i, (u, v) in enumerate(poset.edges):
            B[i, idx[u]] = -1.0
            B[i, idx[v]] = 1.0
        return B

    @staticmethod
    def solve_primal(
        B: np.ndarray, omega: np.ndarray
    ) -> Tuple[np.ndarray, np.ndarray, float]:
        m, n = B.shape
        c = np.concatenate([np.zeros(n), np.ones(m)])
        A_ub = np.vstack([np.hstack([-B, -np.eye(m)]), np.hstack([B, -np.eye(m)])])
        b_ub = np.concatenate([-omega, omega])
        res = linprog(
            c,
            A_ub=A_ub,
            b_ub=b_ub,
            bounds=[(None, None)] * n + [(0, None)] * m,
            method="highs",
        )
        assert res.success and res.x is not None, f"Primal LP failed: {res.message}"
        f = res.x[:n]
        h = omega - B @ f
        return f, h, float(np.sum(np.abs(h)))

    @staticmethod
    def solve_dual(B: np.ndarray, h: np.ndarray) -> Tuple[np.ndarray, float]:
        _, n = B.shape
        res = linprog(
            -h,
            A_eq=B.T,
            b_eq=np.zeros(n),
            bounds=[(-1.0, 1.0)] * B.shape[0],
            method="highs",
        )
        assert res.success and res.x is not None, f"Dual LP failed: {res.message}"
        return res.x, float(res.x @ h)

    @staticmethod
    def verify_strong_duality(poset, omega: np.ndarray) -> Dict:
        B = DualObservability.build_incidence(poset)
        _, h, phi = DualObservability.solve_primal(B, omega)
        phi_star, dual = DualObservability.solve_dual(B, h)
        return {
            "Phi1": phi,
            "dual": dual,
            "gap": abs(phi - dual),
            "strong_duality": abs(phi - dual) < 1e-8,
            "h1": h,
            "phi_star": phi_star,
        }
