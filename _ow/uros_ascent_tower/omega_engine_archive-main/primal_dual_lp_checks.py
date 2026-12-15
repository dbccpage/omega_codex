"""LP checks used by primal-dual experiments."""

from typing import Dict

import numpy as np
from scipy.optimize import linprog


def check_cycle_stability_lp(n: int = 5) -> Dict:
    edges = [(i, (i + 1) % n) for i in range(n)]
    b = np.zeros((n, n))
    for idx, (u, v) in enumerate(edges):
        b[idx, u] = -1.0
        b[idx, v] = 1.0

    delta = np.ones(n)
    m = n
    c = np.concatenate([np.zeros(n), np.ones(m)])
    a_ub = np.vstack([np.hstack([-b, -np.eye(m)]), np.hstack([b, -np.eye(m)])])
    b_ub = np.concatenate([-delta, delta])
    res = linprog(
        c,
        A_ub=a_ub,
        b_ub=b_ub,
        bounds=[(None, None)] * n + [(0, None)] * m,
        method="highs",
    )
    if not res.success or res.x is None:
        raise RuntimeError("Primal LP failed to converge")
    x = res.x
    h = delta - b @ x[:n]
    phi = float(np.sum(np.abs(h)))

    res_d = linprog(
        -h, A_eq=b.T, b_eq=np.zeros(n), bounds=[(-1.0, 1.0)] * m, method="highs"
    )
    if not res_d.success or res_d.x is None:
        raise RuntimeError("Dual LP failed to converge")
    phi_star = res_d.x
    div_phi = b.T @ phi_star

    return {
        "Phi": phi,
        "Phi_equals_cycle_sum": abs(phi - n) < 1e-6,
        "div_phi_zero": np.allclose(div_phi, 0, atol=1e-8),
        "phi_in_subdiff": np.allclose(phi_star, np.sign(h), atol=1e-6),
        "is_fixed_point": abs(phi - n) < 1e-6 and np.allclose(div_phi, 0, atol=1e-8),
    }


def check_tree_instability_lp() -> Dict:
    nodes = 4
    edges = [(i, i + 1) for i in range(nodes - 1)]
    b = np.zeros((len(edges), nodes))
    for idx, (u, v) in enumerate(edges):
        b[idx, u] = -1.0
        b[idx, v] = 1.0

    delta = np.array([1.0, -0.5, 2.0])
    m = len(edges)
    c = np.concatenate([np.zeros(nodes), np.ones(m)])
    a_ub = np.vstack([np.hstack([-b, -np.eye(m)]), np.hstack([b, -np.eye(m)])])
    b_ub = np.concatenate([-delta, delta])
    res = linprog(
        c,
        A_ub=a_ub,
        b_ub=b_ub,
        bounds=[(None, None)] * nodes + [(0, None)] * m,
        method="highs",
    )
    if not res.success or res.x is None:
        raise RuntimeError("Primal LP failed to converge")
    x = res.x
    h = delta - b @ x[:nodes]
    phi = float(np.sum(np.abs(h)))

    return {
        "Phi": phi,
        "tree_collapses": abs(phi) < 1e-6,
    }
