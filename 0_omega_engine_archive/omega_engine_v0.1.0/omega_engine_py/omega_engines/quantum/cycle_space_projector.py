"""Harmonic cycle-space basis.

Computes an orthonormal basis for the harmonic cycle space: the nullspace of
the incidence matrix transpose B^T (the orthogonal complement of im(B)). With
B the (edges x nodes) incidence matrix, the harmonic forms live in edge-space
and their count equals the first Betti number beta_1.
"""

from __future__ import annotations

from typing import List

import numpy as np

from omega_solvers.finite_directed_graph import FiniteDirectedGraph


def compute_harmonic_basis(topology: FiniteDirectedGraph) -> List[np.ndarray]:
    edges = topology.edges
    if not edges:
        return []

    # incidence_d0 (Python) has shape (num_edges, num_nodes) with -1 at source,
    # +1 at target -- this is exactly the Rust incidence B (rows=edges).
    d0 = topology.incidence_d0()
    b = np.array([[float(x) for x in row] for row in d0.data], dtype=float)
    # b has shape (n_edges, n_nodes).

    # Harmonic forms = kernel of B^T, recovered from the right singular vectors
    # of B^T (shape n_nodes x n_edges); V lives in edge-space (dim n_edges).
    bt = b.T
    u, s, vh = np.linalg.svd(bt, full_matrices=True)

    basis = []
    n_edges = len(edges)
    for i in range(n_edges):
        sv = s[i] if i < len(s) else 0.0
        if sv < 1e-10:
            basis.append(vh[i, :].copy())
    return basis
