"""
observables.py
Density Matrix Observables API (Purity, Von Neumann Entropy, L1 Coherence) and Receipt Emitter.
AuthorityEffect: None.
"""

import math
from typing import Dict, Any
import numpy as np
from omega_linear_algebra.density import NumericalDensityMatrix


def compute_purity(rho: NumericalDensityMatrix) -> float:
    r"""Compute Purity gamma = Tr(rho^2) in [1/N, 1.0]."""
    arr = rho.rho()
    rho_sq = np.matmul(arr, arr)
    return float(np.trace(rho_sq).real)


def compute_von_neumann_entropy(rho: NumericalDensityMatrix) -> float:
    r"""Compute Von Neumann Entropy S(rho) = -Tr(rho log2 rho) >= 0.0."""
    arr = rho.rho()
    eigenvalues = np.linalg.eigh(arr)[0]

    entropy = 0.0
    for lam in eigenvalues:
        if lam > 1e-12:
            entropy -= float(lam * math.log2(lam))

    return max(0.0, entropy)


def compute_l1_coherence(rho: NumericalDensityMatrix) -> float:
    r"""Compute L1 Coherence C_L1(rho) = sum_{i != j} |rho_{ij}| >= 0.0."""
    arr = rho.rho()
    n = rho.dim()

    coherence = 0.0
    for i in range(n):
        for j in range(n):
            if i != j:
                coherence += float(abs(arr[i, j]))

    return coherence


def emit_observables_receipt(rho: NumericalDensityMatrix) -> Dict[str, Any]:
    """Export all density matrix observables as a validated JSON-serializable receipt."""
    purity_val = compute_purity(rho)
    entropy_val = compute_von_neumann_entropy(rho)
    l1_coh_val = compute_l1_coherence(rho)

    return {
        "dimension": rho.dim(),
        "trace": float(np.trace(rho.rho()).real),
        "purity": purity_val,
        "von_neumann_entropy": entropy_val,
        "l1_coherence": l1_coh_val,
        "is_pure_state": bool(purity_val >= 0.99),
        "authority_effect": "None",
    }
