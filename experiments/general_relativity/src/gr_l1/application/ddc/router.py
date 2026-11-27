"""Categorical DDC (Discrete Deformation Calculus) Cascade Router with LP evaluation.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Dict, List, Optional, Tuple

import numpy as np
import scipy.optimize as opt


def _phi1_exact_matrix(d0_mat: np.ndarray, w: np.ndarray) -> float:
    """Compute exact Phi_1 = min_alpha ||w - d0_mat @ alpha||_1 via HiGHS LP."""
    w_vec = np.asarray(w, dtype=float)
    mat = np.asarray(d0_mat, dtype=float)
    m, n = mat.shape
    if len(w_vec) != m:
        raise ValueError(f"Cochain dimension {len(w_vec)} does not match d0 rows {m}")
    if m == 0:
        return 0.0
    if n == 0:
        return float(np.sum(np.abs(w_vec)))

    c = np.concatenate([np.zeros(n), np.ones(m)])
    i_m = np.eye(m)
    a_ub = np.vstack([np.hstack([mat, -i_m]), np.hstack([-mat, -i_m])])
    b_ub = np.concatenate([w_vec, -w_vec])
    bounds = [(None, None)] * n + [(0, None)] * m

    res = opt.linprog(c, A_ub=a_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        raise RuntimeError(
            f"Linear program failed to converge on quotient problem: {res.message}"
        )
    return float(res.fun)


class DdcCascadeRouter:
    """Categorical DDC (Discrete Deformation Calculus) Cascade Router & Tape Generator."""

    def __init__(self, d0: np.ndarray, d1: np.ndarray) -> None:
        self.d0 = np.asarray(d0, dtype=float)
        self.d1 = np.asarray(d1, dtype=float)
        if self.d0.ndim != 2 or self.d1.ndim != 2:
            raise ValueError("d0 and d1 must be 2D matrices")
        if self.d1.shape[1] != self.d0.shape[0]:
            raise ValueError(
                f"Shape mismatch: d1 cols ({self.d1.shape[1]}) != d0 rows ({self.d0.shape[0]})"
            )
        if self.d1.shape[0] > 0 and not np.allclose(self.d1 @ self.d0, 0.0, atol=1e-9):
            raise ValueError("Complex nilpotency violated: d1 @ d0 != 0")
        self.tape: List[str] = ["C"]

    def compute_hodge_components(
        self, w: np.ndarray
    ) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        w_vec = np.asarray(w, dtype=float)
        u0, s0, _ = np.linalg.svd(self.d0, full_matrices=False)
        rank0 = int(np.sum(s0 > 1e-10))
        exact = (
            u0[:, :rank0] @ (u0[:, :rank0].T @ w_vec)
            if rank0 > 0
            else np.zeros_like(w_vec)
        )

        delta1 = self.d1.T
        v1, s1, _ = np.linalg.svd(delta1, full_matrices=False)
        rank1 = int(np.sum(s1 > 1e-10))
        coexact = (
            v1[:, :rank1] @ (v1[:, :rank1].T @ w_vec)
            if rank1 > 0
            else np.zeros_like(w_vec)
        )

        harmonic = w_vec - exact - coexact
        return exact, coexact, harmonic

    def phi1_exact(self, w: np.ndarray) -> float:
        """Compute exact Phi_1 = min_alpha ||w - d0 alpha||_1 via HiGHS LP."""
        return _phi1_exact_matrix(self.d0, w)

    def phi1_comparison(self, w: np.ndarray) -> Dict[str, float]:
        """Compare exact Phi_1 against the L2-Hodge surrogate."""
        _, coexact, harmonic = self.compute_hodge_components(w)
        surrogate = float(np.sum(np.abs(harmonic + coexact)))
        exact = self.phi1_exact(w)
        return {
            "phi1_exact_lp": exact,
            "phi1_l2_hodge_surrogate": surrogate,
            "inflation_ratio": (
                (surrogate / exact) if exact > 1e-12 else float("nan")
            ),
            "surrogate_overstates": bool(surrogate > exact + 1e-9),
        }

    def route_and_execute(
        self,
        w: np.ndarray,
        d0_ext: Optional[np.ndarray] = None,
        w_ext: Optional[np.ndarray] = None,
        eps: float = 1e-8,
    ) -> Tuple[str, List[str], float]:
        tape: List[str] = ["C"]
        _, _, harmonic = self.compute_hodge_components(w)
        phi1 = self.phi1_exact(w)

        if phi1 <= eps:
            tape.extend(["E", "I", "T"])
            self.tape = tape
            return "LEVEL_0_REPAIR", list(tape), 0.0

        tape.append("R")
        if np.linalg.norm(harmonic) > eps:
            tape.append("M")

        if d0_ext is not None:
            w_target = np.asarray(w_ext if w_ext is not None else w, dtype=float)
            phi1_ext = _phi1_exact_matrix(np.asarray(d0_ext, dtype=float), w_target)
            if phi1_ext <= eps:
                tape.extend(["Lambda", "E", "I", "T"])
                self.tape = tape
                return "LEVEL_2_EXTENSION", list(tape), 0.0

        tape.append("T")
        self.tape = tape
        return "HALTED_OBSTRUCTION", list(tape), phi1


QuotientDescentRouter = DdcCascadeRouter

__all__ = ["DdcCascadeRouter", "QuotientDescentRouter"]
