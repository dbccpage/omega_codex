"""Algebraic checks for Paper 000 projection non-dilability."""

import math
from typing import Dict

import numpy as np


class NonlinearObstruction:
    """Numerical probe for a non-constant projected-generator Jacobian.

    This compares finite-difference Jacobians at two sample points. A nonzero
    difference is finite-difference EVIDENCE that the Jacobian is not constant
    at those two points; it is a numerical probe, not a theorem or a global
    proof of non-constancy.
    """

    @staticmethod
    def retraction_2d(x: np.ndarray) -> np.ndarray:
        norm = np.linalg.norm(x)
        if norm <= 1e-14:
            raise ValueError("Retraction undefined at origin")
        return x / norm

    @staticmethod
    def jacobian_projected_generator(
        x: np.ndarray, A: np.ndarray, eps: float = 1e-7
    ) -> np.ndarray:
        n = len(x)

        def B(m):
            m_unit = m / np.linalg.norm(m)
            Am = A @ m_unit
            return Am - np.dot(m_unit, Am) * m_unit

        J = np.zeros((n, n))
        bx = B(x)
        for i in range(n):
            x_eps = x.copy()
            x_eps[i] += eps
            J[:, i] = (B(x_eps) - bx) / eps
        return J

    @staticmethod
    def verify_nonconstant_jacobian(A: np.ndarray) -> Dict:
        """Finite-difference probe at two sample points (2D).

        Returns evidence (not a proof) that the projected-generator Jacobian
        differs between the two sample points. ``A`` must be a 2x2 matrix.
        """
        A = np.asarray(A, dtype=float)
        if A.shape != (2, 2):
            raise ValueError("A must be a 2x2 matrix for the 2D probe")
        if not np.all(np.isfinite(A)):
            raise ValueError("A must contain only finite values")
        m1 = np.array([1.0, 0.0])
        m2 = np.array([1.0 / math.sqrt(2), 1.0 / math.sqrt(2)])
        J1 = NonlinearObstruction.jacobian_projected_generator(m1, A)
        J2 = NonlinearObstruction.jacobian_projected_generator(m2, A)
        diff = np.linalg.norm(J1 - J2)
        return {
            "J_at_m1": J1,
            "J_at_m2": J2,
            "jacobian_diff": diff,
            "nonconstant": diff > 1e-6,
        }
