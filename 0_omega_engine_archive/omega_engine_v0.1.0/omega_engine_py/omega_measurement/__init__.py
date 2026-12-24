"""omega_measurement package.

Provides Xi tie-breaker (density lift + trace distance) and carrier-relative norms.
"""

from typing import List as List, Sequence as Sequence
import numpy as np


class XiTieBreaker:
    """Xi tie-breaker resolving optimal states via density lift and trace distance (spine §8)."""

    def __init__(self, target_density: np.ndarray) -> None:
        self.target_density = np.asarray(target_density, dtype=complex)

    def trace_distance(self, rho: np.ndarray) -> float:
        """Computes trace distance between state and target density."""
        diff = self.target_density - rho
        # Trace distance = 0.5 * Tr(|rho - sigma|) = 0.5 * sum(singular values)
        s = np.linalg.svd(diff, compute_uv=False)
        return float(0.5 * np.sum(s))

    def break_tie(self, candidates: List[np.ndarray]) -> np.ndarray:
        """Selects the candidate with the minimum trace distance to target density."""
        if not candidates:
            raise ValueError("No candidates to break tie.")
        distances = [self.trace_distance(c) for c in candidates]
        idx = np.argmin(distances)
        return candidates[idx]


def carrier_relative_norm(x: Sequence[float], baseline: Sequence[float]) -> float:
    """Computes the carrier-relative L1 norm: ||x - baseline||_1."""
    x_np = np.asarray(x, dtype=float)
    base_np = np.asarray(baseline, dtype=float)
    return float(np.sum(np.abs(x_np - base_np)))
