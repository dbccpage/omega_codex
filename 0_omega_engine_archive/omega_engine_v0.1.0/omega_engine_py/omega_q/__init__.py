"""omega_q package root — Q-continuum and quantum foundations carrier."""

from typing import List as List, Optional as Optional
import numpy as np


class QState:
    """State vector in the Q-continuum."""

    def __init__(self, vector: Optional[List[complex]] = None) -> None:
        self.vector = vector or [1.0 + 0.0j, 0.0 + 0.0j]

    def norm(self) -> float:
        return float(np.linalg.norm(self.vector))


class QContinuum:
    """Continuum evaluator for GTQ ascent and quantum state verification."""

    def __init__(self, dimension: int = 2) -> None:
        self.dimension = dimension

    def evaluate_state(self, state: QState) -> bool:
        return abs(state.norm() - 1.0) < 1e-6


__all__ = ["QState", "QContinuum"]
