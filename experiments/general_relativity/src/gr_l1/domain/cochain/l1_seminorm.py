"""Immutable L1 cochain carrier with exact-type equality and canonical hashing.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from numpy.typing import NDArray


@dataclass(frozen=True, slots=True)
class EdgeCochain:
    """1-cochain representation on graph edges with read-only array storage."""

    values: NDArray[np.float64]

    def __post_init__(self) -> None:
        frozen = np.array(self.values, dtype=np.float64, copy=True)
        frozen.setflags(write=False)
        object.__setattr__(self, "values", frozen)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, EdgeCochain):
            return False
        return bool(np.array_equal(self.values, other.values))

    def __hash__(self) -> int:
        return hash((self.values.shape, self.values.dtype.str, self.values.tobytes()))

    def l1_norm(self, weights: NDArray[np.float64] | None = None) -> float:
        """Compute weighted or unweighted L1 seminorm."""
        w = np.ones_like(self.values) if weights is None else np.asarray(weights, dtype=np.float64)
        return float(np.sum(w * np.abs(self.values)))


__all__ = ["EdgeCochain"]

