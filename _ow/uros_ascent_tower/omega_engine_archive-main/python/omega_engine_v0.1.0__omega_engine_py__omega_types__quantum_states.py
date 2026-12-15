"""Data-only quantum state containers."""

from dataclasses import dataclass

import numpy as np


@dataclass
class QuantumState:
    """Data-only container for a quantum-state amplitude array.

    Data-only container: it does NOT validate normalization, dimension, dtype,
    or positivity, and it must NOT terminalize anything. The only guard is a
    lightweight check that `amplitudes` is a finite numeric ndarray; all
    physical/mathematical interpretation is the caller's responsibility.
    """

    amplitudes: np.ndarray

    def __post_init__(self):
        # Lightweight, non-authority coercion: accept any array-like and ensure
        # the stored value is a finite numeric ndarray. No normalization,
        # dimension, dtype, or positivity validation is performed.
        arr = np.asarray(self.amplitudes)
        if arr.size and np.issubdtype(arr.dtype, np.number):
            if not np.all(np.isfinite(arr)):
                raise ValueError("QuantumState amplitudes must be finite")
        self.amplitudes = arr
