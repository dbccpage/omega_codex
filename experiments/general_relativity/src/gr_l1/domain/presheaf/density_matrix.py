"""Finite-dimensional density matrices, partial traces, and honest norm metrics.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass

import numpy as np

from gr_l1.domain.result import DomainError, Err, Ok, Result


@dataclass(frozen=True, slots=True)
class DensityMatrix:
    """Immutable density matrix rho in C^{d x d} stored in row-major tuple form."""

    dim: int
    data: tuple[complex, ...]

    def __post_init__(self) -> None:
        if isinstance(self.dim, bool) or self.dim <= 0:
            raise ValueError(f"dim must be positive int, got {self.dim!r}")
        if len(self.data) != self.dim * self.dim:
            raise ValueError(f"Expected {self.dim**2} entries, got {len(self.data)}")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DensityMatrix):
            return False
        return self.dim == other.dim and self.data == other.data

    def _idx(self, i: int, j: int) -> int:
        return i * self.dim + j

    def entry(self, i: int, j: int) -> complex:
        """Return matrix entry rho[i, j]."""
        return self.data[self._idx(i, j)]

    def trace(self) -> float:
        """Return Tr(rho)."""
        return float(sum(self.data[self._idx(i, i)].real for i in range(self.dim)))

    def purity(self) -> float:
        """Return Tr(rho^2) for Hermitian matrices without Python float overflow."""
        arr = self.to_array()
        with np.errstate(over="ignore", invalid="ignore"):
            return float(np.sum(np.abs(arr) ** 2))

    def is_pure(self, tolerance: float = 1e-9) -> bool:
        """Return True iff Tr(rho^2) is finite and within tolerance of 1."""
        pur = self.purity()
        return bool(np.isfinite(pur) and abs(pur - 1.0) < tolerance)

    def is_hermitian(self, tolerance: float = 1e-9) -> bool:
        """Return True iff entries are finite and rho == rho^dagger within tolerance."""
        arr = self.to_array()
        if not (np.all(np.isfinite(arr.real)) and np.all(np.isfinite(arr.imag))):
            return False
        with np.errstate(over="ignore", invalid="ignore"):
            half_skew = 0.5 * arr - 0.5 * arr.conj().T
            if not (np.all(np.isfinite(half_skew.real)) and np.all(np.isfinite(half_skew.imag))):
                return False
            return bool(np.all(np.abs(half_skew) <= 0.5 * tolerance))

    def is_positive_semidefinite(self, tolerance: float = 1e-9) -> bool:
        """Return True iff Hermitian and minimum eigenvalue >= -tolerance."""
        if not self.is_hermitian(tolerance=tolerance):
            return False
        arr = self.to_array()
        with np.errstate(over="ignore", invalid="ignore"):
            herm = 0.5 * arr + 0.5 * arr.conj().T
            if not (np.all(np.isfinite(herm.real)) and np.all(np.isfinite(herm.imag))):
                return False
            try:
                evals = np.linalg.eigvalsh(herm)
            except np.linalg.LinAlgError:
                return False
        return bool(np.all(np.isfinite(evals)) and np.all(evals >= -tolerance))

    def is_valid_state(self, tolerance: float = 1e-9) -> bool:
        """Return True iff rho is Hermitian, positive semidefinite, and unit trace."""
        if not self.is_positive_semidefinite(tolerance=tolerance):
            return False
        tr = self.trace()
        return bool(np.isfinite(tr) and abs(tr - 1.0) <= tolerance)

    def to_array(self) -> np.ndarray:
        """Convert row-major tuple storage to complex ndarray of shape (d, d)."""
        return np.array(self.data, dtype=complex).reshape(self.dim, self.dim)

    @staticmethod
    def pure_state(amplitudes: Sequence[complex]) -> DensityMatrix:
        """Construct |psi><psi| from an amplitude sequence."""
        d = len(amplitudes)
        data = tuple(
            amplitudes[i] * amplitudes[j].conjugate()
            for i in range(d)
            for j in range(d)
        )
        return DensityMatrix(dim=d, data=data)

    @staticmethod
    def maximally_mixed(d: int) -> DensityMatrix:
        """Construct I_d / d."""
        if isinstance(d, bool) or d <= 0:
            raise ValueError(f"dim must be positive int, got {d!r}")
        data = tuple(
            complex(1.0 / d, 0.0) if i == j else complex(0.0, 0.0)
            for i in range(d)
            for j in range(d)
        )
        return DensityMatrix(dim=d, data=data)

    @staticmethod
    def partial_trace(rho: DensityMatrix, keep_dim: int) -> DensityMatrix:
        """Trace out the trailing subsystem of dimension rho.dim // keep_dim."""
        res = try_partial_trace(rho, keep_dim)
        if isinstance(res, Err):
            raise ValueError(res.error.message)
        return res.value


def try_partial_trace(
    rho: DensityMatrix, keep_dim: int
) -> Result[DensityMatrix, DomainError]:
    """Checked partial trace returning an explicit ROP Result."""
    if isinstance(keep_dim, bool) or keep_dim <= 0:
        return Err(
            DomainError("INVALID_DIMENSION", f"keep_dim must be positive, got {keep_dim!r}"),
            refusal=True,
        )
    if rho.dim % keep_dim != 0:
        return Err(
            DomainError(
                "INCOMPATIBLE_DIMENSION",
                f"keep_dim={keep_dim} does not divide dim={rho.dim}",
            ),
            refusal=True,
        )
    d_env = rho.dim // keep_dim
    data: list[complex] = []
    for i in range(keep_dim):
        for j in range(keep_dim):
            val = complex(0.0, 0.0)
            for k in range(d_env):
                val += rho.entry(i * d_env + k, j * d_env + k)
            data.append(val)
    return Ok(DensityMatrix(dim=keep_dim, data=tuple(data)))


def schatten1_distance(a: DensityMatrix, b: DensityMatrix) -> float:
    """Return trace distance (1/2)||a - b||_1 = (1/2) sum sigma_i(a - b)."""
    if a.dim != b.dim:
        raise ValueError(f"Dimension mismatch: {a.dim} vs {b.dim}")
    diff = a.to_array() - b.to_array()
    singular_values = np.linalg.svd(diff, compute_uv=False)
    return 0.5 * float(np.sum(singular_values))


def entrywise_l1_distance(a: DensityMatrix, b: DensityMatrix) -> float:
    """Return coordinatewise L1 sum sum_{i,j} |a_{ij} - b_{ij}|."""
    if a.dim != b.dim:
        raise ValueError(f"Dimension mismatch: {a.dim} vs {b.dim}")
    return float(sum(abs(x - y) for x, y in zip(a.data, b.data, strict=True)))


__all__ = [
    "DensityMatrix",
    "entrywise_l1_distance",
    "schatten1_distance",
    "try_partial_trace",
]
