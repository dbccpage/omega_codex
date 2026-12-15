"""Cochain complex C^0 --d0--> C^1 --d1--> C^2 with the coboundary law d1.d0 = 0.

Port of ``cochain_complex.rs``. Construction validates dimensions and the law,
so a successful ``CochainComplex.new`` is itself the proof that d1.d0 = 0.
"""

from __future__ import annotations

from .errors import CoboundaryLawViolation, DimensionMismatch, HomologicalError
from .ids import TheoremProvenance
from .qmatrix import QMatrix

from omega_types.refusal import Refusal, Result

# Re-export so callers can write ``from .cochain_complex import TheoremProvenance``
__all__ = ["CochainComplex", "TheoremProvenance", "create_cochain_complex"]


class CochainComplex:
    def __init__(
        self,
        c0_dim: int,
        c1_dim: int,
        c2_dim: int,
        d0: QMatrix,
        d1: QMatrix,
        provenance: TheoremProvenance,
    ):
        self.c0_dim = c0_dim
        self.c1_dim = c1_dim
        self.c2_dim = c2_dim
        self.d0 = d0
        self.d1 = d1
        self.provenance = provenance

    @classmethod
    def new(
        cls,
        c0_dim: int,
        c1_dim: int,
        c2_dim: int,
        d0: QMatrix,
        d1: QMatrix,
        provenance: TheoremProvenance,
    ) -> "CochainComplex":
        # d0 : C^0 -> C^1  => shape (c1_dim, c0_dim)
        if d0.shape != (c1_dim, c0_dim):
            raise DimensionMismatch(f"d0 must be {c1_dim}x{c0_dim}, got {d0.shape}")
        # d1 : C^1 -> C^2  => shape (c2_dim, c1_dim)
        if d1.shape != (c2_dim, c1_dim):
            raise DimensionMismatch(f"d1 must be {c2_dim}x{c1_dim}, got {d1.shape}")
        if c2_dim > 0 and not d1.matmul(d0).is_zero():
            raise CoboundaryLawViolation("d1 . d0 != 0")
        return cls(c0_dim, c1_dim, c2_dim, d0, d1, provenance)


def create_cochain_complex(
    c0_dim: int,
    c1_dim: int,
    c2_dim: int,
    d0: QMatrix,
    d1: QMatrix,
    provenance: TheoremProvenance,
) -> Result["CochainComplex"]:
    """Replay-safe builder mirroring ``CochainComplex.new``.

    Unlike ``CochainComplex.new`` (which raises ``HomologicalError`` subclasses
    on dimension/coboundary-law violations), this wrapper catches those errors
    and returns a typed ``Result``: a ``Refusal`` with a descriptive reason on
    failure, or the constructed ``CochainComplex`` on success. Use this at
    replay boundaries where a raised exception would crash execution.

    ``CochainComplex.new`` is intentionally left raising for utility-level use.
    """
    try:
        return CochainComplex.new(c0_dim, c1_dim, c2_dim, d0, d1, provenance)
    except HomologicalError as exc:
        return Refusal(
            reason=f"create_cochain_complex: {type(exc).__name__}: {exc}",
            details={
                "c0_dim": c0_dim,
                "c1_dim": c1_dim,
                "c2_dim": c2_dim,
                "error_type": type(exc).__name__,
            },
        )


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_homology/src/cochain_complex.rs
# Rust sha256: 2ea2863af3aa6d2b1da91c08a7b531da471a4d83fa09e7b150b9e0e9f1bdb707
# Structural parity only; no behavioral or authority claim.
from typing import Any  # noqa: E402


class _RustSurfaceMeta(type):
    def __getattr__(cls, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {cls.__name__}.{name} is not ported"
            )

        return unavailable


class _RustSurfaceObject(metaclass=_RustSurfaceMeta):
    def __getattr__(self, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {type(self).__name__}.{name} is not ported"
            )

        return unavailable


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/cochain_complex.rs::new"
    )


def verification_source(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``verification_source``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/cochain_complex.rs::verification_source"
    )


def provenance_hash(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``provenance_hash``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/cochain_complex.rs::provenance_hash"
    )


def complex_hash(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``complex_hash``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/cochain_complex.rs::complex_hash"
    )


def dim(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``dim``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/cochain_complex.rs::dim"
    )


# END GENERATED RUST SURFACE
