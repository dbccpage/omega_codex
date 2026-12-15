"""Certified chain maps between chain complexes (port of ``chain_map.rs``).

A chain map phi : C -> D must commute with the boundaries:
    phi_{k-1} . d^C_k = d^D_k . phi_k
``new_checked`` verifies this for the two boundary operators and rejects maps
that do not commute.
"""

from __future__ import annotations

from typing import List

from .chain_complex import ChainComplex
from .errors import CoboundaryLawViolation, DimensionMismatch
from .qmatrix import QMatrix


class CertifiedChainMap:
    def __init__(self, maps: List[QMatrix]):
        self._maps = maps

    def maps(self) -> List[QMatrix]:
        return self._maps

    @classmethod
    def new_checked(
        cls, maps: List[QMatrix], c: ChainComplex, d: ChainComplex
    ) -> "CertifiedChainMap":
        if len(maps) != 3:
            raise DimensionMismatch("expected three component maps [phi0, phi1, phi2]")
        phi0, phi1, phi2 = maps

        # Degree 1: phi0 . d1_C == d1_D . phi1   (both C_1 -> D_0)
        lhs1 = phi0.matmul(c.boundary_1.matrix)
        rhs1 = d.boundary_1.matrix.matmul(phi1)
        if lhs1 != rhs1:
            raise CoboundaryLawViolation("chain map does not commute at degree 1")

        # Degree 2: phi1 . d2_C == d2_D . phi2   (both C_2 -> D_1)
        if c.n2 > 0 or d.n2 > 0:
            lhs2 = phi1.matmul(c.boundary_2.matrix)
            rhs2 = d.boundary_2.matrix.matmul(phi2)
            if lhs2 != rhs2:
                raise CoboundaryLawViolation("chain map does not commute at degree 2")

        return cls(maps)


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_homology/src/chain_map.rs
# Rust sha256: ddedf350cc5685563f7b90467f41f625a7a68bbe9d567e18f09828edd20c25b2
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402
from typing import Any, Protocol  # noqa: E402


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


@dataclass(init=False)
class ChainMapWitness(_RustSurfaceObject):
    """Structural mirror of Rust ``ChainMapWitness``."""

    source_complex_hash: Any = None
    target_complex_hash: Any = None
    map_hashes: Any = None
    _private: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("source_complex_hash", "target_complex_hash", "map_hashes", "_private")
        if len(args) > len(names):
            raise TypeError("ChainMapWitness received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


class FiniteChainComplexView(Protocol):
    """Structural protocol for Rust trait ``FiniteChainComplexView``."""

    pass


def new_checked(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new_checked``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/chain_map.rs::new_checked"
    )


def maps(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``maps``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/chain_map.rs::maps"
    )


def witness(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``witness``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/chain_map.rs::witness"
    )


# END GENERATED RUST SURFACE
