"""Structural Python mirror for ``omega_engine/crates/omega_linear_algebra/src/scalars.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_linear_algebra/src/scalars.rs
# Rust sha256: 3f6a8a1061fc9369aad60ccdf3be3cf18c7fac831040ecc892e9bc34fc9366e3
# Structural parity only; no behavioral or authority claim.
from typing import Any, Protocol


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


class Semiring(Protocol):
    """Structural protocol for Rust trait ``Semiring``."""

    pass


class Ring(Protocol):
    """Structural protocol for Rust trait ``Ring``."""

    pass


class Field(Protocol):
    """Structural protocol for Rust trait ``Field``."""

    pass


class ExactRing(Protocol):
    """Structural protocol for Rust trait ``ExactRing``."""

    pass


class AnalyticRing(Protocol):
    """Structural protocol for Rust trait ``AnalyticRing``."""

    pass


# END GENERATED RUST SURFACE
