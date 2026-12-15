"""Structural Python mirror for ``omega_engine/crates/omega_search/src/topos_search.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_search/src/topos_search.rs
# Rust sha256: e6cddecce78a0f5f9b20db7770faf85ebf92480105f226a173aac6a27c7a0e6a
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


class CertifiedSelectionFunctional(Protocol):
    """Structural protocol for Rust trait ``CertifiedSelectionFunctional``."""

    pass


# END GENERATED RUST SURFACE
