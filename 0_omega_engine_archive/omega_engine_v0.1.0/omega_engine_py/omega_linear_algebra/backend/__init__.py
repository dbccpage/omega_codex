"""Structural Python mirror for ``omega_engine/crates/omega_linear_algebra/src/backend/mod.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations as annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_linear_algebra/src/backend/mod.rs
# Rust sha256: 95ca660e336319d5375091bca96d1d8fb4ada543960c78d446b59c51c414de7a
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass as dataclass
from enum import Enum as Enum
from typing import Any as Any, Protocol as Protocol, TypeAlias as TypeAlias


class _RustSurfaceMeta(type):
    def __getattr__(cls, name: str) -> Any:
        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {cls.__name__}.{name} is not ported"
            )

        return unavailable


class _RustSurfaceObject(metaclass=_RustSurfaceMeta):
    def __getattr__(self, name: str) -> Any:
        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {type(self).__name__}.{name} is not ported"
            )

        return unavailable


# END GENERATED RUST SURFACE
