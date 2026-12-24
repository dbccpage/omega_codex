"""Structural Python mirror for ``omega_engine/crates/omega_linear_algebra/src/linear_algebra/vec_category.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_linear_algebra/src/linear_algebra/vec_category.rs
# Rust sha256: e469fbc3e9c8fcc8d3d98f3efb516ed90a952e597de655742951adf962789f08
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass
from enum import Enum
from typing import Any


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
class VecCategory(_RustSurfaceObject):
    """Structural mirror of Rust ``VecCategory``."""

    left_target: Any = None
    right_source: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("left_target", "right_source")
        if len(args) > len(names):
            raise TypeError("VecCategory received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


VecCategoryError = Enum(
    "VecCategoryError", {"SourceTargetMismatch": "SourceTargetMismatch"}, type=str
)
VecCategoryError.__doc__ = "Structural mirror of Rust ``VecCategoryError`` variants."


def id_checked(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``id_checked``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/linear_algebra/vec_category.rs::id_checked"
    )


def compose_checked(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``compose_checked``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/linear_algebra/vec_category.rs::compose_checked"
    )


# END GENERATED RUST SURFACE
