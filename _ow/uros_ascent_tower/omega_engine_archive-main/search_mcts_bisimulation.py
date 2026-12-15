"""Structural Python mirror for ``omega_engine/crates/omega_search/src/search_mcts_bisimulation.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_search/src/search_mcts_bisimulation.rs
# Rust sha256: 14591f22f7dcf1938b0d7c24932422c90e6feaf607fb14f130e74982a6a7b482
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass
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
class BisimulationEntry(_RustSurfaceObject):
    """Structural mirror of Rust ``BisimulationEntry``."""

    node_id: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("node_id",)
        if len(args) > len(names):
            raise TypeError("BisimulationEntry received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class BisimulationTracker(_RustSurfaceObject):
    """Structural mirror of Rust ``BisimulationTracker``."""

    equivalence_classes: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("equivalence_classes",)
        if len(args) > len(names):
            raise TypeError(
                "BisimulationTracker received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_search/src/search_mcts_bisimulation.rs::new"
    )


def representative(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``representative``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_search/src/search_mcts_bisimulation.rs::representative"
    )


def register(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``register``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_search/src/search_mcts_bisimulation.rs::register"
    )


# END GENERATED RUST SURFACE
