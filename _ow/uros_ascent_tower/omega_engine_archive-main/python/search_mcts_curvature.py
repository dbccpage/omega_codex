"""Structural Python mirror for ``omega_engine/crates/omega_search/src/search_mcts_curvature.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_search/src/search_mcts_curvature.rs
# Rust sha256: 36f128d1f94224ca46e36afe4f5a8787c8177e43832b1ab7ce19c9020cf6cf14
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
class CurvatureMctsConfig(_RustSurfaceObject):
    """Structural mirror of Rust ``CurvatureMctsConfig``."""

    exploration_weight: Any = None
    curvature_weight: Any = None
    max_depth: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("exploration_weight", "curvature_weight", "max_depth")
        if len(args) > len(names):
            raise TypeError(
                "CurvatureMctsConfig received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class ToposCurvatureNode(_RustSurfaceObject):
    """Structural mirror of Rust ``ToposCurvatureNode``."""

    id: Any = None
    state: Any = None
    value: Any = None
    curvature: Any = None
    visits: Any = None
    children: Any = None
    parent_id: Any = None
    depth: Any = None
    is_expanded: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "id",
            "state",
            "value",
            "curvature",
            "visits",
            "children",
            "parent_id",
            "depth",
            "is_expanded",
        )
        if len(args) > len(names):
            raise TypeError("ToposCurvatureNode received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_search/src/search_mcts_curvature.rs::new"
    )


def bounded_ucb1(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``bounded_ucb1``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_search/src/search_mcts_curvature.rs::bounded_ucb1"
    )


@dataclass(init=False)
class ToposCurvatureState(_RustSurfaceObject):
    """Structural mirror of Rust ``ToposCurvatureState``."""

    nodes: Any = None
    root_id: Any = None
    config: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("nodes", "root_id", "config")
        if len(args) > len(names):
            raise TypeError(
                "ToposCurvatureState received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class ToposCurvatureSearch(_RustSurfaceObject):
    """Structural mirror of Rust ``ToposCurvatureSearch``."""

    state: Any = None
    deficit: Any = None
    nodes: Any = None
    root_id: Any = None
    config: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("state", "deficit", "nodes", "root_id", "config")
        if len(args) > len(names):
            raise TypeError(
                "ToposCurvatureSearch received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def expand(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``expand``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_search/src/search_mcts_curvature.rs::expand"
    )


# END GENERATED RUST SURFACE
