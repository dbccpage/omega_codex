"""Structural Python mirror for ``omega_engine/crates/omega_search/src/grammar.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_search/src/grammar.rs
# Rust sha256: 75a12249ec4ae23b440c41d0623ef8287aab9efc8a2619691b0f073881ddf5a2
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


GrammarPredicate = Enum(
    "GrammarPredicate",
    {
        "TauMatchesEdges": "TauMatchesEdges",
        "MinNodes": "MinNodes",
        "MaxNodes": "MaxNodes",
        "MinEdges": "MinEdges",
        "MaxEdges": "MaxEdges",
    },
    type=str,
)
GrammarPredicate.__doc__ = "Structural mirror of Rust ``GrammarPredicate`` variants."


def holds(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``holds``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_search/src/grammar.rs::holds"
    )


@dataclass(init=False)
class GrammarProduction(_RustSurfaceObject):
    """Structural mirror of Rust ``GrammarProduction``."""

    name: Any = None
    preconditions: Any = None
    action: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("name", "preconditions", "action")
        if len(args) > len(names):
            raise TypeError("GrammarProduction received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_search/src/grammar.rs::new"
    )


def with_preconditions(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``with_preconditions``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_search/src/grammar.rs::with_preconditions"
    )


def is_applicable(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``is_applicable``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_search/src/grammar.rs::is_applicable"
    )


@dataclass(init=False)
class GrammarGuidedGenerator(_RustSurfaceObject):
    """Structural mirror of Rust ``GrammarGuidedGenerator``."""

    productions: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("productions",)
        if len(args) > len(names):
            raise TypeError(
                "GrammarGuidedGenerator received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def structural_default(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``structural_default``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_search/src/grammar.rs::structural_default"
    )


# END GENERATED RUST SURFACE
