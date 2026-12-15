"""Structural Python mirror for ``omega_engine/crates/omega_category_theory/src/rewriting.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_category_theory/src/rewriting.rs
# Rust sha256: fff7246b91125001ec235d972be1cd1d55156f831be58db64c91dd3099d72bbe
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
class Term(_RustSurfaceObject):
    """Structural mirror of Rust ``Term``."""

    value: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("value",)
        if len(args) > len(names):
            raise TypeError("Term received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::new"
    )


@dataclass(init=False)
class RewriteCell(_RustSurfaceObject):
    """Structural mirror of Rust ``RewriteCell``."""

    name: Any = None
    level: Any = None
    source: Any = None
    target: Any = None
    rule: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("name", "level", "source", "target", "rule")
        if len(args) > len(names):
            raise TypeError("RewriteCell received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def term(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``term``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::term"
    )


def rewrite(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``rewrite``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::rewrite"
    )


def higher(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``higher``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::higher"
    )


@dataclass(init=False)
class RewriteRule(_RustSurfaceObject):
    """Structural mirror of Rust ``RewriteRule``."""

    name: Any = None
    lhs: Any = None
    rhs: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("name", "lhs", "rhs")
        if len(args) > len(names):
            raise TypeError("RewriteRule received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


PathStep = Enum("PathStep", {"Forward": "Forward", "Inverse": "Inverse"}, type=str)
PathStep.__doc__ = "Structural mirror of Rust ``PathStep`` variants."


@dataclass(init=False)
class RewritePath(_RustSurfaceObject):
    """Structural mirror of Rust ``RewritePath``."""

    name: Any = None
    steps: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("name", "steps")
        if len(args) > len(names):
            raise TypeError("RewritePath received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def single(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``single``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::single"
    )


def named_single(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``named_single``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::named_single"
    )


def compose(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``compose``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::compose"
    )


def len(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``len``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::len"
    )


def is_empty(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``is_empty``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::is_empty"
    )


def inverse(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``inverse``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::inverse"
    )


def concat(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``concat``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::concat"
    )


@dataclass(init=False)
class NormalFormWitness(_RustSurfaceObject):
    """Structural mirror of Rust ``NormalFormWitness``."""

    term: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("term",)
        if len(args) > len(names):
            raise TypeError("NormalFormWitness received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class InfinityRewriteSystem(_RustSurfaceObject):
    """Structural mirror of Rust ``InfinityRewriteSystem``."""

    name: Any = None
    cells: Any = None
    rules: Any = None
    paths: Any = None
    homotopies: Any = None
    truncation_level: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("name", "cells", "rules", "paths", "homotopies", "truncation_level")
        if len(args) > len(names):
            raise TypeError(
                "InfinityRewriteSystem received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def add_term(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``add_term``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::add_term"
    )


def add_rule(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``add_rule``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::add_rule"
    )


def add_path(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``add_path``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::add_path"
    )


def add_homotopy(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``add_homotopy``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::add_homotopy"
    )


def add_higher_cell(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``add_higher_cell``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::add_higher_cell"
    )


def cells_at_level(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``cells_at_level``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::cells_at_level"
    )


def terms(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``terms``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::terms"
    )


def rewrites(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``rewrites``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::rewrites"
    )


def is_normal_form(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``is_normal_form``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::is_normal_form"
    )


def normal_form_witness(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``normal_form_witness``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::normal_form_witness"
    )


def path_boundary(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``path_boundary``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::path_boundary"
    )


def whisker_left(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``whisker_left``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::whisker_left"
    )


def whisker_right(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``whisker_right``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::whisker_right"
    )


@dataclass(init=False)
class ValidatedInfinityRewriteSystem(_RustSurfaceObject):
    """Structural mirror of Rust ``ValidatedInfinityRewriteSystem``."""

    declared: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("declared",)
        if len(args) > len(names):
            raise TypeError(
                "ValidatedInfinityRewriteSystem received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def validate(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::validate"
    )


def check_local_confluence(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``check_local_confluence``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::check_local_confluence"
    )


def check_termination(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``check_termination``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::check_termination"
    )


@dataclass(init=False)
class InfinityCategorySummary(_RustSurfaceObject):
    """Structural mirror of Rust ``InfinityCategorySummary``."""

    n_terms: Any = None
    n_rewrites: Any = None
    n_homotopies: Any = None
    n_higher_cells: Any = None
    truncation_level: Any = None
    is_locally_confluent: Any = None
    is_terminating: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "n_terms",
            "n_rewrites",
            "n_homotopies",
            "n_higher_cells",
            "truncation_level",
            "is_locally_confluent",
            "is_terminating",
        )
        if len(args) > len(names):
            raise TypeError(
                "InfinityCategorySummary received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def summarize(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``summarize``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/rewriting.rs::summarize"
    )


# END GENERATED RUST SURFACE
