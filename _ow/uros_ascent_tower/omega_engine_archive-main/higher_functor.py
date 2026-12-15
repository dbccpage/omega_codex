"""Structural Python mirror for ``omega_engine/crates/omega_category_theory/src/higher_functor.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_category_theory/src/higher_functor.rs
# Rust sha256: 871509c87e681a188a9809c9147fc5dd6ecc96bde4e9f5b7a4cb6ecc8febb62f
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass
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


@dataclass(init=False)
class InvertibleTwoMor(_RustSurfaceObject):
    """Structural mirror of Rust ``InvertibleTwoMor``."""

    forward: Any = None
    inverse: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("forward", "inverse")
        if len(args) > len(names):
            raise TypeError("InvertibleTwoMor received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


class TwoFunctorMapping(Protocol):
    """Structural protocol for Rust trait ``TwoFunctorMapping``."""

    pass


class StrictTwoFunctor(Protocol):
    """Structural protocol for Rust trait ``StrictTwoFunctor``."""

    pass


class PseudoFunctor(Protocol):
    """Structural protocol for Rust trait ``PseudoFunctor``."""

    pass


class LaxFunctor(Protocol):
    """Structural protocol for Rust trait ``LaxFunctor``."""

    pass


@dataclass(init=False)
class DeclaredFiniteInvertibleTwoMor(_RustSurfaceObject):
    """Structural mirror of Rust ``DeclaredFiniteInvertibleTwoMor``."""

    forward: Any = None
    inverse: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("forward", "inverse")
        if len(args) > len(names):
            raise TypeError(
                "DeclaredFiniteInvertibleTwoMor received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class DeclaredFiniteTwoFunctor(_RustSurfaceObject):
    """Structural mirror of Rust ``DeclaredFiniteTwoFunctor``."""

    name: Any = None
    source_two_category: Any = None
    target_two_category: Any = None
    object_map: Any = None
    one_morphism_map: Any = None
    two_morphism_map: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "name",
            "source_two_category",
            "target_two_category",
            "object_map",
            "one_morphism_map",
            "two_morphism_map",
        )
        if len(args) > len(names):
            raise TypeError(
                "DeclaredFiniteTwoFunctor received too many positional arguments"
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
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/higher_functor.rs::new"
    )


def on_ob(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``on_ob``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/higher_functor.rs::on_ob"
    )


def on_1(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``on_1``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/higher_functor.rs::on_1"
    )


def on_2(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``on_2``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/higher_functor.rs::on_2"
    )


@dataclass(init=False)
class DeclaredFinitePseudoFunctor(_RustSurfaceObject):
    """Structural mirror of Rust ``DeclaredFinitePseudoFunctor``."""

    underlying: Any = None
    comp_coherence: Any = None
    id_coherence: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("underlying", "comp_coherence", "id_coherence")
        if len(args) > len(names):
            raise TypeError(
                "DeclaredFinitePseudoFunctor received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class DeclaredFiniteLaxFunctor(_RustSurfaceObject):
    """Structural mirror of Rust ``DeclaredFiniteLaxFunctor``."""

    underlying: Any = None
    lax_comp: Any = None
    lax_id: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("underlying", "lax_comp", "lax_id")
        if len(args) > len(names):
            raise TypeError(
                "DeclaredFiniteLaxFunctor received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def check_two_functor_one_boundaries(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``check_two_functor_one_boundaries``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/higher_functor.rs::check_two_functor_one_boundaries"
    )


def check_two_functor_two_boundaries(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``check_two_functor_two_boundaries``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/higher_functor.rs::check_two_functor_two_boundaries"
    )


def check_pseudo_coherence_cells_defined(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``check_pseudo_coherence_cells_defined``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/higher_functor.rs::check_pseudo_coherence_cells_defined"
    )


# END GENERATED RUST SURFACE
