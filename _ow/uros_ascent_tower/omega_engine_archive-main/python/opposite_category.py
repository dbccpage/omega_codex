"""Opposite Category C^op."""

from __future__ import annotations
from dataclasses import dataclass
from .finite_category import DeclaredFiniteCategory


def build_opposite_category(category: DeclaredFiniteCategory) -> DeclaredFiniteCategory:
    """Constructs the opposite category C^op with arrows reversed and composition order swapped."""
    op = DeclaredFiniteCategory(name=f"{category.name}_op")
    for obj in category.objects:
        op.add_object(obj)

    for name, mor in category.morphisms.items():
        op.add_morphism(name=f"{name}_op", source=mor.target, target=mor.source)

    for obj, id_mor in category.identities.items():
        op.set_identity(obj, f"{id_mor}_op")

    for (f, g), composite in category.compositions.items():
        # In C^op, (g_op ∘ f_op) = composite_op
        op.set_composition(f"{g}_op", f"{f}_op", f"{composite}_op")

    return op


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_category_theory/src/opposite_category.rs
# Rust sha256: e4279ebe130b5fb8882ba18b776daa4127d84b3a21764e7e97b8b4ae96302949
# Structural parity only; no behavioral or authority claim.
from typing import Any  # noqa: E402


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
class FiniteCategory(_RustSurfaceObject):
    """Structural mirror of Rust ``FiniteCategory``."""

    objects: Any = None
    morphisms: Any = None
    composition: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("objects", "morphisms", "composition")
        if len(args) > len(names):
            raise TypeError("FiniteCategory received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/opposite_category.rs::new"
    )


def add_morphism(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``add_morphism``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/opposite_category.rs::add_morphism"
    )


def add_composition(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``add_composition``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/opposite_category.rs::add_composition"
    )


def get_morphism(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``get_morphism``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/opposite_category.rs::get_morphism"
    )


def is_valid_category(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``is_valid_category``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/opposite_category.rs::is_valid_category"
    )


def opposite_category(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``opposite_category``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/opposite_category.rs::opposite_category"
    )


def verify_double_dual(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``verify_double_dual``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/opposite_category.rs::verify_double_dual"
    )


@dataclass(init=False)
class FiniteGroupoid(_RustSurfaceObject):
    """Structural mirror of Rust ``FiniteGroupoid``."""

    category: Any = None
    inverses: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("category", "inverses")
        if len(args) > len(names):
            raise TypeError("FiniteGroupoid received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def add_iso(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``add_iso``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/opposite_category.rs::add_iso"
    )


def is_valid_groupoid(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``is_valid_groupoid``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/opposite_category.rs::is_valid_groupoid"
    )


def random_groupoid(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``random_groupoid``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/opposite_category.rs::random_groupoid"
    )


def groupoid_dual(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``groupoid_dual``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/opposite_category.rs::groupoid_dual"
    )


# END GENERATED RUST SURFACE
