"""Kleisli composition over the refusal monad (Rust: ``omega_pipelines::kleisli``).

A Kleisli arrow is ``X -> Result[Y]`` where ``Result`` is value-or-Refusal.
Composition short-circuits on the first Refusal (downstream never runs).
"""

from __future__ import annotations

from typing import Callable, TypeVar

from omega_types.refusal import Refusal, Result, bind

X = TypeVar("X")
Y = TypeVar("Y")
Z = TypeVar("Z")


def id_k(x: X) -> Result[X]:
    """Kleisli identity (monad unit η)."""
    return x


def compose_k(
    g: Callable[[Y], Result[Z]],
    f: Callable[[X], Result[Y]],
) -> Callable[[X], Result[Z]]:
    """Kleisli composition ``g ∘_K f`` (``f`` runs first)."""

    def composed(x: X) -> Result[Z]:
        return bind(f(x), g)

    return composed


def then(
    f: Callable[[X], Result[Y]],
    g: Callable[[Y], Result[Z]],
) -> Callable[[X], Result[Z]]:
    """Left-to-right composition: run ``f`` then ``g`` (= ``g ∘_K f``)."""
    return compose_k(g, f)


__all__ = ["id_k", "compose_k", "then", "Refusal", "Result", "bind"]
