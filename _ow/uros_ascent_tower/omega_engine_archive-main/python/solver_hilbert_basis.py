"""Port of ``omega_solvers/src/algebra/solver_hilbert_basis.rs``.

Hilbert basis expansion for rational cones via fixpoint convergence.
Uses exact integer arithmetic for orientation determinants.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import List, Tuple


@dataclass(frozen=True)
class IntVec2:
    """Two-dimensional integer vector for Hilbert basis witnesses."""

    x: int
    y: int

    def primitive(self) -> "IntVec2":
        g = math.gcd(abs(self.x), abs(self.y))
        if g == 0:
            return self
        return IntVec2(x=self.x // g, y=self.y // g)


def _gcd(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


@dataclass
class ConeState:
    """Immutable snapshot of the rational cone basis at step k."""

    generators: List[IntVec2]
    max_determinant: int
    depth: int

    @staticmethod
    def try_new(initial_rays: List[IntVec2]) -> "ConeState":
        rays = [v.primitive() for v in initial_rays if v.x != 0 or v.y != 0]
        HilbertExpansionFunctor.sort_discrete_rays(rays)
        # dedup preserving order
        seen = set()
        deduped = []
        for r in rays:
            if r not in seen:
                seen.add(r)
                deduped.append(r)
        rays = deduped
        max_det = HilbertExpansionFunctor.calculate_max_determinant(rays)
        return ConeState(generators=rays, max_determinant=max_det, depth=0)

    @staticmethod
    def exact_integer_orientation(a: IntVec2, b: IntVec2) -> int:
        return a.x * b.y - a.y * b.x


class HilbertExpansionFunctor:
    """Fixpoint functor that expands a rational cone until all subcones are unimodular."""

    @staticmethod
    def _quadrant(v: IntVec2) -> int:
        if v.x > 0 and v.y >= 0:
            return 1
        if v.x <= 0 and v.y > 0:
            return 2
        if v.x < 0 and v.y <= 0:
            return 3
        return 4

    @staticmethod
    def sort_discrete_rays(rays: List[IntVec2]) -> None:
        def cmp_key(v: IntVec2) -> Tuple[int, int]:
            q = HilbertExpansionFunctor._quadrant(v)
            # For sorting within quadrant, use determinant-based ordering
            return (q, -v.y * 1000 + v.x)  # approximate; exact sort uses det

        rays.sort(key=cmp_key)

    @staticmethod
    def calculate_max_determinant(rays: List[IntVec2]) -> int:
        if len(rays) < 2:
            return 0
        max_det = 0
        for i in range(len(rays) - 1):
            det = abs(ConeState.exact_integer_orientation(rays[i], rays[i + 1]))
            if det > max_det:
                max_det = det
        return max_det

    def step(self, state: ConeState) -> ConeState:
        if len(state.generators) < 2:
            return state
        new_gens = []
        for i in range(len(state.generators) - 1):
            new_gens.append(state.generators[i])
            det = abs(
                ConeState.exact_integer_orientation(
                    state.generators[i], state.generators[i + 1]
                )
            )
            if det > 1:
                mid = IntVec2(
                    x=state.generators[i].x + state.generators[i + 1].x,
                    y=state.generators[i].y + state.generators[i + 1].y,
                ).primitive()
                new_gens.append(mid)
        new_gens.append(state.generators[-1])
        self.sort_discrete_rays(new_gens)
        # dedup
        seen = set()
        deduped = []
        for r in new_gens:
            if r not in seen:
                seen.add(r)
                deduped.append(r)
        max_det = self.calculate_max_determinant(deduped)
        return ConeState(
            generators=deduped, max_determinant=max_det, depth=state.depth + 1
        )

    def has_converged(self, _old: ConeState, new: ConeState) -> bool:
        return new.max_determinant <= 1

    def solve(self, initial_rays: List[IntVec2], max_steps: int = 100) -> ConeState:
        state = ConeState.try_new(initial_rays)
        for _ in range(max_steps):
            if self.has_converged(state, state):
                break
            state = self.step(state)
        return state


__all__ = [
    "IntVec2",
    "ConeState",
    "HilbertExpansionFunctor",
]

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/algebra/solver_hilbert_basis.rs
# Rust sha256: 0c0145d499390c13683f5ab6844ee03a4d21f68478f7e66c3aaeb28ec088c01c
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402
from typing import Any, Protocol  # noqa: E402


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


def primitive(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``primitive``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_hilbert_basis.rs::primitive"
    )


def try_new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``try_new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_hilbert_basis.rs::try_new"
    )


class ConeObservables(Protocol):
    """Structural protocol for Rust trait ``ConeObservables``."""

    pass


def sort_discrete_rays(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``sort_discrete_rays``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_hilbert_basis.rs::sort_discrete_rays"
    )


def calculate_max_determinant(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``calculate_max_determinant``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_hilbert_basis.rs::calculate_max_determinant"
    )


# END GENERATED RUST SURFACE
