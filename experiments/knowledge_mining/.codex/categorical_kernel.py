"""
--- yaml
title: categorical_kernel
file_name: categorical_kernel.py
status: Crystallizing
invariance_level: Tier 0 (Foundation)
logic_system: Category Theory / Kleisli / Sheaf Semantics
substrate: Python 3.11+
green_round: "005"
---

CATEGORICAL KERNEL — Abstract Foundations
==========================================

Everything is a morphism. Everything composes.

Layer 0: Morphism[A, B]        — the universal interface
Layer 1: Functor[C, D]         — maps objects + morphisms
Layer 2: NatTrans[F, G]        — morphism between functors
Layer 3: Arrow (Kleisli)       — Morphism in a monadic context
Layer 4: Concrete detectors    — @arrow decorator builds from Layer 0-3

The auditor is not special. It's a Functor applied to a tree,
with NatTrans post-processing, yielding findings via Kleisli arrows.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from typing import (
    Any,
    Callable,
    Generic,
    Iterator,
    Protocol,
    Sequence,
    TypeVar,
    runtime_checkable,
)

# =============================================================================
# TYPE VARIABLES
# =============================================================================

A = TypeVar("A")            # source
B = TypeVar("B")            # target
C = TypeVar("C")            # intermediate
M = TypeVar("M")            # monadic wrapper
F = TypeVar("F")            # functor F
G = TypeVar("G")            # functor G


# =============================================================================
# LAYER 0: MORPHISM — The Universal Interface
# =============================================================================

class Morphism(ABC, Generic[A, B]):
    """
    The root of everything. A morphism f : A → B.

    Laws:
        compose:   (f >> g)(x) = g(f(x))
        identity:  id >> f = f = f >> id

    Every arrow, natural transformation, and functor action
    is ultimately a morphism.
    """

    @abstractmethod
    def apply(self, source: A) -> B:
        """The morphism's action: A → B."""
        ...

    def __call__(self, source: A) -> B:
        """Alias for apply."""
        return self.apply(source)

    def compose(self, other: Morphism[B, C]) -> Morphism[A, C]:
        """f >> g : A → C. Kleisli-style left-to-right."""
        return _Composed(self, other)

    def __rshift__(self, other: Morphism[B, C]) -> Morphism[A, C]:
        """f >> g operator."""
        return self.compose(other)

    def __repr__(self) -> str:
        return f"{type(self).__name__}"


class _Composed(Morphism[A, C]):
    """Composition of two morphisms. f >> g."""
    __slots__ = ("_first", "_second")

    def __init__(self, first: Morphism[A, B], second: Morphism[B, C]):
        self._first = first
        self._second = second

    def apply(self, source: A) -> C:
        return self._second.apply(self._first.apply(source))

    def __repr__(self) -> str:
        return f"({self._first} >> {self._second})"


class Identity(Morphism[A, A]):
    """The identity morphism. id : A → A."""
    def apply(self, source: A) -> A:
        return source

    def __repr__(self) -> str:
        return "id"


# Singleton
identity = Identity()


# =============================================================================
# LAYER 0.5: ENDOMORPHISM — A → A (special case, very common)
# =============================================================================

class Endomorphism(Morphism[A, A]):
    """
    A morphism from A to itself. The monoid of self-transformations.

    Endomorphisms form a monoid under composition:
        - identity is the unit
        - compose is associative
    """

    @abstractmethod
    def apply(self, source: A) -> A:
        ...


class LiftedEndo(Endomorphism[A]):
    """Endomorphism from a plain function."""
    __slots__ = ("_fn", "_name")

    def __init__(self, fn: Callable[[A], A], name: str = ""):
        self._fn = fn
        self._name = name or fn.__name__

    def apply(self, source: A) -> A:
        return self._fn(source)

    def __repr__(self) -> str:
        return f"Endo({self._name})"


# =============================================================================
# LAYER 1: FUNCTOR — Maps objects AND morphisms between categories
# =============================================================================

class Functor(ABC, Generic[A, B]):
    """
    F : C → D

    A functor maps:
        - Objects:    F(A) → B
        - Morphisms:  if f : A₁ → A₂ in C, then F(f) : F(A₁) → F(A₂) in D

    Laws:
        F(id) = id                          (preserves identity)
        F(f >> g) = F(f) >> F(g)            (preserves composition)
    """

    @abstractmethod
    def map_object(self, obj: A) -> B:
        """F on objects."""
        ...

    @abstractmethod
    def map_morphism(self, morphism: Morphism) -> Morphism:
        """F on morphisms (functoriality)."""
        ...


class Endofunctor(Functor[A, A]):
    """A functor from a category to itself. F : C → C."""


# =============================================================================
# LAYER 2: NATURAL TRANSFORMATION — Morphism between functors
# =============================================================================

class NaturalTransformation(ABC, Generic[A, B]):
    """
    η : F ⇒ G

    For every object X in the source category, a component:
        η_X : F(X) → G(X)

    Naturality square: for any f : X → Y,
        G(f) ∘ η_X = η_Y ∘ F(f)

    In our context: transforms findings without breaking
    the functor's composition structure.
    """

    @abstractmethod
    def component(self, source: A) -> B | None:
        """The component at one object. None = filtered out."""
        ...

    def __call__(self, source: A) -> B | None:
        return self.component(source)

    def compose(self, other: NaturalTransformation[B, C]) -> NaturalTransformation[A, C]:
        """Vertical composition: η >> θ."""
        return _ComposedNat(self, other)

    def __rshift__(self, other: NaturalTransformation[B, C]) -> NaturalTransformation[A, C]:
        return self.compose(other)

    def apply_all(self, items: Iterator[A]) -> Iterator[B]:
        """Apply component to a stream, filtering Nones."""
        for item in items:
            result = self.component(item)
            if result is not None:
                yield result


class _ComposedNat(NaturalTransformation[A, C]):
    """Vertical composition of natural transformations."""
    __slots__ = ("_first", "_second")

    def __init__(self, first: NaturalTransformation[A, B],
                 second: NaturalTransformation[B, C]):
        self._first = first
        self._second = second

    def component(self, source: A) -> C | None:
        mid = self._first.component(source)
        if mid is None:
            return None
        return self._second.component(mid)


class LiftedNat(NaturalTransformation[A, B]):
    """Natural transformation from a plain function."""
    __slots__ = ("_fn", "name")

    def __init__(self, fn: Callable[[A], B | None], name: str = ""):
        self._fn = fn
        self.name = name or fn.__name__

    def component(self, source: A) -> B | None:
        return self._fn(source)

    def __repr__(self) -> str:
        return f"η({self.name})"


class IdentityNat(NaturalTransformation[A, A]):
    """The identity natural transformation."""
    def component(self, source: A) -> A:
        return source

    def __repr__(self) -> str:
        return "η(id)"


# =============================================================================
# LAYER 3: KLEISLI ARROW — Morphism in a monadic context
# =============================================================================

class KleisliArrow(Morphism[A, Iterator[B]]):
    """
    A Kleisli arrow for the List monad: A → List[B].

    This is the type of a detector:
        detect : ASTNode → List[Finding]

    The List monad gives us:
        unit:   a ↦ [a]          (single finding)
        bind:   ma >>= f         (flatMap / chain)
        zero:   []               (no finding)

    Kleisli composition:
        (f >=> g)(a) = [c for b in f(a) for c in g(b)]
    """

    @abstractmethod
    def apply(self, source: A) -> Iterator[B]:
        ...

    def kleisli_compose(self, other: KleisliArrow[B, C]) -> KleisliArrow[A, C]:
        """Kleisli composition: f >=> g."""
        return _KleisliComposed(self, other)

    def __ge__(self, other: KleisliArrow[B, C]) -> KleisliArrow[A, C]:
        """>=> operator (approximated as >=)."""
        return self.kleisli_compose(other)

    def with_nat(self, nat: NaturalTransformation[B, B]) -> KleisliArrow[A, B]:
        """Post-compose with a natural transformation."""
        return _KleisliNatComposed(self, nat)


class _KleisliComposed(KleisliArrow[A, C]):
    """Kleisli composition of two arrows."""
    __slots__ = ("_first", "_second")

    def __init__(self, first: KleisliArrow[A, B], second: KleisliArrow[B, C]):
        self._first = first
        self._second = second

    def apply(self, source: A) -> Iterator[C]:
        for mid in self._first.apply(source):
            yield from self._second.apply(mid)


class _KleisliNatComposed(KleisliArrow[A, B]):
    """Kleisli arrow post-composed with a natural transformation."""
    __slots__ = ("_arrow", "_nat")

    def __init__(self, arrow: KleisliArrow[A, B], nat: NaturalTransformation[B, B]):
        self._arrow = arrow
        self._nat = nat

    def apply(self, source: A) -> Iterator[B]:
        for item in self._arrow.apply(source):
            result = self._nat.component(item)
            if result is not None:
                yield result


class UnitArrow(KleisliArrow[A, A]):
    """Monadic unit: a ↦ [a]."""
    def apply(self, source: A) -> Iterator[A]:
        yield source


class ZeroArrow(KleisliArrow[A, B]):
    """Monadic zero: a ↦ []."""
    def apply(self, source: A) -> Iterator[B]:
        return iter(())


# =============================================================================
# LAYER 3.5: PRODUCT AND COPRODUCT
# =============================================================================

class ProductArrow(KleisliArrow[A, B]):
    """
    Product of Kleisli arrows: applies all in parallel.

    (f × g)(a) = f(a) ++ g(a)

    This is the coproduct in the Kleisli category
    (product of the underlying sets of results).
    """
    __slots__ = ("_arrows",)

    def __init__(self, arrows: Sequence[KleisliArrow[A, B]]):
        self._arrows = tuple(arrows)

    def apply(self, source: A) -> Iterator[B]:
        for arrow in self._arrows:
            yield from arrow.apply(source)

    def __or__(self, other: KleisliArrow[A, B]) -> ProductArrow[A, B]:
        if isinstance(other, ProductArrow):
            return ProductArrow([*self._arrows, *other._arrows])
        return ProductArrow([*self._arrows, other])

    def __repr__(self) -> str:
        return f"({' × '.join(repr(a) for a in self._arrows)})"


# =============================================================================
# LAYER 4: SHEAF — Local sections that glue globally
# =============================================================================

@runtime_checkable
class Section(Protocol[A]):
    """
    A section of a sheaf: a local piece of data that knows
    how to participate in gluing.

    In our context: each node produces local findings (sections).
    The sheaf condition ensures they glue into a consistent
    global report without duplicates or contradictions.
    """

    def restrict(self, context: Any) -> A:
        """Restrict this section to a sub-context."""
        ...


class Sheaf(Generic[A]):
    """
    A sheaf over the AST topology.

    Open sets = subtrees of the AST.
    Sections = findings over those subtrees.
    Gluing = merging local findings into global report.

    The sheaf condition: if two sections agree on their overlap,
    they glue uniquely. For findings: no duplicates.
    """

    def __init__(self):
        self._sections: list[A] = []
        self._seen: set[int] = set()  # dedup by hash

    def add_section(self, item: A) -> None:
        """Add a local section. Dedup by content hash."""
        h = hash(item) if hasattr(item, '__hash__') and item.__hash__ else id(item)
        if h not in self._seen:
            self._seen.add(h)
            self._sections.append(item)

    def add_sections(self, items: Iterator[A]) -> None:
        for item in items:
            self.add_section(item)

    def glue(self) -> list[A]:
        """Global section: the glued result."""
        return list(self._sections)

    def __len__(self) -> int:
        return len(self._sections)


# =============================================================================
# CONVENIENCE CONSTRUCTORS
# =============================================================================

def morphism(fn: Callable[[A], B], name: str = "") -> Morphism[A, B]:
    """Lift a plain function to a Morphism."""
    class _Lifted(Morphism[A, B]):
        def apply(self, source):
            return fn(source)
        def __repr__(self):
            return name or fn.__name__
    return _Lifted()


def endo(fn: Callable[[A], A], name: str = "") -> Endomorphism[A]:
    """Lift a plain function to an Endomorphism."""
    return LiftedEndo(fn, name)


def nat(fn: Callable[[A], B | None], name: str = "") -> NaturalTransformation[A, B]:
    """Lift a plain function to a NaturalTransformation."""
    return LiftedNat(fn, name)


def kleisli(fn: Callable[[A], Iterator[B]], name: str = "") -> KleisliArrow[A, B]:
    """Lift a generator function to a KleisliArrow."""
    class _Lifted(KleisliArrow[A, B]):
        def apply(self, source):
            return fn(source)
        def __repr__(self):
            return name or fn.__name__
    return _Lifted()


# =============================================================================
# SELF-TEST
# =============================================================================

def _self_test():
    """Verify the categorical laws hold."""

    # --- Morphism composition ---
    double = morphism(lambda x: x * 2, "double")
    add_one = morphism(lambda x: x + 1, "add_one")

    # Left-to-right composition
    composed = double >> add_one
    assert composed(5) == 11, f"Expected 11, got {composed(5)}"

    # Identity laws
    assert (identity >> double)(5) == double(5) == 10
    assert (double >> identity)(5) == double(5) == 10

    # Associativity
    triple = morphism(lambda x: x * 3, "triple")
    lhs = (double >> add_one) >> triple
    rhs = double >> (add_one >> triple)
    assert lhs(5) == rhs(5) == 33

    # --- Natural transformation ---
    double_nat = nat(lambda x: x * 2, "double")
    filter_even = nat(lambda x: x if x % 2 == 0 else None, "even")

    # Composition
    composed_nat = double_nat >> filter_even
    assert composed_nat(3) == 6    # 3*2=6, 6 is even → 6
    assert composed_nat(2) == 4    # 2*2=4, 4 is even → 4

    # Filtering
    assert filter_even(3) is None
    assert filter_even(4) == 4

    # --- Kleisli arrows ---
    def expand(x):
        yield x
        yield x * 10

    def tag(x):
        yield f"value:{x}"

    k1 = kleisli(expand, "expand")
    k2 = kleisli(tag, "tag")

    # Kleisli composition: expand >=> tag
    k3 = k1.kleisli_compose(k2)
    results = list(k3.apply(5))
    assert results == ["value:5", "value:50"], f"Got {results}"

    # Product arrow
    def odds(x):
        if x % 2 == 1:
            yield f"odd:{x}"

    def evens(x):
        if x % 2 == 0:
            yield f"even:{x}"

    product = ProductArrow([kleisli(odds, "odds"), kleisli(evens, "evens")])
    assert list(product.apply(3)) == ["odd:3"]
    assert list(product.apply(4)) == ["even:4"]

    # --- Sheaf ---
    s = Sheaf()
    s.add_section("finding_1")
    s.add_section("finding_1")  # duplicate
    s.add_section("finding_2")
    assert len(s.glue()) == 2

    print("All categorical laws verified ✓")


if __name__ == "__main__":
    _self_test()
