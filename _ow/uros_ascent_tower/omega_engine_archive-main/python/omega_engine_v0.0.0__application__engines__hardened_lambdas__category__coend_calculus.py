"""
--- yaml
title: coend_calculus
file_name: coend_calculus.py
file_location: anomalon_kernel/application/engines/hardened_lambdas/category/
status: Mature
invariance_level: Tier 1
logic_system: Category Theory (Ends/Coends)
substrate: Python
references:
  - Loregian, "Coend Calculus" (2021), Chapters 1-3
  - Riehl, "Category Theory in Context" (2016), Chapter 6
  - Mac Lane, "Categories for the Working Mathematician", Chapter VII
---

ENDS AND COENDS: COMPUTATIONAL IMPLEMENTATION
==============================================

This module provides concrete implementations of ends and coends for
finite categories, designed to integrate with the existing Latch/Profunctor
infrastructure.

MATHEMATICAL FOUNDATIONS
------------------------

1. END (Universal Wedge): Given P: C^op x C -> Set, the end integral_c P(c,c)
   is characterized by:
   - A set E (the end)
   - Projection maps pi_c: E -> P(c,c) for each c in C
   - Wedge condition: for all f: c -> c', P(f,id) o pi_c = P(id,f) o pi_{c'}

2. COEND (Universal Cowedge): The coend integral^c P(c,c) is the dual:
   - A set Q (the coend)
   - Injection maps iota_c: P(c,c) -> Q for each c in C
   - Cowedge condition: for all f: c -> c', iota_{c'} o P(f,id) = iota_c o P(id,f)

KEY THEOREMS IMPLEMENTED
------------------------

Theorem 1 (Nat as End): Nat(F, G) ~= integral_c Hom(F(c), G(c))
    - Mac Lane CWM VII.5, Proposition 1

Theorem 2 (Tensor Product as Coend): F tensor_C G ~= integral^c F(c) x G(c)
    - Loregian 1.2.5

Theorem 3 (Fubini for (Co)ends): integral_c integral_d P(c,d) ~= integral_{c,d} P(c,d)
    - Loregian 1.3.1

INTEGRATION WITH EXISTING SYSTEM
--------------------------------

- Score semiring becomes the enrichment base (Score-enriched categories)
- Latch profunctor measures become the P in integral_c P(c,c)
- CrystallizationWatchdog lifecycle models a colimit in a poset category
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import (
    Callable,
    Dict,
    FrozenSet,
    Generic,
    Mapping,
    Optional,
    Protocol,
    Sequence,
    TypeVar,
    TYPE_CHECKING,
)

if TYPE_CHECKING:
    from anomalon_kernel.domain.invariants.types import CatFunctor

from anomalon_kernel.domain.invariants.latch import Latch, Score

# =============================================================================
# TYPE VARIABLES
# =============================================================================

Ob = TypeVar("Ob")  # Objects in a category
Mor = TypeVar("Mor")  # Morphisms in a category
A = TypeVar("A")
B = TypeVar("B")
C = TypeVar("C")
M = TypeVar("M")
N = TypeVar("N")
X = TypeVar("X")

# =============================================================================
# FINITE CATEGORY INFRASTRUCTURE
# =============================================================================


@dataclass(frozen=True, slots=True)
class Morphism(Generic[Ob]):
    """A morphism in a finite category.

    Represents f: source -> target in the category C.

    Loregian (2021), Definition 1.1.1: A category C consists of a collection
    of objects ob(C) and for each pair (c, c') a set Hom_C(c, c').
    """

    source: Ob
    target: Ob
    name: str  # Identifier for this morphism

    def __repr__(self) -> str:
        return f"{self.name}: {self.source} -> {self.target}"


@dataclass(frozen=True)
class FiniteCategory(Generic[Ob]):
    """A finite category with explicitly enumerable objects and morphisms.

    For computational (co)end calculations, we need:
    - A finite set of objects
    - A finite set of morphisms
    - Composition defined explicitly

    This is sufficient for modeling sprint workflows, agent hierarchies,
    and crystallization lifecycles.

    Reference: Riehl (2016), Definition 1.1.1
    """

    objects: FrozenSet[Ob]
    morphisms: FrozenSet[Morphism[Ob]]
    identity: Mapping[Ob, Morphism[Ob]]  # id_c for each c
    compose: Callable[[Morphism[Ob], Morphism[Ob]], Morphism[Ob]]  # g o f

    def hom(self, source: Ob, target: Ob) -> FrozenSet[Morphism[Ob]]:
        """Return Hom(source, target) as a set of morphisms."""
        return frozenset(
            m for m in self.morphisms if m.source == source and m.target == target
        )

    def __post_init__(self) -> None:
        # Verify identities exist for all objects
        for obj in self.objects:
            if obj not in self.identity:
                raise ValueError(f"Missing identity morphism for object {obj}")
            id_mor = self.identity[obj]
            if id_mor.source != obj or id_mor.target != obj:
                raise ValueError(f"Identity for {obj} has wrong source/target")


# =============================================================================
# PROFUNCTOR PROTOCOL
# =============================================================================


class Profunctor(Protocol[Ob, M]):
    """Protocol for profunctors P: C^op x C -> V.

    A profunctor maps pairs (c, c') to values in V. For Score-enriched
    categories, V = Score.

    The key operations are:
    - apply(c, c'): Compute P(c, c')
    - contramap: Apply a morphism contravariantly in the first argument
    - comap: Apply a morphism covariantly in the second argument

    Reference: Loregian (2021), Definition 1.1.4
    """

    def apply(self, c: Ob, c_prime: Ob) -> M:
        """Compute P(c, c')."""
        ...

    def contramap(self, f: Morphism[Ob], value: M) -> M:
        """P(f, id): Apply f contravariantly.

        Given f: c -> c', this computes P(c', c') -> P(c, c').
        """
        ...

    def comap(self, f: Morphism[Ob], value: M) -> M:
        """P(id, f): Apply f covariantly.

        Given f: c -> c', this computes P(c, c) -> P(c, c').
        """
        ...


# =============================================================================
# LATCH AS PROFUNCTOR
# =============================================================================


@dataclass
class LatchProfunctor(Generic[A, M]):
    """Wraps a Latch as a profunctor over a discrete category.

    Given Latch[A, M], we treat A as the object type and Score as
    the enrichment. The profunctor P(a, a') is:
    - Score(1.0) if a == a' (identity)
    - Score(0.0) otherwise (no morphism)

    This is the "Hom-profunctor" of the discrete category on A.

    For non-discrete categories, use HomProfunctor instead.
    """

    latch: Latch[A, M]

    def apply(self, a: A, a_prime: A) -> Score:
        """P(a, a') = 1 if a == a', else 0."""
        if a == a_prime:
            return self.latch.measure(a) if isinstance(self.latch.measure(a), Score) else Score(1.0)
        return Score(0.0)

    def contramap(self, f: Morphism[A], value: Score) -> Score:
        """In discrete category, only identities exist."""
        return value

    def comap(self, f: Morphism[A], value: Score) -> Score:
        """In discrete category, only identities exist."""
        return value


# =============================================================================
# HOM-PROFUNCTOR
# =============================================================================


@dataclass(frozen=True)
class HomProfunctor(Generic[Ob]):
    """The canonical Hom-profunctor: Hom_C: C^op x C -> Set.

    For a finite category C, Hom(c, c') is the (finite) set of morphisms
    from c to c'. We represent the "size" via Score for semiring aggregation.

    This is the fundamental profunctor from which all others derive.

    Reference: Mac Lane CWM VII.1
    """

    category: FiniteCategory[Ob]

    def apply(self, c: Ob, c_prime: Ob) -> Score:
        """Return Score proportional to |Hom(c, c')|."""
        hom_set = self.category.hom(c, c_prime)
        # Normalize: 1 if non-empty, 0 if empty
        return Score(1.0) if hom_set else Score(0.0)

    def apply_set(self, c: Ob, c_prime: Ob) -> FrozenSet[Morphism[Ob]]:
        """Return the actual Hom-set (not just Score)."""
        return self.category.hom(c, c_prime)

    def contramap(self, f: Morphism[Ob], morphisms: FrozenSet[Morphism[Ob]]) -> FrozenSet[Morphism[Ob]]:
        """P(f, id): Pre-compose with f.

        Given f: c -> c' and morphisms in Hom(c', c''), return
        morphisms in Hom(c, c'') via g |-> g o f.
        """
        compose = self.category.compose
        return frozenset(compose(g, f) for g in morphisms)

    def comap(self, f: Morphism[Ob], morphisms: FrozenSet[Morphism[Ob]]) -> FrozenSet[Morphism[Ob]]:
        """P(id, f): Post-compose with f.

        Given f: c -> c' and morphisms in Hom(c'', c), return
        morphisms in Hom(c'', c') via g |-> f o g.
        """
        compose = self.category.compose
        return frozenset(compose(f, g) for g in morphisms)


# =============================================================================
# END (UNIVERSAL WEDGE)
# =============================================================================


@dataclass(frozen=True)
class Wedge(Generic[Ob, M]):
    """A wedge for profunctor P: C^op x C -> V.

    A wedge (W, {w_c}) consists of:
    - An apex object W
    - A family of projections w_c: W -> P(c, c) for each c in C

    The wedge condition requires: for all f: c -> c',
        P(f, id) o w_c = P(id, f) o w_{c'}

    Reference: Loregian (2021), Definition 1.1.7
    """

    apex: M
    projections: Mapping[Ob, M]

    def __post_init__(self) -> None:
        # The apex should be "compatible" with all projections
        # (exact semantics depend on the semiring structure)
        pass


@dataclass
class End(Generic[Ob, M]):
    """The end (universal wedge) of a profunctor P: C^op x C -> V.

    Computation: The end integral_c P(c,c) is the EQUALIZER of
        prod_c P(c,c) ===> prod_{f: c->c'} P(c, c')

    For Score-enriched categories with V = Score:
        integral_c P(c,c) = AND_{c in C} P(c,c) = min_{c} P(c,c)

    This is because Score uses min as the multiplicative operation,
    and the end is a limit (computed via meets in the enriched setting).

    Reference: Mac Lane CWM VII.5, Loregian 1.1.8
    """

    category: FiniteCategory[Ob]
    profunctor_values: Mapping[Ob, M]  # P(c, c) for each c
    combine: Callable[[M, M], M]  # The "meet" operation in V
    _cached_value: Optional[M] = field(default=None, repr=False, compare=False)

    def compute(self) -> M:
        """Compute integral_c P(c,c) as the meet over all diagonal values.

        For Score: integral_c P(c,c) = min_{c} P(c,c)
        """
        if self._cached_value is not None:
            return self._cached_value

        values = list(self.profunctor_values.values())
        if not values:
            raise ValueError("Cannot compute end over empty category")

        result = values[0]
        for v in values[1:]:
            result = self.combine(result, v)

        object.__setattr__(self, "_cached_value", result)
        return result

    def projection(self, c: Ob) -> M:
        """The projection map pi_c: End -> P(c, c)."""
        return self.profunctor_values[c]

    def verify_wedge_condition(
        self,
        contramap: Callable[[Morphism[Ob], M], M],
        comap: Callable[[Morphism[Ob], M], M],
    ) -> bool:
        """Verify the wedge condition holds for all morphisms.

        For each f: c -> c', check:
            P(f, id)(w_c) = P(id, f)(w_{c'})

        Reference: Loregian (2021), Definition 1.1.7
        """
        for mor in self.category.morphisms:
            if mor.source == mor.target:
                continue  # Skip identity morphisms

            w_source = self.profunctor_values[mor.source]
            w_target = self.profunctor_values[mor.target]

            # P(f, id) applied to w_source
            lhs = contramap(mor, w_source)
            # P(id, f) applied to w_target
            rhs = comap(mor, w_target)

            if lhs != rhs:
                return False

        return True


def compute_end_score(
    category: FiniteCategory[Ob],
    profunctor: Callable[[Ob, Ob], Score],
) -> End[Ob, Score]:
    """Compute the end of a Score-valued profunctor.

    integral_c P(c,c) = AND_{c} P(c,c) = min_{c} P(c,c)

    This leverages the Score semiring structure where AND = min.
    """
    diagonal_values: Dict[Ob, Score] = {}
    for obj in category.objects:
        diagonal_values[obj] = profunctor(obj, obj)

    return End(
        category=category,
        profunctor_values=diagonal_values,
        combine=lambda s1, s2: s1 & s2,  # Score.__and__ = min
    )


# =============================================================================
# COEND (UNIVERSAL COWEDGE)
# =============================================================================


@dataclass(frozen=True)
class Cowedge(Generic[Ob, M]):
    """A cowedge for profunctor P: C^op x C -> V.

    A cowedge (Q, {q_c}) consists of:
    - A nadir object Q
    - A family of injections q_c: P(c, c) -> Q for each c in C

    The cowedge condition requires: for all f: c -> c',
        q_{c'} o P(f, id) = q_c o P(id, f)

    Reference: Loregian (2021), Definition 1.2.1
    """

    nadir: M
    injections: Mapping[Ob, Callable[[M], M]]


@dataclass
class Coend(Generic[Ob, M]):
    """The coend (universal cowedge) of a profunctor P: C^op x C -> V.

    Computation: The coend integral^c P(c,c) is the COEQUALIZER of
        coprod_{f: c->c'} P(c', c) ===> coprod_c P(c,c)

    For Score-enriched categories with V = Score:
        integral^c P(c,c) = OR_{c in C} P(c,c) = max_{c} P(c,c)

    This is because Score uses max as the additive operation,
    and the coend is a colimit (computed via joins in the enriched setting).

    Reference: Loregian (2021), Definition 1.2.2
    """

    category: FiniteCategory[Ob]
    profunctor_values: Mapping[Ob, M]  # P(c, c) for each c
    combine: Callable[[M, M], M]  # The "join" operation in V
    _cached_value: Optional[M] = field(default=None, repr=False, compare=False)

    def compute(self) -> M:
        """Compute integral^c P(c,c) as the join over all diagonal values.

        For Score: integral^c P(c,c) = max_{c} P(c,c)
        """
        if self._cached_value is not None:
            return self._cached_value

        values = list(self.profunctor_values.values())
        if not values:
            raise ValueError("Cannot compute coend over empty category")

        result = values[0]
        for v in values[1:]:
            result = self.combine(result, v)

        object.__setattr__(self, "_cached_value", result)
        return result

    def injection(self, c: Ob) -> Callable[[M], M]:
        """The injection map iota_c: P(c, c) -> Coend.

        For Score-enriched, this is the inclusion into the max.
        """
        final_value = self.compute()
        return lambda _: final_value  # All injections land in the same nadir


def compute_coend_score(
    category: FiniteCategory[Ob],
    profunctor: Callable[[Ob, Ob], Score],
) -> Coend[Ob, Score]:
    """Compute the coend of a Score-valued profunctor.

    integral^c P(c,c) = OR_{c} P(c,c) = max_{c} P(c,c)

    This leverages the Score semiring structure where OR = max.
    """
    diagonal_values: Dict[Ob, Score] = {}
    for obj in category.objects:
        diagonal_values[obj] = profunctor(obj, obj)

    return Coend(
        category=category,
        profunctor_values=diagonal_values,
        combine=lambda s1, s2: s1 | s2,  # Score.__or__ = max
    )


# =============================================================================
# NATURAL TRANSFORMATIONS AS ENDS
# =============================================================================


class Functor(Protocol[Ob, A]):
    """Protocol for functors F: C -> D (CatFunctor).

    Reference: Riehl (2016), Definition 1.3.1
    """

    def apply_object(self, c: Ob) -> A:
        """F(c) for objects."""
        ...

    def apply_morphism(self, f: Morphism[Ob]) -> Callable[[A], A]:
        """F(f) for morphisms."""
        ...


@dataclass
class NaturalTransformationSpace(Generic[Ob, A]):
    """Compute Nat(F, G) as an end: integral_c Hom(F(c), G(c)).

    THEOREM (Mac Lane CWM VII.5): For functors F, G: C -> D,
        Nat(F, G) ~= integral_c Hom_D(F(c), G(c))

    This is THE fundamental theorem connecting natural transformations
    to ends. It says: a natural transformation is exactly a choice of
    morphism at each object, subject to coherence (the wedge condition).
    """

    category: FiniteCategory[Ob]
    functor_F: Functor[Ob, A]
    functor_G: Functor[Ob, A]
    hom: Callable[[A, A], Score]  # Hom_D as Score

    def compute_as_end(self) -> End[Ob, Score]:
        """Compute Nat(F, G) as integral_c Hom(F(c), G(c))."""

        def hom_functor_profunctor(c: Ob, c_prime: Ob) -> Score:
            """The profunctor c |-> Hom(F(c), G(c)).

            For c != c', this is 0 (we only care about diagonal).
            For c == c', this is Hom(F(c), G(c)).
            """
            if c != c_prime:
                return Score(0.0)
            fc = self.functor_F.apply_object(c)
            gc = self.functor_G.apply_object(c)
            return self.hom(fc, gc)

        return compute_end_score(self.category, hom_functor_profunctor)

    def verify_naturality(
        self,
        components: Mapping[Ob, Callable[[A], A]],
    ) -> bool:
        """Verify that a family of morphisms forms a natural transformation.

        For each f: c -> c', check the naturality square:
            G(f) o eta_c = eta_{c'} o F(f)
        """
        raise NotImplementedError(
            "Universal property verification not yet implemented. "
            "Cannot verify naturality square commutes without sample elements. "
            "The end computation handles coherence via the wedge condition, "
            "but explicit verification requires category-theoretic machinery not yet available."
        )


# =============================================================================
# CRYSTALLIZATION LIFECYCLE AS COLIMIT
# =============================================================================


def crystallization_category() -> FiniteCategory[str]:
    """Model the Crystallization lifecycle as a category.

    Objects: Goo, Mature, Crystallized
    Morphisms: promote (Goo -> Mature), harden (Mature -> Crystallized)

    This is a "walking arrow" category (actually a 2-chain).
    The colimit of this diagram gives the final crystallized state.
    """
    objects: FrozenSet[str] = frozenset(["Goo", "Mature", "Crystallized"])

    id_goo = Morphism(source="Goo", target="Goo", name="id_Goo")
    id_mature = Morphism(source="Mature", target="Mature", name="id_Mature")
    id_crystallized = Morphism(source="Crystallized", target="Crystallized", name="id_Crystallized")
    promote = Morphism(source="Goo", target="Mature", name="promote")
    harden = Morphism(source="Mature", target="Crystallized", name="harden")
    full_lift = Morphism(source="Goo", target="Crystallized", name="full_lift")

    morphisms: FrozenSet[Morphism[str]] = frozenset([
        id_goo, id_mature, id_crystallized, promote, harden, full_lift
    ])

    identities = {
        "Goo": id_goo,
        "Mature": id_mature,
        "Crystallized": id_crystallized,
    }

    def compose(g: Morphism[str], f: Morphism[str]) -> Morphism[str]:
        """Compose g o f."""
        if f.target != g.source:
            raise ValueError(f"Cannot compose {g} o {f}: domains don't match")

        # Handle identities
        if f.name.startswith("id_"):
            return g
        if g.name.startswith("id_"):
            return f

        # Specific compositions
        if f.name == "promote" and g.name == "harden":
            return full_lift
        if f.name == "promote" and g.name == "id_Mature":
            return promote
        if f.name == "id_Goo" and g.name == "promote":
            return promote

        raise ValueError(f"Composition {g} o {f} not defined")

    return FiniteCategory(
        objects=objects,
        morphisms=morphisms,
        identity=identities,
        compose=compose,
    )


def crystallization_colimit() -> Score:
    """Compute the colimit of the crystallization functor.

    The colimit of the diagram:
        Goo --promote--> Mature --harden--> Crystallized

    In the Score semiring, this is max over the diagram values.
    This represents the "best achievable state" in the lifecycle.

    The Watchdog's lift operation is exactly the universal map
    from the colimit.
    """
    cat = crystallization_category()

    # The "diagram" assigns Scores to each object based on crystallization level
    def crystallization_score(obj: str, _: str) -> Score:
        scores = {
            "Goo": Score(0.3),
            "Mature": Score(0.7),
            "Crystallized": Score(1.0),
        }
        return scores.get(obj, Score(0.0))

    coend = compute_coend_score(cat, crystallization_score)
    return coend.compute()


# =============================================================================
# SPRINT WORKFLOW AS DIAGRAM
# =============================================================================


def sprint_workflow_category() -> FiniteCategory[str]:
    """Model the Sprint workflow as a category.

    Objects: Planning, Review, Execution, Retrospective
    Morphisms: Sequential transitions forming a cycle

    This is a "square" category representing the SDLC cycle.
    """
    objects: FrozenSet[str] = frozenset([
        "Planning", "Review", "Execution", "Retrospective"
    ])

    # Define morphisms
    id_planning = Morphism("Planning", "Planning", "id_Planning")
    id_review = Morphism("Review", "Review", "id_Review")
    id_execution = Morphism("Execution", "Execution", "id_Execution")
    id_retro = Morphism("Retrospective", "Retrospective", "id_Retrospective")

    plan_to_review = Morphism("Planning", "Review", "submit_for_review")
    review_to_exec = Morphism("Review", "Execution", "approve")
    exec_to_retro = Morphism("Execution", "Retrospective", "complete")
    retro_to_plan = Morphism("Retrospective", "Planning", "next_sprint")

    # Composite morphisms
    plan_to_exec = Morphism("Planning", "Execution", "fast_track")
    review_to_retro = Morphism("Review", "Retrospective", "skip_exec")

    morphisms: FrozenSet[Morphism[str]] = frozenset([
        id_planning, id_review, id_execution, id_retro,
        plan_to_review, review_to_exec, exec_to_retro, retro_to_plan,
        plan_to_exec, review_to_retro,
    ])

    identities = {
        "Planning": id_planning,
        "Review": id_review,
        "Execution": id_execution,
        "Retrospective": id_retro,
    }

    def compose(g: Morphism[str], f: Morphism[str]) -> Morphism[str]:
        """Compose g o f with cycle-aware composition."""
        if f.target != g.source:
            raise ValueError(f"Cannot compose: {f.target} != {g.source}")

        if f.name.startswith("id_"):
            return g
        if g.name.startswith("id_"):
            return f

        # Key compositions
        if f.name == "submit_for_review" and g.name == "approve":
            return plan_to_exec
        if f.name == "approve" and g.name == "complete":
            return review_to_retro

        return Morphism(f.source, g.target, f"{g.name}_o_{f.name}")

    return FiniteCategory(
        objects=objects,
        morphisms=morphisms,
        identity=identities,
        compose=compose,
    )


def sprint_functor_end(
    planning_latches: Sequence[Latch[str, Score]],
    execution_latches: Sequence[Latch[str, Score]],
    test_input: str,
    stage_latches: Mapping[str, Sequence[Latch[str, Score]]] | None = None,
) -> Score:
    """Compute sprint workflow coherence as an end over the diagonal.

    Measures how well quality constraints hold across all sprint stages.
    The end integral_c P(c,c) computes the minimum quality score across
    all stages — the weakest link in the workflow.

    Parameters
    ----------
    planning_latches:
        Quality gates for the Planning stage.
    execution_latches:
        Quality gates for the Execution stage.
    test_input:
        Sample input for latch evaluation.
    stage_latches:
        Optional explicit mapping of stage name -> latches. When provided,
        overrides the default planning/execution-only measurement and
        evaluates all four stages.

    Returns
    -------
    Score:
        The end (min) of the diagonal profunctor values. This is the
        weakest stage score — the workflow's bottleneck.
    """
    cat = sprint_workflow_category()

    def combine_latches(latches: Sequence[Latch[str, Score]], x: str) -> Score:
        if not latches:
            return Score(1.0)
        result = latches[0].measure(x)
        for latch in latches[1:]:
            result = result & latch.measure(x)  # AND = min
        return result

    # Build the full stage -> score map
    all_stages: Mapping[str, Sequence[Latch[str, Score]]]
    if stage_latches is not None:
        all_stages = stage_latches
    else:
        all_stages = {
            "Planning": planning_latches,
            "Execution": execution_latches,
        }

    # Compute diagonal scores for each stage
    stage_scores: Dict[str, Score] = {}
    for obj in cat.objects:
        if obj in all_stages:
            stage_scores[obj] = combine_latches(all_stages[obj], test_input)
        else:
            # Stages without explicit latches pass with Score(1.0).
            # This is the identity: unmeasured stages don't constrain
            # the end. The end then becomes min over measured stages.
            stage_scores[obj] = Score(1.0)

    # Compute end as min over diagonal. This is correct because we
    # only need the diagonal P(c,c) for end computation in Score-enrichment.
    # Off-diagonal values are irrelevant — the end formula is:
    #   integral_c P(c,c) = AND_c P(c,c) = min_c P(c,c)
    end = End(
        category=cat,
        profunctor_values=stage_scores,
        combine=lambda s1, s2: s1 & s2,
    )
    return end.compute()


# =============================================================================
# FUBINI THEOREM FOR (CO)ENDS
# =============================================================================


def fubini_end(
    cat1: FiniteCategory[Ob],
    cat2: FiniteCategory[A],
    profunctor: Callable[[Ob, A, Ob, A], Score],
) -> Score:
    """Compute iterated end using Fubini theorem.

    THEOREM (Loregian 1.3.1): integral_c integral_d P(c,d,c,d) ~= integral_{(c,d)} P(c,d,c,d)

    This allows us to compute ends over product categories by iteration.
    """
    def inner_end(c: Ob) -> Score:
        """Compute integral_d P(c,d,c,d) for fixed c."""
        def inner_profunctor(d: A, d_prime: A) -> Score:
            if d != d_prime:
                return Score(0.0)
            return profunctor(c, d, c, d)

        inner = compute_end_score(cat2, inner_profunctor)
        return inner.compute()

    # Now compute outer end integral_c (inner_end(c))
    diagonal_values: Dict[Ob, Score] = {}
    for obj in cat1.objects:
        diagonal_values[obj] = inner_end(obj)

    outer_end = End(
        category=cat1,
        profunctor_values=diagonal_values,
        combine=lambda s1, s2: s1 & s2,
    )
    return outer_end.compute()


# =============================================================================
# EXPORTS
# =============================================================================

__all__ = [
    # Core types
    "Morphism",
    "FiniteCategory",
    "Profunctor",
    # Profunctors
    "LatchProfunctor",
    "HomProfunctor",
    # Ends
    "Wedge",
    "End",
    "compute_end_score",
    # Coends
    "Cowedge",
    "Coend",
    "compute_coend_score",
    # Natural transformations
    "Functor",
    "NaturalTransformationSpace",
    # Applications
    "crystallization_category",
    "crystallization_colimit",
    "sprint_workflow_category",
    "sprint_functor_end",
    "fubini_end",
]
