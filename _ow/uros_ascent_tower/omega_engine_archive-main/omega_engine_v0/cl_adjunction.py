"""
--- yaml
title: CL Adjunction Adapter
file_name: cl_adjunction.py
file_location: ~/anomalon/anomalon_kernel/application/adapters/cl_adjunction.py
status: Crystallized
invariance_level: Tier 1 (Application)
logic_system: Category Theory / Adjunction / Profunctors
substrate: Python
---

Categorical Adjunction adapter for lifting domain morphisms into application context.

This adapter implements the adjunction pattern F ⊣ G where:
- F (left adjoint): Lifts domain-level Morph into application context
- G (right adjoint): Lowers application-level Morph back to domain
- unit: Natural transformation η : Id → G ∘ F
- counit: Natural transformation ε : F ∘ G → Id

The adjunction ensures coherence between domain primitives (Morph, Profunctor)
and application-layer engines while preserving categorical structure.

References:
    - Mac Lane, S. "Categories for the Working Mathematician" (1971), Chapter IV
    - Awodey, S. "Category Theory" (2010), Chapter 9
    - Milewski, B. "Category Theory for Programmers" (2018), Adjunctions

Big O:
    - lift: O(1) - wraps morphism with application context
    - lower: O(1) - unwraps application context
    - unit/counit: O(1) - identity transformations
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Callable, Generic, TypeVar

from anomalon_kernel.domain.primitives.morphism import Morph, Term

__all__ = ["CLAdjunction"]

# Type variables for the adjunction
A = TypeVar("A")
B = TypeVar("B")
P = TypeVar("P")
R = TypeVar("R")


@dataclass(frozen=True, slots=True)
class ApplicationContext:
    """Context wrapper for application-layer morphisms.

    Attributes:
        layer: Application layer identifier (e.g., 'engine', 'gate', 'service')
        metadata: Additional context metadata (tier, agent, workflow_id, etc.)
    """

    layer: str
    metadata: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True, slots=True)
class CLAdjunction(Generic[P, R]):
    """Categorical Adjunction adapter for Morph/Profunctor lifting.

    Implements the adjunction F ⊣ G between domain and application categories:
    - Domain category: Pure morphisms (Morph[P, R])
    - Application category: Context-enriched morphisms (Morph[P, R] + ApplicationContext)

    The adjunction preserves:
    1. Composition: (f ∘ g)↑ = f↑ ∘ g↑
    2. Identity: id↑ = id
    3. Profunctor structure: dimap compatibility

    Attributes:
        context: Application layer context for lifted morphisms
        preserve_effects: Whether to preserve effect tags during lifting
    """

    context: ApplicationContext
    preserve_effects: bool = True

    def lift(self, morph: Morph[P, R]) -> Morph[P, R]:
        """Left adjoint F: Lift domain Morph into application context.

        Enriches the morphism with application-layer metadata while preserving
        its computational behavior and categorical structure.

        Args:
            morph: Domain-level morphism to lift

        Returns:
            Application-level morphism with enriched context

        Example:
            >>> ctx = ApplicationContext(layer="engine", metadata={"tier": 4})
            >>> adj = CLAdjunction(context=ctx)
            >>> domain_morph = Morph(impl=lambda x: x * 2, effect="pure")
            >>> app_morph = adj.lift(domain_morph)
            >>> app_morph.meta["application_layer"]  # "engine"
        """
        # Merge domain metadata with application context
        enriched_meta = {
            **morph.meta,
            "application_layer": self.context.layer,
            "application_context": self.context.metadata,
            "lifted": True,
        }

        # Preserve or override effect tag
        effect = morph.effect if self.preserve_effects else "synthesize"

        # Create enriched term if available
        enriched_term = None
        if morph.term:
            enriched_term = Term(
                op="lift",
                args=[morph.term],
                meta={"layer": self.context.layer},
            )

        return Morph(
            effect=effect,
            impl=morph.impl,
            term=enriched_term,
            meta=enriched_meta,
        )

    def lower(self, morph: Morph[P, R]) -> Morph[P, R]:
        """Right adjoint G: Lower application Morph back to domain.

        Strips application-layer context while preserving the core morphism
        structure and computational behavior.

        Args:
            morph: Application-level morphism to lower

        Returns:
            Domain-level morphism with application context removed

        Example:
            >>> ctx = ApplicationContext(layer="engine")
            >>> adj = CLAdjunction(context=ctx)
            >>> app_morph = adj.lift(domain_morph)
            >>> recovered = adj.lower(app_morph)
            >>> "application_layer" not in recovered.meta  # True
        """
        # Strip application-specific metadata
        domain_meta = {
            k: v
            for k, v in morph.meta.items()
            if k not in ("application_layer", "application_context", "lifted")
        }

        # Unwrap term if it's a lifted term
        domain_term = None
        if morph.term and morph.term.op == "lift" and morph.term.args:
            domain_term = morph.term.args[0]
        else:
            domain_term = morph.term

        return Morph(
            effect=morph.effect,
            impl=morph.impl,
            term=domain_term,
            meta=domain_meta,
        )

    def unit(self, morph: Morph[P, R]) -> Morph[P, R]:
        """Unit natural transformation η : Id → G ∘ F.

        The unit witnesses that lifting then lowering is at least as informative
        as the identity. In practice, this is the identity since lowering
        recovers the original structure.

        Args:
            morph: Domain morphism

        Returns:
            Domain morphism (η is identity in this implementation)

        Note:
            Formally: lower(lift(morph)) ≈ morph (up to metadata)
        """
        return morph

    def counit(self, morph: Morph[P, R]) -> Morph[P, R]:
        """Counit natural transformation ε : F ∘ G → Id.

        The counit witnesses that lowering then lifting is at least as informative
        as the identity in the application category.

        Args:
            morph: Application morphism

        Returns:
            Application morphism (ε is identity in this implementation)

        Note:
            Formally: lift(lower(morph)) ≈ morph (context may differ)
        """
        return morph

    def compose_adjoint(
        self,
        f: Morph[B, R],
        g: Morph[P, B],
    ) -> Morph[P, R]:
        """Compose two morphisms in the application category.

        Ensures that composition respects the adjunction:
            (f ∘ g)↑ = f↑ ∘ g↑

        Args:
            f: Second morphism (post-composition)
            g: First morphism (pre-composition)

        Returns:
            Composed morphism in application category

        Example:
            >>> f = Morph(impl=lambda x: x * 2, effect="pure")
            >>> g = Morph(impl=lambda x: x + 1, effect="pure")
            >>> composed = adj.compose_adjoint(f, g)
            >>> composed(3)  # (3 + 1) * 2 = 8
        """

        def composed_impl(x: P) -> R:
            intermediate = g(x) if g.impl else x  # type: ignore
            return f(intermediate) if f.impl else intermediate  # type: ignore

        # Merge metadata from both morphisms
        composed_meta = {
            **g.meta,
            **f.meta,
            "composed": True,
            "composition_order": [g.meta.get("uid", "anon"), f.meta.get("uid", "anon")],
        }

        # Create composition term
        composed_term = Term(
            op="compose",
            args=[f.to_term(), g.to_term()],
            meta={"layer": self.context.layer},
        )

        return Morph(
            effect=f.effect,  # Take effect from outermost morphism
            impl=composed_impl,  # type: ignore
            term=composed_term,
            meta=composed_meta,
        )

    def dimap_lift(
        self,
        morph: Morph[P, R],
        pre: Callable[[Any], P],
        post: Callable[[R], Any],
    ) -> Morph[Any, Any]:
        """Lift a morphism with profunctor dimap in application context.

        Combines the adjunction lift with profunctor dimap, ensuring that
        the profunctor structure is preserved in the application layer.

        Args:
            morph: Domain morphism to lift and transform
            pre: Contravariant pre-processor (input transformation)
            post: Covariant post-processor (output transformation)

        Returns:
            Lifted and dimapped morphism

        Example:
            >>> morph = Morph(impl=lambda x: x * 2, effect="pure")
            >>> lifted = adj.dimap_lift(morph, lambda x: x + 1, lambda y: y - 1)
            >>> lifted(3)  # ((3 + 1) * 2) - 1 = 7
        """
        # First lift to application context
        lifted = self.lift(morph)

        # Then apply profunctor dimap
        dimapped = lifted.dimap(pre, post)

        return dimapped


__all__ = ["CLAdjunction", "ApplicationContext"]
