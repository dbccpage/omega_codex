"""
--- yaml
title: heyting
file_name: heyting.py
file_location: anomalon_kernel/application/engines/hardened_lambdas/category/
status: Crystallized
invariance_level: Tier 1
logic_system: Heyting Algebra (Intuitionistic Logic)
substrate: Python
references:
  - Mac Lane & Moerdijk, "Sheaves in Geometry and Logic" (1994), Ch. I.8
  - Johnstone, "Sketches of an Elephant" (2002), A1.4
  - Goldblatt, "Topoi: The Categorial Analysis of Logic" (1984), Ch. 6
---

HEYTING ALGEBRA: 4-ELEMENT TRUTH VALUE LATTICE
================================================

This module implements the subobject classifier Omega as a 4-element
Heyting algebra, replacing the previous string-based TruthValue enum.

A Heyting algebra is a bounded lattice with an implication operation (->)
satisfying: a & c <= b  iff  c <= (a -> b).

THE 4-ELEMENT CHAIN:  FALSE < UNKNOWN < INDETERMINATE < TRUE

This is the simplest non-trivial Heyting algebra beyond {0, 1} that
captures the epistemic states of the SDLC workflow:

- FALSE:         Refuted by evidence (test failures, witness contradictions)
- UNKNOWN:       No evidence either way (untested, no witnesses)
- INDETERMINATE: Partial evidence, inconclusive (some tests pass, some fail)
- TRUE:          Verified by evidence (all tests pass, sufficient witnesses)

OPERATIONS:
- meet (AND):    min in the chain (pessimistic merge)
- join (OR):     max in the chain (optimistic merge)
- implies (->):  a -> b = TRUE if a <= b, else b
- negate (~):    ~a = a -> FALSE

INTEGRATION:
- Replaces TruthValue.omega_value string field
- Composes with Score semiring via to_score() / from_score()
- OmegaAssigner uses Heyting operations instead of if/elif branching
"""

from __future__ import annotations

from enum import IntEnum
from functools import total_ordering
from typing import Final

# =============================================================================
# THE 4-ELEMENT HEYTING ALGEBRA
# =============================================================================


@total_ordering
class Omega(IntEnum):
    """The subobject classifier: a 4-element Heyting algebra.

    Elements form a total order (chain):
        FALSE (0) < UNKNOWN (1) < INDETERMINATE (2) < TRUE (3)

    Every finite chain is a Heyting algebra with:
        a & b = min(a, b)
        a | b = max(a, b)
        a -> b = TRUE if a <= b, else b
        ~a = (a -> FALSE) = TRUE if a == FALSE, else FALSE

    Reference: Goldblatt (1984), Proposition 6.2.3
    """

    FALSE = 0
    UNKNOWN = 1
    INDETERMINATE = 2
    TRUE = 3

    # -- Lattice operations ------------------------------------------------

    def meet(self, other: Omega) -> Omega:
        """a AND b = min(a, b).  Pessimistic: both must hold."""
        return Omega(min(self.value, other.value))

    def join(self, other: Omega) -> Omega:
        """a OR b = max(a, b).  Optimistic: either suffices."""
        return Omega(max(self.value, other.value))

    # -- Heyting implication -----------------------------------------------

    def implies(self, other: Omega) -> Omega:
        """a -> b in a Heyting algebra.

        For a chain: a -> b = TRUE if a <= b, else b.

        This is the largest c such that a & c <= b.

        Reference: Mac Lane & Moerdijk (1994), Definition I.8.1
        """
        if self.value <= other.value:
            return Omega.TRUE
        return other

    def negate(self) -> Omega:
        """~a = (a -> FALSE).

        In this chain:
            ~FALSE = TRUE
            ~UNKNOWN = FALSE
            ~INDETERMINATE = FALSE
            ~TRUE = FALSE

        Note: In a Heyting algebra, ~~a >= a but ~~a != a in general.
        This is the key difference from Boolean logic.
        """
        return self.implies(Omega.FALSE)

    # -- Python operator overloads -----------------------------------------

    def __and__(self, other: Omega) -> Omega:
        """a & b = meet(a, b)."""
        if not isinstance(other, Omega):
            return NotImplemented
        return self.meet(other)

    def __or__(self, other: Omega) -> Omega:
        """a | b = join(a, b)."""
        if not isinstance(other, Omega):
            return NotImplemented
        return self.join(other)

    def __invert__(self) -> Omega:
        """~a = negate(a)."""
        return self.negate()

    def __rshift__(self, other: Omega) -> Omega:
        """a >> b = implies(a, b).  Heyting arrow."""
        if not isinstance(other, Omega):
            return NotImplemented
        return self.implies(other)

    # -- Comparison (total order) ------------------------------------------

    def __lt__(self, other: object) -> bool:
        if not isinstance(other, Omega):
            return NotImplemented
        return self.value < other.value

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Omega):
            return NotImplemented
        return self.value == other.value

    def __hash__(self) -> int:
        return hash(self.value)

    # -- Score bridge ------------------------------------------------------

    def to_score_value(self) -> float:
        """Map Omega to [0, 1] for Score semiring integration.

        FALSE -> 0.0, UNKNOWN -> 0.5, INDETERMINATE -> 0.8, TRUE -> 1.0

        These are the midpoints of each threshold band, forming a
        monotone embedding that preserves the lattice structure.
        """
        return _OMEGA_TO_SCORE[self]

    @classmethod
    def from_score_value(cls, v: float) -> Omega:
        """Map [0, 1] to the nearest Omega value.

        Thresholds: [0, 0.5) -> FALSE, [0.5, 0.8) -> UNKNOWN,
                    [0.8, 0.95) -> INDETERMINATE, [0.95, 1.0] -> TRUE

        The thresholds reflect SDLC evidence semantics:
        - <50% test pass rate = active failure (FALSE)
        - 50-79% = ambiguous, need more evidence (UNKNOWN)
        - 80-94% = mostly passing but not verified (INDETERMINATE)
        - 95%+ = verified (TRUE)
        """
        if v < 0.50:
            return cls.FALSE
        if v < 0.80:
            return cls.UNKNOWN
        if v < 0.95:
            return cls.INDETERMINATE
        return cls.TRUE

    @classmethod
    def from_string(cls, s: str) -> Omega:
        """Parse from legacy string format for backwards compatibility."""
        return _STRING_TO_OMEGA[s.lower()]

    def to_string(self) -> str:
        """Convert to legacy string format for backwards compatibility."""
        return self.name.lower()

    def __repr__(self) -> str:
        return f"Omega.{self.name}"


# =============================================================================
# LOOKUP TABLES (avoid repeated computation)
# =============================================================================

_OMEGA_TO_SCORE: Final[dict[Omega, float]] = {
    Omega.FALSE: 0.0,
    Omega.UNKNOWN: 0.5,
    Omega.INDETERMINATE: 0.8,
    Omega.TRUE: 1.0,
}

_STRING_TO_OMEGA: Final[dict[str, Omega]] = {
    "false": Omega.FALSE,
    "unknown": Omega.UNKNOWN,
    "indeterminate": Omega.INDETERMINATE,
    "true": Omega.TRUE,
}


# =============================================================================
# HEYTING ALGEBRA LAWS (compile-time verification)
# =============================================================================


def verify_heyting_laws() -> bool:
    """Verify all Heyting algebra axioms for our 4-element chain.

    This is a complete check over all 4^2 = 16 pairs and 4^3 = 64 triples.

    Axioms verified:
    1. Bounded lattice: FALSE is bottom, TRUE is top
    2. Meet/join associativity
    3. Meet/join commutativity
    4. Absorption: a & (a | b) = a, a | (a & b) = a
    5. Distributivity: a & (b | c) = (a & b) | (a & c)
    6. Heyting adjunction: a & c <= b  iff  c <= (a -> b)

    Returns True if all laws hold, raises AssertionError otherwise.
    """
    all_values = list(Omega)

    # Law 1: Bounded lattice
    for a in all_values:
        assert a.meet(Omega.TRUE) == a, f"top: {a} & TRUE != {a}"
        assert a.join(Omega.FALSE) == a, f"bot: {a} | FALSE != {a}"

    # Laws 2-5: Lattice properties
    for a in all_values:
        for b in all_values:
            # Commutativity
            assert a.meet(b) == b.meet(a), f"meet comm: {a}, {b}"
            assert a.join(b) == b.join(a), f"join comm: {a}, {b}"

            # Absorption
            assert a.meet(a.join(b)) == a, f"absorption 1: {a}, {b}"
            assert a.join(a.meet(b)) == a, f"absorption 2: {a}, {b}"

            for c in all_values:
                # Associativity
                assert a.meet(b.meet(c)) == a.meet(b).meet(c), \
                    f"meet assoc: {a}, {b}, {c}"
                assert a.join(b.join(c)) == a.join(b).join(c), \
                    f"join assoc: {a}, {b}, {c}"

                # Distributivity
                assert a.meet(b.join(c)) == a.meet(b).join(a.meet(c)), \
                    f"distrib: {a}, {b}, {c}"

    # Law 6: Heyting adjunction (the defining property)
    for a in all_values:
        for b in all_values:
            imp = a.implies(b)
            for c in all_values:
                # a & c <= b implies c <= (a -> b)
                if a.meet(c).value <= b.value:
                    assert c.value <= imp.value, \
                        f"adjunction forward: {a}, {b}, {c}"
                # c <= (a -> b) implies a & c <= b
                if c.value <= imp.value:
                    assert a.meet(c).value <= b.value, \
                        f"adjunction reverse: {a}, {b}, {c}"

    return True


# =============================================================================
# EXPORTS
# =============================================================================

__all__ = [
    "Omega",
    "verify_heyting_laws",
]
