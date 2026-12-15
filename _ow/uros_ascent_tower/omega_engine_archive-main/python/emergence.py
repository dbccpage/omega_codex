"""Formalism emergence predicates and structure terminals.

Implements Section 0.2.4 (Derived Mathematics from Obstruction Normal Forms)
forcing predicates and structure-derived terminals.
"""

from typing import Any, Callable, Dict, List, Set, Union

# Canonical structure terminals live in omega_types.terminal. Import and
# re-export them here so objects flowing through emergence/algebra_lift are
# instances of omega_types.terminal.Terminal (no separate local hierarchy).
from omega_types.terminal import (
    StructureDerived,
    LiftRequired,
    RefusedFormalism,
)

# FormalismTerminal is the structure-terminal sum type, expressed over the
# canonical omega_types classes.
FormalismTerminal = Union[StructureDerived, LiftRequired, RefusedFormalism]


class FormalismEmergenceEngine:
    """Forcing engine for relative formalism emergence."""

    def __init__(self) -> None:
        self.sub_interfaces: Dict[str, Set[str]] = {}
        self.formalism_resolvers: Dict[str, Callable[[Any, Any], bool]] = {}

    def register_sub_interfaces(self, name: str, sub_ints: Set[str]) -> None:
        self.sub_interfaces[name] = sub_ints

    def register_resolver(
        self, name: str, check_func: Callable[[Any, Any], bool]
    ) -> None:
        self.formalism_resolvers[name] = check_func

    def resolve(
        self, action: Callable[[Any], Any], witness: Any, formalism: str
    ) -> bool:
        """Check if action resolves the witness under the given formalism."""
        resolver = self.formalism_resolvers.get(formalism)
        if not resolver:
            return False
        try:
            resolved_state = action(witness)
            return resolver(resolved_state, action)
        except Exception:
            return False

    def is_open(
        self, witness: Any, registry: List[Callable[[Any], Any]], formalism: str
    ) -> bool:
        """True if the witness cannot be resolved by any action in the current registry."""
        return not any(self.resolve(a, witness, formalism) for a in registry)

    def is_minimal_interface(
        self, formalism: str, witness: Any, action: Callable[[Any], Any]
    ) -> bool:
        """True if no proper sub-interface of formalism can resolve the witness."""
        subs = self.sub_interfaces.get(formalism, set())
        for sub in subs:
            if self.resolve(action, witness, sub):
                return False
        return True

    def forced_lift(
        self,
        formalism: str,
        witness: Any,
        current_registry: List[Callable[[Any], Any]],
        lift_operator: Callable[[Any], Any],
    ) -> bool:
        """Check if the formalism lift is forced.

        Forced iff:
        1. It is currently Open (not resolvable in the current registry).
        2. The lift operator resolves it.
        3. The formalism is minimal.
        """
        # 1. Open
        if not self.is_open(witness, current_registry, formalism):
            return False

        # 2. Lift operator resolves it
        if not self.resolve(lift_operator, witness, formalism):
            return False

        # 3. Minimal
        if not self.is_minimal_interface(formalism, witness, lift_operator):
            return False

        return True
