"""Concrete worked example: associativity replay forces an algebra interface.

Provides an executable demonstration of Section 0.2.4 worked example.
"""

from typing import Any, Dict, List, Tuple
from .emergence import StructureDerived, RefusedFormalism


class BinaryOperation:
    """Represents a binary operation star on a finite carrier set."""

    def __init__(self, carrier: List[Any], table: Dict[Tuple[Any, Any], Any]) -> None:
        self.carrier = carrier
        self.table = table

    def evaluate(self, x: Any, y: Any) -> Any:
        if x not in self.carrier or y not in self.carrier:
            raise ValueError(f"Inputs must be in carrier {self.carrier}")
        return self.table[(x, y)]


def check_associativity(op: BinaryOperation) -> Tuple[bool, List[Tuple[Any, Any, Any]]]:
    """Exhaustively verify associativity for all triples in the carrier set."""
    failures = []
    for a in op.carrier:
        for b in op.carrier:
            for c in op.carrier:
                lhs = op.evaluate(op.evaluate(a, b), c)
                rhs = op.evaluate(a, op.evaluate(b, c))
                if lhs != rhs:
                    failures.append((a, b, c))
    return len(failures) == 0, failures


class AlgebraLiftOperator:
    """The licensed algebra lift Lambda_Alg."""

    def __init__(self, op: BinaryOperation) -> None:
        self.op = op

    def __call__(self, witness: Any) -> Any:
        # Resolves the associativity witness by checking the operation table
        is_assoc, failures = check_associativity(self.op)
        if not is_assoc:
            return RefusedFormalism(
                "Algebra", f"Associativity check failed for triples: {failures}"
            )
        return StructureDerived(
            "Algebra", f"Replayed associativity on carrier {self.op.carrier}"
        )
