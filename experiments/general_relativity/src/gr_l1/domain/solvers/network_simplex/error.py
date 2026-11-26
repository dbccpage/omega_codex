"""Network simplex error definitions.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any


class NetworkSimplexError(Exception):
    """Network simplex error enum / payload."""

    EMPTY_GRAPH = "EmptyGraph"
    DEMAND_LENGTH_MISMATCH = "DemandLengthMismatch"
    UNBALANCED_DEMAND = "UnbalancedDemand"
    NEGATIVE_WEIGHT = "NegativeWeight"
    INFEASIBLE = "Infeasible"
    ITERATION_LIMIT_EXCEEDED = "IterationLimitExceeded"
    INVALID_BASIS = "InvalidBasis"
    ARITHMETIC_OVERFLOW = "ArithmeticOverflow"
    INVALID_CARRIER = "InvalidCarrier"
    UNSUPPORTED_ARC_BOUNDS = "UnsupportedArcBounds"

    def __init__(self, kind: str, **data: Any) -> None:
        self.kind = kind
        self.data = data
        super().__init__(self._format())

    def _format(self) -> str:
        if self.kind == self.DEMAND_LENGTH_MISMATCH:
            return (
                f"Demand length mismatch: expected {self.data.get('expected')}, "
                f"found {self.data.get('found')}"
            )
        if self.kind == self.UNBALANCED_DEMAND:
            return f"Unbalanced demand sum: {self.data.get('sum')} (must be 0)"
        if self.kind == self.NEGATIVE_WEIGHT:
            return (
                f"Negative edge weight for edge {self.data.get('edge')}: "
                f"{self.data.get('weight')}"
            )
        if self.kind == self.ITERATION_LIMIT_EXCEEDED:
            return f"Iteration limit exceeded: {self.data.get('limit')}"
        if self.kind == self.INVALID_CARRIER:
            return f"Invalid carrier: {self.data.get('message', '')}"
        if self.kind == self.UNSUPPORTED_ARC_BOUNDS:
            return f"Unsupported arc bounds: {self.data.get('message', '')}"
        return self.kind

    @classmethod
    def empty_graph(cls) -> NetworkSimplexError:
        return cls(cls.EMPTY_GRAPH)

    @classmethod
    def invalid_carrier(cls, message: str) -> NetworkSimplexError:
        return cls(cls.INVALID_CARRIER, message=message)

    @classmethod
    def demand_length_mismatch(cls, expected: int, found: int) -> NetworkSimplexError:
        return cls(cls.DEMAND_LENGTH_MISMATCH, expected=expected, found=found)

    @classmethod
    def unbalanced_demand(cls, sum: int) -> NetworkSimplexError:
        return cls(cls.UNBALANCED_DEMAND, sum=sum)

    @classmethod
    def negative_weight(cls, edge: int, weight: int) -> NetworkSimplexError:
        return cls(cls.NEGATIVE_WEIGHT, edge=edge, weight=weight)

    @classmethod
    def infeasible(cls) -> NetworkSimplexError:
        return cls(cls.INFEASIBLE)

    @classmethod
    def iteration_limit_exceeded(cls, limit: int) -> NetworkSimplexError:
        return cls(cls.ITERATION_LIMIT_EXCEEDED, limit=limit)

    @classmethod
    def invalid_basis(cls) -> NetworkSimplexError:
        return cls(cls.INVALID_BASIS)

    @classmethod
    def arithmetic_overflow(cls) -> NetworkSimplexError:
        return cls(cls.ARITHMETIC_OVERFLOW)

    @classmethod
    def unsupported_arc_bounds(cls, message: str) -> NetworkSimplexError:
        return cls(cls.UNSUPPORTED_ARC_BOUNDS, message=message)

    def __eq__(self, other: object) -> bool:
        return (
            type(self) is type(other)
            and isinstance(other, NetworkSimplexError)
            and self.kind == other.kind
            and self.data == other.data
        )

    def __hash__(self) -> int:
        return hash((self.kind, tuple(sorted(self.data.items()))))


__all__ = ["NetworkSimplexError"]
