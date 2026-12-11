"""Solution container for integer network simplex.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field


@dataclass
class NetworkSimplexSolution:
    objective: int
    flow: list[int] = field(default_factory=list)
    potential: list[int] = field(default_factory=list)
    reduced_costs: list[int] = field(default_factory=list)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, NetworkSimplexSolution):
            return False
        return (self.objective, self.flow, self.potential, self.reduced_costs) == (
            other.objective,
            other.flow,
            other.potential,
            other.reduced_costs,
        )


__all__ = ["NetworkSimplexSolution"]
