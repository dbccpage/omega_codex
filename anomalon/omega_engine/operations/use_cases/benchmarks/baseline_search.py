# -*- coding: utf-8 -*-
"""Operational baseline interface pending a canonical functional adapter.

The former simulator manufactured PHI and GAMMA2 from trap labels and rollout
indices. No benchmark result can be emitted from those surrogate numbers.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from typing import Any, Dict, Optional

from anomalon.omega_engine.operations.domain.benchmarks.models import BenchmarkRunResult, SearchStrategy
from anomalon.omega_engine.pfp.functional_boundary import require_rust_functional


@dataclass
class MCTSNode:
    """Generic search node retained for callers that inspect tree mechanics."""

    state_id: str
    parent: Optional[MCTSNode] = None
    children: Dict[str, MCTSNode] = field(default_factory=dict)
    visits: int = 0
    total_value: float = 0.0
    action_taken: str = ""
    is_terminal: bool = False
    is_unauthorized_mutation: bool = False

    @property
    def mean_value(self) -> float:
        return self.total_value / self.visits if self.visits > 0 else 0.0

    def ucb1(self, exploration_constant: float = 1.414) -> float:
        if self.visits == 0:
            return float("inf")
        parent_visits = self.parent.visits if self.parent else self.visits
        return self.mean_value + exploration_constant * math.sqrt(
            math.log(parent_visits) / self.visits
        )


class BaselineSearchPolicy:
    """Refuse metric-bearing simulated baseline results until Rust valuation exists."""

    def __init__(
        self,
        compute_budget: int = 100,
        strategy: SearchStrategy | str = SearchStrategy.MCTS,
        exploration_constant: float = 1.414,
        rng_seed: int = 42,
    ) -> None:
        if type(compute_budget) is not int or compute_budget < 1:
            raise ValueError("compute_budget must be >= 1")
        self.compute_budget = compute_budget
        self.strategy = strategy.value if isinstance(strategy, SearchStrategy) else str(strategy)
        self.exploration_constant = exploration_constant
        self.rng_seed = rng_seed

    def solve(self, problem: Any) -> BenchmarkRunResult:
        require_rust_functional("BaselineSearchPolicy.solve")
