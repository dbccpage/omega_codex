from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


@dataclass(frozen=True)
class TestTierRule:
    """File-presence obligation for a named test tier."""

    name: str
    patterns: tuple[str, ...]
    execution_kind: str = "pytest"
    minimum_mutation_score: float | None = None

    def __post_init__(self) -> None:
        if not self.name.strip() or not self.patterns:
            raise ValueError("test tier rules require a name and patterns")
        if self.execution_kind not in {"pytest", "mutation_style", "mutation_engine"}:
            raise ValueError(f"unsupported test execution kind: {self.execution_kind!r}")
        if self.execution_kind == "mutation_engine":
            score = self.minimum_mutation_score
            if score is None or isinstance(score, bool) or (not 0 <= score <= 100):
                raise ValueError("mutation engine tiers require a score from 0 through 100")
        elif self.minimum_mutation_score is not None:
            raise ValueError("only mutation engine tiers may declare a mutation score")
