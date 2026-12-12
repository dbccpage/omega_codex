"""Canonical skill budget policy and limits.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class SkillBudgetPolicy:
    """Enforces size and line budgets for hot-context skill files.

    Limits policy:
        Zero limits are allowed (signifying a zero-tolerance budget where no lines/bytes are permitted).
        Negative limits are strictly rejected.
        Measurements must be non-negative integers; boolean types are excluded.
    """

    max_lines: int = 300
    max_bytes: int = 20480

    def __post_init__(self) -> None:
        for name, val in (("max_lines", self.max_lines), ("max_bytes", self.max_bytes)):
            if not isinstance(val, int) or isinstance(val, bool):
                raise TypeError(f"{name} must be an integer, got {type(val).__name__}")
            if val < 0:
                raise ValueError(f"{name} must be non-negative, got {val}")

    def is_within_budget(self, line_count: int, byte_count: int) -> bool:
        """Evaluate if the given line and byte measurements are within budget."""
        for name, val in (("line_count", line_count), ("byte_count", byte_count)):
            if not isinstance(val, int) or isinstance(val, bool):
                raise TypeError(f"{name} must be an integer, got {type(val).__name__}")
            if val < 0:
                raise ValueError(f"{name} must be non-negative, got {val}")
        return line_count <= self.max_lines and byte_count <= self.max_bytes


CANONICAL_SKILL_BUDGET_POLICY = SkillBudgetPolicy()
MAX_SKILL_LINES: int = CANONICAL_SKILL_BUDGET_POLICY.max_lines
MAX_SKILL_BYTES: int = CANONICAL_SKILL_BUDGET_POLICY.max_bytes
