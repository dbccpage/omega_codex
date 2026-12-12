from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Sequence


@dataclass(frozen=True, slots=True)
class MinedSkillProposal:
    """A candidate skill mined from agent execution traces or work products."""

    skill_id: str
    title: str
    lead_council: str
    scope: str
    origin_agent_role: str
    confidence: str
    source_artifacts: Sequence[str]
    suggested_checks: Sequence[str]
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        object.__setattr__(self, "source_artifacts", tuple(self.source_artifacts))
        object.__setattr__(self, "suggested_checks", tuple(self.suggested_checks))

    def to_dict(self) -> dict[str, Any]:
        return {
            "skill_id": self.skill_id,
            "title": self.title,
            "lead_council": self.lead_council,
            "scope": self.scope,
            "origin_agent_role": self.origin_agent_role,
            "confidence": self.confidence,
            "source_artifacts": list(self.source_artifacts),
            "suggested_checks": list(self.suggested_checks),
            "authority_effect": self.authority_effect,
        }
