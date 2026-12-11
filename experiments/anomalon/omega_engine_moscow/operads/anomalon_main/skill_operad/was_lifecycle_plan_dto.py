from __future__ import annotations

from typing import List, Literal, Optional
from pydantic import BaseModel, ConfigDict, Field, model_validator
from .wasdto import WASDTO


class WASLifecyclePlanDTO(WASDTO):
    model_config = ConfigDict(extra="ignore", populate_by_name=True)
    schema_uri: str = Field(alias="schema", default="anomalon.agent-system.a01.lifecycle-plan.v1")
    proposal_only: Optional[bool] = None
    admitted: Optional[bool] = None
    planned_states: List[str] = Field(
        default_factory=lambda: [
            "Draft",
            "Canary",
            "Active",
            "Deprecated",
            "Quarantined",
            "Retired",
        ]
    )
    automatic_discovery_rule: str = "Active plus explicitly allowlisted Canary only"
    current_automatic_discovery_allowlist: List[str] = Field(default_factory=lambda: ["Active"])
