from __future__ import annotations

from typing import List, Literal, Optional
from pydantic import BaseModel, ConfigDict, Field, model_validator
from .wasdto import WASDTO
from .was_provider_spec import WASProviderSpec


class WASProviderObservationDTO(WASDTO):
    schema_uri: Literal["anomalon.agent-system.a01.provider-observation.v1"] = Field(
        alias="schema", default="anomalon.agent-system.a01.provider-observation.v1"
    )
    proposal_only: Literal[False] = False
    admitted: Literal[True] = True
    support_scale: List[str] = Field(
        default_factory=lambda: ["Enforced", "ExternallyEnforced", "AdvisoryOnly", "Unsupported"]
    )
    providers: List[WASProviderSpec] = Field(default_factory=list)
