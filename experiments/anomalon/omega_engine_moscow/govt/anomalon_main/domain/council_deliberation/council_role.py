from __future__ import annotations

from enum import Enum


class CouncilRole(str, Enum):
    """Authority roles in council governance."""

    CHAIR = "CHAIR"
    SCRIBE = "SCRIBE"
    PROCURATOR = "PROCURATOR"
    BLACKROD = "BLACKROD"
    MEMBER = "MEMBER"
