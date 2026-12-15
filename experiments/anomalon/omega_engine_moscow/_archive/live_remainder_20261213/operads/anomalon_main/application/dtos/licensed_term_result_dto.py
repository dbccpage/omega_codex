from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple


@dataclass(frozen=True, slots=True)
class LicensedTermResultDTO:
    agent_id: str
    term_expr: str
    is_authorized: bool
    normalized_digest: str
