from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple


@dataclass(frozen=True, slots=True)
class ProjectionResultDTO:
    projection_id: str
    catalog_id: str
    target_format: str
    manifest_digest: str
    payload: str
