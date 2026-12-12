from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple


@dataclass(frozen=True, slots=True)
class VerifyCatalogResultDTO:
    catalog_id: str
    is_valid: bool
    total_operations_verified: int
    errors: Tuple[str, ...] = ()
