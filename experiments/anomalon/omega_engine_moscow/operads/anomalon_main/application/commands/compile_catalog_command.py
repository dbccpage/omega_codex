from __future__ import annotations

from dataclasses import dataclass
from typing import Optional
from ...domain.value_objects.identifier import CausationId, CorrelationId, EstateRef, IdempotencyKey


@dataclass(frozen=True, slots=True)
class CompileCatalogCommand:
    estate_ref: EstateRef
    correlation_id: CorrelationId
    causation_id: CausationId
    idempotency_key: Optional[IdempotencyKey] = None
    expected_version: Optional[int] = None
    allow_empty_estate: bool = False

    def __post_init__(self) -> None:
        if type(self.allow_empty_estate) is not bool:
            raise TypeError(
                f"allow_empty_estate must be an exact bool, got {type(self.allow_empty_estate).__name__}"
            )
