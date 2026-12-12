from __future__ import annotations

from abc import ABC
from dataclasses import dataclass
from datetime import datetime, timezone
from enum import Enum
from typing import Any, Dict, Tuple
from ..value_objects.authority import AuthorityEffect
from ..value_objects.content_digest import ContentDigest
from ..value_objects.identifier import (
    CausationId,
    CorrelationId,
    DocumentId,
    EstateRef,
    OperationId,
    SkillId,
)


def _event_value(value: Any) -> Any:
    """Encode the existing event values without losing ordered collections."""
    if isinstance(value, Enum):
        return _event_value(value.value)
    if isinstance(value, (tuple, list)):
        return [_event_value(item) for item in value]
    if isinstance(value, dict):
        if any((not isinstance(key, str) for key in value)):
            raise TypeError("Event payload object keys must be strings")
        return {key: _event_value(item) for key, item in value.items()}
    if isinstance(
        value,
        (ContentDigest, CausationId, CorrelationId, DocumentId, EstateRef, OperationId, SkillId),
    ):
        return str(value)
    if value is None or isinstance(value, (str, int, float, bool)):
        return value
    raise TypeError(f"Unsupported event payload value: {type(value).__name__}")
