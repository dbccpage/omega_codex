from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime
from typing import Dict, Tuple
from ..value_objects.content_digest import ContentDigest
from ..value_objects.identifier import EstateRef, OperationId, SkillId
from .operation_v3 import OperationV3
from .skill_document_v3 import SkillDocumentV3


@dataclass(frozen=True, slots=True)
class CapabilitySliceV3:
    slice_id: str
    name: str
    operation_ids: Tuple[OperationId, ...]
    description: str = ""
