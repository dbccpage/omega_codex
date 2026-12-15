from __future__ import annotations

"""SkillDocumentV3 Aggregate Root."""
from dataclasses import dataclass
from typing import Optional, Tuple
from ..value_objects.byte_span import SourceByteSpan
from ..value_objects.content_digest import ContentDigest
from ..value_objects.identifier import DocumentId, OperationId, SkillId
from ..value_objects.operands import InstructionOperand, ResidualPackageSpan
from .composition_v3 import CompositionV3
from .operation_v3 import OperationV3
from .document_leaf_node import DocumentLeafNode
from .skill_document_v3_skill_document_v3 import (
    DocumentRevisionKey,
    SkillDocumentV3,
)

__all__ = [
    "DocumentLeafNode",
    "DocumentRevisionKey",
    "SkillDocumentV3",
]
