from __future__ import annotations

from dataclasses import dataclass
from typing import Optional, Tuple
from ..value_objects.byte_span import SourceByteSpan
from ..value_objects.content_digest import ContentDigest
from ..value_objects.identifier import DocumentId, OperationId, SkillId
from ..value_objects.operands import InstructionOperand, ResidualPackageSpan
from .composition_v3 import CompositionV3
from .operation_v3 import OperationV3


@dataclass(frozen=True, slots=True)
class DocumentLeafNode:
    kind: str
    span: SourceByteSpan
    content: str
    info_string: str = ""
