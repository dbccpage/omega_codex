from __future__ import annotations

"""Lossless CommonMark-aware parser with byte-exact spans and fenced declarations."""
import hashlib
import re
from dataclasses import dataclass, field
from typing import List
import yaml
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ...application.ports.skill_document_parser_port import SkillDocumentParserPort
from ...domain.entities.composition_v3 import CompositionV3
from ...domain.entities.operation_v3 import OperationV3, PortSpecV3
from ...domain.entities.skill_document_v3 import DocumentLeafNode, SkillDocumentV3
from ...domain.errors.domain_errors import DomainInvariantError, OeopDomainError
from ...domain.value_objects.authority import AuthorityEffect
from ...domain.value_objects.byte_span import SourceByteSpan
from ...domain.value_objects.content_digest import ContentDigest
from ...domain.value_objects.identifier import (
    ColourId,
    DocumentId,
    OperandId,
    OperationId,
    SchemaRef,
    SkillId,
)
from ...domain.value_objects.lifecycle_facets import (
    AdmissionFacet,
    DeclarationFacet,
    ExecutorBindingFacet,
    SchemaBindingFacet,
    SkillLifecycleV3,
    ValidationFacet,
)
from ...domain.value_objects.operands import InstructionOperand
from ..capability_catalog_compiler import CatalogCompileRefusal, _frontmatter
from .markdown_parser_adapter_support import _LINE_PATTERN
from .markdown_parser_adapter_support import _FENCE_OPENER
from .markdown_parser_adapter_support import _DECLARATION_INFOS
from .markdown_parser_adapter_support import _LIST_MARKER
from .markdown_parser_adapter_support import _BLOCK_TAGS
from .markdown_parser_adapter_support import _HTML_BLOCK_TAG
from .markdown_parser_adapter_support import _HTML_RAW_START
from .markdown_parser_adapter_support import _HTML_RAW_END
from .markdown_parser_adapter_support import _ATTR_NAME
from .markdown_parser_adapter_support import _ATTR_VALUE
from .markdown_parser_adapter_support import _HTML_COMPLETE_TAG
from .markdown_parser_adapter_support import _string_list
from .markdown_parser_adapter_support import _indent
from .markdown_parser_adapter_support import _deindent
from .markdown_parser_adapter_support import _quote_prefix
from .markdown_parser_adapter_support import _thematic
from .markdown_parser_adapter_support import _list_prefix
from .markdown_parser_adapter_support import _html_rule
from .markdown_parser_adapter_support import _fence_opener
from .markdown_parser_adapter_support import _interrupts_paragraph
from ._open_fence import _OpenFence
from .markdown_parser_adapter_support import _fenced_blocks
from ._unique_declaration_loader import _UniqueDeclarationLoader
from .lossless_markdown_parser_adapter import LosslessMarkdownParserAdapter
