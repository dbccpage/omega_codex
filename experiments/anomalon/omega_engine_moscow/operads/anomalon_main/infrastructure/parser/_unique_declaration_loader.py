from __future__ import annotations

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
from .markdown_parser_adapter_support import (
    _ATTR_NAME,
    _ATTR_VALUE,
    _BLOCK_TAGS,
    _DECLARATION_INFOS,
    _FENCE_OPENER,
    _HTML_BLOCK_TAG,
    _HTML_COMPLETE_TAG,
    _HTML_RAW_END,
    _HTML_RAW_START,
    _LINE_PATTERN,
    _LIST_MARKER,
    _deindent,
    _fence_opener,
    _fenced_blocks,
    _html_rule,
    _indent,
    _interrupts_paragraph,
    _list_prefix,
    _quote_prefix,
    _string_list,
    _thematic,
)


class _UniqueDeclarationLoader(yaml.SafeLoader):
    """Reject repeated source keys without changing defined YAML merge precedence."""

    _merge_key = object()

    def __init__(self, stream):
        super().__init__(stream)
        self._checked_mappings: set[int] = set()

    def flatten_mapping(self, node):
        if id(node) not in self._checked_mappings:
            keys = set()
            for key_node, _ in node.value:
                if key_node.tag == "tag:yaml.org,2002:merge":
                    key = self._merge_key
                elif key_node.tag == "tag:yaml.org,2002:value":
                    key = key_node.value
                else:
                    key = self.construct_object(key_node)
                if key in keys:
                    raise yaml.constructor.ConstructorError(
                        "while constructing a declaration mapping",
                        node.start_mark,
                        f"duplicate source key {key_node.value!r}",
                        key_node.start_mark,
                    )
                keys.add(key)
            self._checked_mappings.add(id(node))
        super().flatten_mapping(node)
