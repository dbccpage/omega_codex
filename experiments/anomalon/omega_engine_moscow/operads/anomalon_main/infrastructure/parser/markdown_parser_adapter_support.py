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

_LINE_PATTERN = re.compile("[^\\r\\n]*(?:\\r\\n|\\r|\\n|$)")
_FENCE_OPENER = re.compile("^( {0,3})(`{3,}|~{3,})(.*)$")
_DECLARATION_INFOS = {"oewas.operand.v3", "oewas.operation.v3", "oewas.composition.v3"}
_LIST_MARKER = re.compile("(?:[-+*]|[0-9]{1,9}[.)])(?=[ \\t\\r\\n]|$)")
_BLOCK_TAGS = "address article aside base basefont blockquote body caption center col colgroup dd details dialog dir div dl dt fieldset figcaption figure footer form frame frameset h1 h2 h3 h4 h5 h6 head header hr html iframe legend li link main menu menuitem nav noframes ol optgroup option p param search section summary table tbody td tfoot th thead title tr track ul"
_HTML_BLOCK_TAG = re.compile(
    "</?(?:" + "|".join(_BLOCK_TAGS.split()) + ")(?=[ \\t>]|/?>|$)", re.I | re.A
)
_HTML_RAW_START = re.compile("<(?:pre|script|style|textarea)(?=[ \\t>]|$)", re.I | re.A)
_HTML_RAW_END = re.compile("</(?:pre|script|style|textarea)>", re.I | re.A)
_ATTR_NAME = "[A-Za-z_:][A-Za-z0-9_.:-]*"
_ATTR_VALUE = "(?:[^ \\t\\r\\n\"'=<>`]+|'[^']*'|\"[^\"]*\")"
_HTML_COMPLETE_TAG = re.compile(
    "(?:<(?!(?:pre|script|style|textarea)(?=[ \\t/>]))[A-Za-z][A-Za-z0-9-]*(?:[ \\t]+"
    + _ATTR_NAME
    + "(?:[ \\t]*=[ \\t]*"
    + _ATTR_VALUE
    + ")?)*[ \\t]*/?>|</[A-Za-z][A-Za-z0-9-]*[ \\t]*>)[ \\t]*$",
    re.I | re.A,
)


def _string_list(data: dict, field_name: str) -> list[str]:
    """Keep omitted legacy fields, but never repair explicitly malformed contracts."""
    value = data.get(field_name, [])
    if type(value) is not list:
        raise ValueError(f"{field_name} must be a YAML list of strings")
    for index, item in enumerate(value):
        if type(item) is not str:
            raise ValueError(f"{field_name}[{index}] must be a string")
    return value


def _indent(line: str, column: int = 0) -> tuple[int, int]:
    index, end = (0, column)
    while index < len(line) and line[index] in " \t":
        end = end + 1 if line[index] == " " else (end // 4 + 1) * 4
        index += 1
    return (end - column, index)


def _deindent(line: str, spaces: int, column: int = 0) -> str:
    """Remove up to the opener's indentation, including partial four-column tabs."""
    index, end = (0, column)
    while index < len(line) and end < column + spaces and (line[index] in " \t"):
        end = end + 1 if line[index] == " " else (end // 4 + 1) * 4
        index += 1
    return " " * max(0, end - column - spaces) + line[index:]


def _quote_prefix(line: str, column: int):
    width, index = _indent(line, column)
    if width > 3 or line[index : index + 1] != ">":
        return None
    column += width + 1
    rest = line[index + 1 :]
    if rest.startswith((" ", "\t")):
        rest = _deindent(rest, 1, column)
        column += 1
    return (rest, column)


def _thematic(line: str, column: int = 0) -> bool:
    width, index = _indent(line, column)
    return width <= 3 and any(
        (
            re.fullmatch("(?:" + re.escape(c) + "[ \\t]*){3,}", line[index:].rstrip("\r\n"))
            for c in "-_*"
        )
    )


def _list_prefix(line: str, column: int, paragraph: bool):
    width, index = _indent(line, column)
    if width > 3 or _thematic(line, column):
        return None
    marker = _LIST_MARKER.match(line, index)
    if marker is None:
        return None
    rest = line[marker.end() :]
    if paragraph and (
        not rest.strip(" \t\r\n") or (marker.group()[0].isdigit() and marker.group()[:-1] != "1")
    ):
        return None
    marker_end = column + width + len(marker.group())
    padding, _ = _indent(rest, marker_end)
    padding = padding if 1 <= padding <= 4 and rest.strip(" \t\r\n") else 1
    return (
        _deindent(rest, padding, marker_end),
        marker_end + padding,
        width + len(marker.group()) + padding,
    )


def _html_rule(line: str, paragraph: bool, column: int = 0):
    width, index = _indent(line, column)
    if width > 3:
        return (False, None)
    text = line[index:].rstrip("\r\n")
    if _HTML_RAW_START.match(text):
        return (True, _HTML_RAW_END)
    for start, end in (("<!--", "-->"), ("<?", "?>"), ("<![CDATA[", "]]>")):
        if text.startswith(start):
            return (True, re.compile(re.escape(end)))
    if re.match("<![A-Za-z]", text):
        return (True, re.compile(">"))
    if _HTML_BLOCK_TAG.match(text) or (not paragraph and _HTML_COMPLETE_TAG.fullmatch(text)):
        return (True, None)
    return (False, None)


def _fence_opener(line: str, column: int = 0):
    width, index = _indent(line, column)
    if width > 3:
        return None
    match = _FENCE_OPENER.fullmatch(line[index:].rstrip("\r\n"))
    if match is None:
        return None
    _, marker, info = match.groups()
    return None if marker[0] == "`" and "`" in info else (width, marker, info.strip(" \t"))


def _interrupts_paragraph(line: str, column: int, *, exiting_item: bool = False) -> bool:
    width, index = _indent(line, column)
    tail = line[index:].rstrip("\r\n")
    return width <= 3 and bool(
        _fence_opener(line, column)
        or _quote_prefix(line, column)
        or _list_prefix(line, column, not exiting_item)
        or _thematic(line, column)
        or re.match("#{1,6}(?:[ \\t]|$)", tail)
        or re.fullmatch("(?:=+|-+)[ \\t]*", tail)
        or _html_rule(line, True, column)[0]
    )


def _fenced_blocks(text: str, start: int = 0):
    """Track only block context needed for fences, preserving physical source offsets."""
    from ._open_fence import _OpenFence

    containers: list[tuple[str, int]] = []
    fence = None
    leaf = ""
    html_end = None
    for physical in _LINE_PATTERN.finditer(text, start):
        if not physical.group():
            continue
        line, column, matched = (physical.group(), 0, 0)
        for kind, width in containers:
            if kind == "quote":
                prefix = _quote_prefix(line, column)
                if prefix is None:
                    break
                line, column = prefix
            else:
                indentation, _ = _indent(line, column)
                if line.strip(" \t\r\n") and indentation < width:
                    break
                consumed = min(width, indentation)
                line = _deindent(line, consumed, column)
                column += consumed
            matched += 1
        if matched < len(containers):
            if (
                leaf == "paragraph"
                and line.strip(" \t\r\n")
                and (
                    not _interrupts_paragraph(
                        line, column, exiting_item=containers[matched][0] == "list"
                    )
                )
            ):
                continue
            if fence is not None:
                yield fence.finish(physical.start(), False)
                fence = None
            containers = containers[:matched]
            leaf, html_end = ("", None)
        if fence is not None:
            width, index = _indent(line, column)
            tail = line[index:].rstrip("\r\n")
            if width <= 3 and re.fullmatch(
                re.escape(fence.marker[0]) + "{" + str(len(fence.marker)) + ",}[ \\t]*", tail
            ):
                yield fence.finish(physical.start() + len(physical.group().rstrip("\r\n")), True)
                fence, leaf = (None, "")
            else:
                fence.body.append(_deindent(line, fence.indentation, column))
            continue
        if leaf == "html":
            if html_end is None and (not line.strip(" \t\r\n")):
                leaf = ""
            else:
                if html_end is not None and html_end.search(line):
                    leaf, html_end = ("", None)
                continue
        if leaf == "indented":
            if not line.strip(" \t\r\n") or _indent(line, column)[0] >= 4:
                continue
            leaf = ""
        while True:
            quote = _quote_prefix(line, column)
            if quote is not None:
                containers.append(("quote", 0))
                line, column = quote
                leaf = ""
                continue
            item = _list_prefix(line, column, leaf == "paragraph")
            if item is not None:
                line, column, width = item
                containers.append(("list", width))
                leaf = ""
                continue
            break
        opening = _fence_opener(line, column)
        if opening is not None:
            fence = _OpenFence(physical.start(), *opening)
            leaf = "fence"
            continue
        is_html, html_end = _html_rule(line, leaf == "paragraph", column)
        if is_html:
            leaf = "html" if html_end is None or not html_end.search(line) else ""
            continue
        width, index = _indent(line, column)
        tail = line[index:].rstrip("\r\n")
        if not tail or (
            width <= 3
            and (
                _thematic(line, column)
                or re.match("#{1,6}(?:[ \\t]|$)", tail)
                or (leaf == "paragraph" and re.fullmatch("(?:=+|-+)[ \\t]*", tail))
                or re.match("\\[[^\\]]+\\]:[ \\t]*\\S", tail)
            )
        ):
            leaf = ""
        elif width >= 4 and leaf != "paragraph":
            leaf = "indented"
        else:
            leaf = "paragraph"
    if fence is not None:
        yield fence.finish(len(text), False)
