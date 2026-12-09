"""Deterministic Markdown parsing, syntax classification, and block partitioning."""

from __future__ import annotations

import hashlib
import re
from typing import Any

import tomllib

from anomalon.omega_engine.operations.domain.packaging.inventory_models import (
    AUTHORITY_REVIEW_CANDIDATE_RE,
    FENCE_RE,
    HEADING_RE,
    LIST_RE,
    QUOTE_RE,
    TABLE_DELIMITER_RE,
    THEMATIC_RE,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.git_utils import (
    _canonical_text_bytes,
)


def narrow_claude_md(data: bytes) -> bytes:
    """Return the canonical root CLAUDE.md bytes with normalized line endings."""
    try:
        raw_text = data.decode("utf-8-sig")
    except UnicodeDecodeError as error:
        raise ValueError("CLAUDE.md must be valid UTF-8") from error
    text = _canonical_text_bytes(raw_text.encode("utf-8")).decode("utf-8")
    return (text if text.endswith("\n") else text + "\n").encode("utf-8")


def _syntax_kind(lines: list[str], index: int) -> str | None:
    line = lines[index]
    if FENCE_RE.match(line):
        return "fenced_code"
    if HEADING_RE.match(line):
        return "header"
    if LIST_RE.match(line):
        return "list_item"
    if QUOTE_RE.match(line):
        return "blockquote"
    if THEMATIC_RE.match(line):
        return "thematic_break"
    if (
        index + 1 < len(lines)
        and "|" in line
        and TABLE_DELIMITER_RE.match(lines[index + 1])
    ):
        return "table"
    return None


def _closing_delimiter(lines: list[str], index: int) -> int | None:
    return next(
        (
            candidate
            for candidate in range(index + 1, len(lines))
            if lines[candidate].strip() == "---"
        ),
        None,
    )


def _fenced_end(lines: list[str], index: int) -> int:
    marker = FENCE_RE.match(lines[index]).group(1)  # type: ignore[union-attr]
    marker_char = marker[0]
    marker_len = len(marker)
    closing_re = re.compile(rf"^\s{{0,3}}{re.escape(marker_char)}{{{marker_len},}}\s*$")
    end = index + 1
    while end < len(lines) and not closing_re.match(lines[end]):
        end += 1
    return min(end, len(lines) - 1)


def _plain_run_end(lines: list[str], index: int) -> int:
    end = index + 1
    while end < len(lines) and lines[end].strip():
        if _syntax_kind(lines, end) is not None:
            break
        end += 1
    return end - 1


def _blockquote_end(lines: list[str], index: int) -> int:
    end = index
    while end + 1 < len(lines) and QUOTE_RE.match(lines[end + 1]):
        end += 1
    return end


def _table_end(lines: list[str], index: int) -> int:
    end = index + 1
    while end + 1 < len(lines) and lines[end + 1].strip() and "|" in lines[end + 1]:
        end += 1
    return end


def _block_span(lines: list[str], index: int, kind: str | None) -> tuple[str, int]:
    if index == 0 and lines[index].strip() == "---":
        closing = _closing_delimiter(lines, index)
        if closing is not None:
            return "frontmatter", closing
    if kind == "fenced_code":
        return kind, _fenced_end(lines, index)
    if kind == "list_item":
        return kind, _plain_run_end(lines, index)
    if kind == "blockquote":
        return kind, _blockquote_end(lines, index)
    if kind == "table":
        return kind, _table_end(lines, index)
    if kind in {"header", "thematic_break", "frontmatter"}:
        return kind, index
    return "paragraph", _plain_run_end(lines, index)


def _append_markdown_block(
    blocks: list[dict[str, Any]],
    covered: set[int],
    lines: list[str],
    start: int,
    end: int,
    kind: str,
    source_line: int,
) -> None:
    block_text = "\n".join(lines[start : end + 1])
    for line_number in range(start, end + 1):
        if lines[line_number].strip():
            covered.add(source_line + line_number)
    blocks.append(
        {
            "kind": kind,
            "source_line": source_line + start,
            "end_line": source_line + end,
            "sha256": hashlib.sha256(block_text.encode("utf-8")).hexdigest(),
            "semantic_bytes": len(block_text.encode("utf-8")),
            "heuristic_review_candidate": bool(
                AUTHORITY_REVIEW_CANDIDATE_RE.search(block_text)
            ),
        }
    )


def markdown_blocks(
    text: str, source_line: int = 1
) -> tuple[list[dict[str, Any]], set[int]]:
    """Partition every nonblank Markdown line into deterministic rule blocks."""
    lines = text.splitlines()
    blocks: list[dict[str, Any]] = []
    covered: set[int] = set()
    index = 0
    while index < len(lines):
        if not lines[index].strip():
            index += 1
            continue
        kind, end = _block_span(lines, index, _syntax_kind(lines, index))
        _append_markdown_block(blocks, covered, lines, index, end, kind, source_line)
        index = end + 1
    return blocks, covered


def _codex_instructions(data: bytes) -> tuple[str, int] | None:
    try:
        text = data.decode("utf-8-sig")
        parsed = tomllib.loads(text)
    except (UnicodeDecodeError, tomllib.TOMLDecodeError):
        return None
    instructions = parsed.get("developer_instructions")
    if not isinstance(instructions, str):
        return None
    marker = re.search(r"(?m)^developer_instructions\s*=\s*(?:'''|\"\"\")", text)
    if marker is None:
        return instructions, 1
    base_line = text[: marker.end()].count("\n") + 1
    if text.startswith("\r\n", marker.end()) or text.startswith("\n", marker.end()):
        base_line += 1
    return instructions, base_line
