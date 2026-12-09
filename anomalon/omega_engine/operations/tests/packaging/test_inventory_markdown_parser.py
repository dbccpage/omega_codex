# -*- coding: utf-8 -*-
"""Tests for inventory Markdown parser and block partitioning.

Clean Architecture Layer: Operations Tests (anomalon/omega_engine/operations/tests/packaging/)
AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from anomalon.omega_engine.operations.use_cases.packaging.inventory.markdown_parser import (
    _codex_instructions,
    _syntax_kind,
    markdown_blocks,
    narrow_claude_md,
)


def test_narrow_claude_md_normalizes_endings_and_bom() -> None:
    """narrow_claude_md strips UTF-8 BOM, normalizes CRLF, and ensures trailing newline."""
    raw_with_bom = b"\xef\xbb\xbf# Title\r\nSome instructions"
    normalized = narrow_claude_md(raw_with_bom)
    assert not normalized.startswith(b"\xef\xbb\xbf")
    assert normalized.endswith(b"\n")
    assert b"\r\n" not in normalized
    assert normalized == b"# Title\nSome instructions\n"


def test_narrow_claude_md_rejects_invalid_utf8() -> None:
    """narrow_claude_md raises ValueError on non-UTF-8 bytes."""
    with pytest.raises(ValueError, match="CLAUDE.md must be valid UTF-8"):
        narrow_claude_md(b"\xff\xfe\x00\x00")


def test_syntax_kind_identifies_markdown_elements() -> None:
    """_syntax_kind correctly classifies distinct Markdown line structures."""
    lines = [
        "```python",
        "## Section Header",
        "- List item",
        "> Blockquote text",
        "---",
        "| Header 1 | Header 2 |",
        "| --- | --- |",
        "Regular paragraph line",
    ]
    assert _syntax_kind(lines, 0) == "fenced_code"
    assert _syntax_kind(lines, 1) == "header"
    assert _syntax_kind(lines, 2) == "list_item"
    assert _syntax_kind(lines, 3) == "blockquote"
    assert _syntax_kind(lines, 4) == "thematic_break"
    assert _syntax_kind(lines, 5) == "table"
    assert _syntax_kind(lines, 7) is None


def test_markdown_blocks_partitions_document() -> None:
    """markdown_blocks extracts blocks with lines, sha256, and kind."""
    doc = """---
name: doc-frontmatter
---

# Title

Paragraph line 1.
Paragraph line 2.

```bash
echo hello
```

> A quote block
> second quote line
"""
    blocks, covered = markdown_blocks(doc, source_line=1)
    kinds = [b["kind"] for b in blocks]
    assert kinds == ["frontmatter", "header", "paragraph", "fenced_code", "blockquote"]

    # Verify line numbers are tracked
    assert blocks[0]["source_line"] == 1
    assert blocks[0]["end_line"] == 3
    assert blocks[1]["source_line"] == 5
    assert len(covered) > 0


def test_codex_instructions_extracts_toml_instructions() -> None:
    """_codex_instructions extracts developer_instructions string and line offset."""
    toml_data = b"""developer_instructions = '''
Line 1 of instructions
Line 2 of instructions
'''

[profile]
name = "test"
"""
    result = _codex_instructions(toml_data)
    assert result is not None
    instructions, line_num = result
    assert "Line 1 of instructions" in instructions
    assert line_num > 1


def test_codex_instructions_handles_invalid_toml() -> None:
    """_codex_instructions returns None on invalid TOML or missing field."""
    assert _codex_instructions(b"not a valid toml [") is None
    assert _codex_instructions(b'[section]\nfoo = "bar"\n') is None
