"""Integration tests for anomalon_kernel.courage.application.normalize.

Tests the internal ``_normalize_file`` function end-to-end against real
temporary files on disk — no mocking of I/O.
"""

from __future__ import annotations

import pytest
from pathlib import Path

from anomalon_kernel.courage.application.normalize import _normalize_file


@pytest.mark.integration
class TestNormalizeIntegration:
    """End-to-end tests for the normalizer pipeline."""

    def test_normalize_json_file_end_to_end(self, tmp_path: Path) -> None:
        """A valid JSON file is converted to headed markdown with YAML front-matter."""
        p = tmp_path / "data.json"
        p.write_text(
            '{"title": "Test Doc", "content": "Hello world"}',
            encoding="utf-8",
        )

        md, fmt = _normalize_file(p, verbose=False)

        assert md is not None
        assert "---" in md
        assert "Test Doc" in md
        assert fmt == "valid_json"

    def test_normalize_markdown_end_to_end(self, tmp_path: Path) -> None:
        """A markdown file with a heading gets a YAML front-matter header."""
        p = tmp_path / "doc.md"
        p.write_text("# My Document\n\nSome content here.", encoding="utf-8")

        md, fmt = _normalize_file(p, verbose=False)

        assert md is not None
        assert "---" in md
        assert "My Document" in md
        assert fmt == "clean_markdown"

    def test_normalize_broken_json_recovery(self, tmp_path: Path) -> None:
        """Broken JSON with trailing commas is repaired and normalised."""
        p = tmp_path / "broken.json"
        p.write_text('{"a": 1, "b": 2,}', encoding="utf-8")

        md, fmt = _normalize_file(p, verbose=False)

        assert md is not None
        assert fmt == "broken_json"

    def test_normalize_empty_file(self, tmp_path: Path) -> None:
        """An empty file yields None content and 'empty' format tag."""
        p = tmp_path / "empty.json"
        p.write_text("", encoding="utf-8")

        md, fmt = _normalize_file(p, verbose=False)

        assert md is None
        assert fmt == "empty"

    def test_normalize_multiple_formats(self, tmp_path: Path) -> None:
        """Several file types normalise correctly in sequence."""
        cases = [
            ("valid.json", '{"name": "Alpha"}', "valid_json"),
            ("heading.md", "# Heading\n\nBody text.", "clean_markdown"),
            ("nohead.txt", "Just some plain text.", "headless_markdown"),
            ("trailing.json", '{"x": [1, 2, 3,]}', "broken_json"),
        ]
        for filename, content, expected_fmt in cases:
            p = tmp_path / filename
            p.write_text(content, encoding="utf-8")

            md, fmt = _normalize_file(p, verbose=False)

            assert md is not None, f"Expected non-None markdown for {filename}"
            assert fmt == expected_fmt, f"Expected format {expected_fmt} for {filename}, got {fmt}"
            assert "---" in md, f"Expected YAML front-matter for {filename}"

    def test_normalize_json_array(self, tmp_path: Path) -> None:
        """A JSON array is normalised to markdown with items rendered."""
        p = tmp_path / "list.json"
        p.write_text('[{"name": "One"}, {"name": "Two"}]', encoding="utf-8")

        md, fmt = _normalize_file(p, verbose=False)

        assert md is not None
        assert fmt == "valid_json"
        assert "One" in md
        assert "Two" in md

    def test_normalize_headless_markdown(self, tmp_path: Path) -> None:
        """A markdown file without any heading gets a synthetic title from the filename."""
        p = tmp_path / "my_notes.md"
        p.write_text(
            "This document has no heading.\n\nJust paragraphs of text.",
            encoding="utf-8",
        )

        md, fmt = _normalize_file(p, verbose=False)

        assert md is not None
        assert fmt == "headless_markdown"
        assert "---" in md
        # Title derived from filename
        assert "My Notes" in md
