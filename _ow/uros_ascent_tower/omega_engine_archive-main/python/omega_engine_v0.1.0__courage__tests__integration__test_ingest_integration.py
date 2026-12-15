"""Integration tests for anomalon_kernel.courage.application.ingest.

Tests the internal parsing, chunking, classification, and HTML-stripping
functions against real temporary files on disk.
"""

from __future__ import annotations

import pytest
from pathlib import Path

from anomalon_kernel.courage.application.ingest import (
    _parse_raw_file,
    _chunk_content,
    _classify_domain,
    _strip_html,
)


@pytest.mark.integration
class TestIngestIntegration:
    """End-to-end tests for the ingest pipeline internals."""

    # -- _parse_raw_file -------------------------------------------------

    def test_ingest_text_file_parsing(self, tmp_path: Path) -> None:
        """A plain .txt file is read and tagged with format 'txt'."""
        p = tmp_path / "notes.txt"
        p.write_text("Hello world", encoding="utf-8")

        content, fmt = _parse_raw_file(p)

        assert content == "Hello world"
        assert fmt == "txt"

    def test_ingest_html_file_parsing(self, tmp_path: Path) -> None:
        """HTML is stripped of tags and <script> content is removed."""
        p = tmp_path / "page.html"
        p.write_text(
            "<html><body><p>Hello</p><script>evil()</script></body></html>",
            encoding="utf-8",
        )

        content, fmt = _parse_raw_file(p)

        assert content is not None
        assert "Hello" in content
        assert "evil" not in content
        assert fmt == "html"

    def test_ingest_markdown_file_parsing(self, tmp_path: Path) -> None:
        """A .md file is parsed and returned with format 'md'."""
        p = tmp_path / "readme.md"
        p.write_text("# Title\n\nParagraph content.", encoding="utf-8")

        content, fmt = _parse_raw_file(p)

        assert content is not None
        assert "Title" in content
        assert fmt == "md"

    def test_ingest_unsupported_extension(self, tmp_path: Path) -> None:
        """An unsupported extension yields None content and a descriptive format tag."""
        p = tmp_path / "data.xyz"
        p.write_text("data", encoding="utf-8")

        content, fmt = _parse_raw_file(p)

        assert content is None
        assert "unsupported_extension" in fmt

    def test_ingest_empty_file(self, tmp_path: Path) -> None:
        """An empty file yields None content."""
        p = tmp_path / "blank.txt"
        p.write_text("", encoding="utf-8")

        content, fmt = _parse_raw_file(p)

        assert content is None

    # -- _chunk_content --------------------------------------------------

    def test_ingest_chunking_short_text(self) -> None:
        """Text shorter than max_chars is returned as a single chunk."""
        text = "Short paragraph."
        chunks = _chunk_content(text, max_chars=500)

        assert len(chunks) == 1
        assert chunks[0] == text

    def test_ingest_chunking_large_file(self) -> None:
        """Long text is split into multiple chunks respecting the size limit."""
        text = "\n\n".join([f"Paragraph {i}. " * 50 for i in range(20)])
        chunks = _chunk_content(text, max_chars=500)

        assert len(chunks) > 1
        for chunk in chunks:
            # Each chunk should be at or near the limit
            assert len(chunk) <= 600  # allow small overflow from sentence boundaries

    def test_ingest_chunking_preserves_content(self) -> None:
        """Chunking does not drop any paragraph content."""
        paragraphs = [f"Paragraph {i} content." for i in range(10)]
        text = "\n\n".join(paragraphs)
        chunks = _chunk_content(text, max_chars=100)
        joined = " ".join(chunks)

        for para in paragraphs:
            assert para in joined

    # -- _classify_domain ------------------------------------------------

    def test_ingest_domain_classification_quantum(self, tmp_path: Path) -> None:
        """A file with 'quantum' in the name is classified under physics.quantum_mechanics."""
        raw_dir = tmp_path / "raw"
        raw_dir.mkdir()
        qm_file = raw_dir / "qm_basics.md"
        qm_file.write_text("quantum content", encoding="utf-8")

        domain = _classify_domain(qm_file, raw_dir, "quantum content")

        assert domain == "physics.quantum_mechanics"

    def test_ingest_domain_classification_python(self, tmp_path: Path) -> None:
        """A file under a 'python/' subdirectory is classified under programming.python."""
        raw_dir = tmp_path / "raw"
        py_dir = raw_dir / "python"
        py_dir.mkdir(parents=True)
        py_file = py_dir / "tutorial.md"
        py_file.write_text("python tutorial", encoding="utf-8")

        domain = _classify_domain(py_file, raw_dir, "python tutorial")

        assert domain == "programming.python"

    def test_ingest_domain_classification_general(self, tmp_path: Path) -> None:
        """A file with no domain-specific keywords is classified as 'general'."""
        raw_dir = tmp_path / "raw"
        raw_dir.mkdir()
        generic_file = raw_dir / "notes.md"
        generic_file.write_text("some notes", encoding="utf-8")

        domain = _classify_domain(generic_file, raw_dir, "some notes")

        assert domain == "general"

    # -- _strip_html -----------------------------------------------------

    def test_strip_html_removes_tags(self) -> None:
        """HTML tags are stripped, leaving only text content."""
        result = _strip_html("<p>Hello <b>world</b></p>")
        assert "Hello" in result
        assert "world" in result
        assert "<" not in result

    def test_strip_html_removes_script(self) -> None:
        """<script> blocks are excluded from the extracted text."""
        result = _strip_html(
            "<div>Visible</div><script>var x = 1;</script><p>Also visible</p>"
        )
        assert "Visible" in result
        assert "Also visible" in result
        assert "var x" not in result
