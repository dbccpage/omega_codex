"""Unit tests for PaperHeader schema, parser, and normalizer.

Canonical Locus: coda_atlas/_kits/test_paper_header_schema.py
AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

import pytest
from pydantic import ValidationError

from omega_engine_atlas.coda_atlas._kits.paper_header_schema import (
    PaperHeader,
    extract_header_block,
    normalize_paper_markdown,
    parse_paper_header,
    render_latex_header,
    render_markdown_header,
)


def test_valid_paper_header_model() -> None:
    header = PaperHeader(
        title="Projection Obstruction for Factorized States",
        subtitle="Nonlinear Dynamics and Defect Bounds",
        author="Jeremy H. Carroll",
        date="2026-10-11",
        version="6.9.14",
        license="Creative Commons Attribution 4.0 International (CC-BY-4.0)",
    )
    assert header.title == "Projection Obstruction for Factorized States"
    assert header.subtitle == "Nonlinear Dynamics and Defect Bounds"
    assert header.author == "Jeremy H. Carroll"
    assert header.date == "2026-10-11"
    assert header.version == "6.9.14"
    assert header.license == "Creative Commons Attribution 4.0 International (CC-BY-4.0)"


def test_paper_header_optional_subtitle() -> None:
    header = PaperHeader(
        title="Minimal Paper Title",
        subtitle=None,
        date="2026-10-11",
        version="1.0.0",
        license="CC-BY-4.0",
    )
    assert header.subtitle is None
    md = render_markdown_header(header)
    assert "###" not in md
    assert "# Minimal Paper Title" in md


def test_paper_header_extra_forbid() -> None:
    """Extra fields must be strictly forbidden."""
    with pytest.raises(ValidationError):
        PaperHeader(
            title="Title",
            subtitle="Subtitle",
            date="2026-10-11",
            version="1.0.0",
            license="CC-BY-4.0",
            status="draft",  # Forbidden extra field
        )

    with pytest.raises(ValidationError):
        PaperHeader(
            title="Title",
            date="2026-10-11",
            version="1.0.0",
            license="CC-BY-4.0",
            authority_effect="None",  # Forbidden extra field
        )


def test_paper_header_date_and_version_patterns() -> None:
    with pytest.raises(ValidationError):
        PaperHeader(
            title="Title",
            date="10-11-2026",  # Not YYYY-MM-DD
            version="1.0.0",
            license="CC-BY-4.0",
        )

    with pytest.raises(ValidationError):
        PaperHeader(
            title="Title",
            date="2026-10-11",
            version="v1",  # Not semver X.Y.Z
            license="CC-BY-4.0",
        )


def test_render_markdown_and_latex_centered() -> None:
    header = PaperHeader(
        title="Title",
        subtitle="Subtitle",
        author="Jeremy H. Carroll",
        date="2026-10-11",
        version="1.0.0",
        license="CC-BY-4.0",
    )
    md = render_markdown_header(header)
    assert md.startswith('<div align="center">')
    assert md.endswith("</div>")
    assert "---" not in md
    assert "License" not in md
    assert md.splitlines() == [
        '<div align="center"># Title</div>',
        '<div align="center">Subtitle</div>',
        '<div align="center">Jeremy H. Carroll</div>',
        '<div align="center">2026-10-11</div>',
        '<div align="center">Version 1.0.0</div>',
    ]

    tex = render_latex_header(header)
    assert tex.startswith("\\begin{center}")
    assert "\\end{center}" in tex
    assert "\\maketitle" not in tex
    assert "\\hrule" not in tex
    assert "CC-BY-4.0" not in tex
    assert tex.index("Subtitle") < tex.index("Jeremy H. Carroll")


def test_parse_centered_markdown_roundtrip() -> None:
    original = PaperHeader(
        title="Test Title",
        subtitle="Test Subtitle",
        author="Jeremy H. Carroll",
        date="2026-10-11",
        version="2.0.0",
        license="Creative Commons Attribution 4.0 International",
    )
    rendered_md = render_markdown_header(original)
    full_doc = f"{rendered_md}\n\n## Abstract\n\nThis is the abstract."

    parsed_header, remaining_body = parse_paper_header(full_doc, strict=True)
    assert parsed_header.title == original.title
    assert parsed_header.subtitle == original.subtitle
    assert parsed_header.author == original.author
    assert parsed_header.date == original.date
    assert parsed_header.version == original.version
    assert parsed_header.license is None
    assert remaining_body.startswith("## Abstract")


def test_parse_legacy_markdown_headers_and_rejection_of_extras() -> None:
    legacy_po000 = """# Projection Obstruction for Factorized States

*Subtitle:* Nonlinear Dynamics, Conditional ℓ¹ Diagnostics, and Exact Short-Time Defect Bounds

*Author:* Jeremy H. Carroll

*Date:* 2026-10-11

*License:* Creative Commons Attribution 4.0 International (CC-BY-4.0)

*Status:* Pre-Print (v6.9.14, author-review draft)

---

## Abstract
Some abstract.
"""
    with pytest.raises(ValueError, match="four centered lines"):
        parse_paper_header(legacy_po000, strict=True)

    # Non-strict mode extracts valid fields and extracts version from status
    header, body = parse_paper_header(legacy_po000, strict=False)
    assert header.title == "Projection Obstruction for Factorized States"
    assert "Nonlinear Dynamics" in header.subtitle
    assert header.author == "Jeremy H. Carroll"
    assert header.date == "2026-10-11"
    assert header.version == "6.9.14"
    assert "CC-BY-4.0" in header.license
    assert body.startswith("## Abstract")


def test_normalize_paper_markdown() -> None:
    legacy_doc = """# The Witnessed Difference Programme

## Finite obstruction and observation

**Author:** Jeremy H. Carroll

**Date:** 2026-10-11

**Version:** 2.4.1

**License:** Creative Commons Attribution 4.0 International

---

## Abstract
Abstract text here.
"""
    normalized = normalize_paper_markdown(legacy_doc, strict=False)
    assert normalized.splitlines()[:6] == [
        '<div align="center"># The Witnessed Difference Programme</div>',
        '<div align="center">Finite obstruction and observation</div>',
        '<div align="center">Jeremy H. Carroll</div>',
        '<div align="center">2026-10-11</div>',
        '<div align="center">Version 2.4.1</div>',
        "",
    ]
    assert "## Abstract" in normalized
    # Re-parsing normalized output strictly must succeed
    h2, _ = parse_paper_header(normalized, strict=True)
    assert h2.version == "2.4.1"
    assert h2.license is None


def test_foc_trio_opens_with_four_centered_lines() -> None:
    root = Path(__file__).resolve().parents[1] / "F004_papers" / "001_finite_obstruction_calculus"
    packages = (
        "000_genesis_19l57g1",
        "000_pre_genesis_to_mssn",
        "001_sn_mssn",
    )
    for package in packages:
        text = (root / package / "paper.md").read_text(encoding="utf-8")
        header, body = parse_paper_header(text, strict=True)
        assert header.subtitle is None
        assert text.startswith(render_markdown_header(header) + "\n\n## Abstract\n")
        assert body.startswith("## Abstract")
