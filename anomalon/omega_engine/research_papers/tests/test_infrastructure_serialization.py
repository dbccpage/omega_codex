"""Tests for Serialization, Codecs, and Persistence."""

from pathlib import Path

from anomalon.omega_engine.research_papers.infrastructure.persistence.deposit_envelope_builder import (
    DepositEnvelopeBuilder,
)
from anomalon.omega_engine.research_papers.infrastructure.persistence.merkle_tape import (
    MerkleTapeStorage,
)
from anomalon.omega_engine.research_papers.infrastructure.serialization.canonical_json import (
    CanonicalJsonCodec,
)
from anomalon.omega_engine.research_papers.infrastructure.serialization.lossless_markdown import (
    LosslessMarkdownParser,
)


def test_rfc_8785_canonical_json() -> None:
    # Keys out of order
    data = {"zebra": 1, "apple": 2, "mango": [3, 4]}
    encoded = CanonicalJsonCodec.encode(data)
    # RFC 8785 requires apple before mango before zebra
    assert encoded == b'{"apple":2,"mango":[3,4],"zebra":1}'


def test_lossless_markdown_frontmatter_and_headings() -> None:
    doc_text = (
        "---\n"
        "title: Sample Paper\n"
        "version: 1.0.0\n"
        "---\n"
        "# Primary Title\n\n"
        "Intro text.\n\n"
        "## Sub Heading\n\n"
        "Body text.\n"
    )
    parsed = LosslessMarkdownParser.parse(doc_text)
    assert parsed.frontmatter.get("title") == "Sample Paper"
    assert parsed.frontmatter.get("version") == "1.0.0"
    assert len(parsed.headings) == 2
    assert parsed.headings[0] == (5, 1, "Primary Title")
    assert parsed.headings[1] == (9, 2, "Sub Heading")


def test_merkle_tape_integrity_and_head() -> None:
    tape = MerkleTapeStorage(tape_id="test_tape")
    idx0, h0 = tape.append_merkle_tape("test_tape", b"entry_one")
    idx1, h1 = tape.append_merkle_tape("test_tape", b"entry_two")

    assert idx0 == 0
    assert idx1 == 1
    assert h0 != h1

    head = tape.get_head()
    assert head.entry_count == 2
    assert head.last_digest == h1
    assert tape.verify_tape_integrity("test_tape")


def test_deposit_envelope_builder(isolated_temp_dir: Path) -> None:
    source_dir = isolated_temp_dir / "src_paper"
    source_dir.mkdir()
    (source_dir / "monograph.md").write_text("# Paper\n", encoding="utf-8")
    (source_dir / "README.md").write_text("# Readme\n", encoding="utf-8")
    # Add a cache dir that should be excluded
    cache_dir = source_dir / "__pycache__"
    cache_dir.mkdir()
    (cache_dir / "temp.pyc").write_bytes(b"\x00\x01")

    builder = DepositEnvelopeBuilder()
    sums = builder.generate_sha256sums(str(source_dir))
    assert "monograph.md" in sums
    assert "README.md" in sums
    assert "__pycache__/temp.pyc" not in sums  # Excluded

    zip_path = isolated_temp_dir / "deposit.zip"
    zip_hash = builder.create_deposit_zip(str(source_dir), str(zip_path))
    assert zip_path.exists()
    assert len(zip_hash) == 64
