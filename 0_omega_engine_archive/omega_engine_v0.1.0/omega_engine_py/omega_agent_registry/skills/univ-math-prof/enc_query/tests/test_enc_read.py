"""Task 3: ENC paper-view reader (read-only)."""

from pathlib import Path

from enc_query.enc_read import read_paper_entries, paper_view_path

REPO = Path(__file__).resolve().parents[5]


def test_paper_001_expected_rows_present():
    rows = read_paper_entries("001")
    assert len(rows) >= 7
    by_id = {r["id"]: r for r in rows}
    # RE1-RE5 axioms
    for enc in ("ENC-0218", "ENC-0219", "ENC-0220", "ENC-0221", "ENC-0222"):
        assert enc in by_id
        assert by_id[enc]["kind"] == "axiom"
        assert by_id[enc]["status"] == "DEFINED"
        assert by_id[enc]["lean_status"] == "NOT-STARTED"
    # S1 / S7 lemmas
    assert by_id["ENC-0521"]["status"] == "SKETCH"
    assert by_id["ENC-0521"]["layer"] == "gtfoc"
    assert by_id["ENC-0522"]["layer"] == "quantum"

    # aliases parsed (backticks stripped)
    assert by_id["ENC-0218"]["aliases"] == ["paper:001:RE1"]
    assert "paper:001:S1" in by_id["ENC-0521"]["aliases"]


def test_paper_000_present():
    rows = read_paper_entries("000")
    assert len(rows) >= 1
    by_id = {r["id"]: r for r in rows}
    assert "ENC-0200" in by_id
    # an entry with two aliases
    assert "paper:000:A0-A9" in by_id["ENC-0196"]["aliases"]
    assert "paper:000:A6" in by_id["ENC-0196"]["aliases"]


def test_missing_paper_returns_empty():
    assert read_paper_entries("999999") == []


def test_paper_view_path_points_at_ledgers():
    p = paper_view_path("001")
    assert p.name == "paper_001.md"
    assert "ledgers" in p.parts
