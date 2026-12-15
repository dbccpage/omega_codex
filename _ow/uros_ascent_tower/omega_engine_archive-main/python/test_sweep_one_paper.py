"""Focused tests for the single-paper sweep closed loop and packetization."""

from __future__ import annotations

import json
from pathlib import Path

from omega_pipelines.sweep_one_paper import (
    PILOT_FIXTURE_SOURCE_REL_PATH,
    DETECTOR_RULE,
    PRESERVED_OBLIGATION_MARKERS,
    PRESERVED_ROUTE_MARKERS,
    SCHEMA_VERSION,
    STATUS_NO_UPDATE_NEEDED,
    STATUS_UPDATE_NEEDED,
    TEST_PAPER_SHA256,
    build_paper_sweep_packet,
    inspect_paper,
    semantic_packet_hash,
    sweep_one_paper,
)
from omega_symbol_game.research_packets import digest_payload

_OPEN_ROUTES = (
    b"CounterexampleSearch",
    b"LeanObligation",
    b"TransportLicenseNeeded",
    b"DetectorAdequacyNeeded",
)

_PAPER = (
    Path(__file__).parent
    / "fixtures"
    / "009_gtoc_ground_up_iteration"
    / "001_gtoc_time.md"
)

_EXPECTED_OUTPUT_FILES = {
    "FINDINGS.md",
    "NEXT_UPDATE.md",
    "candidate_paper.md",
    "manifest.json",
    "proposed_update.patch",
    "paper_sweep_packet.json",
}


def test_gtoc_time_single_file_sweep(tmp_path: Path) -> None:
    paper = _PAPER
    source_before = paper.read_bytes()
    output = tmp_path / "paper_sweep"

    result = sweep_one_paper(
        paper,
        output,
        expected_sha256=TEST_PAPER_SHA256,
    )

    assert result.source_sha256 == TEST_PAPER_SHA256
    assert result.unbound_entry_count == 84
    assert result.finding_count_after == 0
    assert result.status == STATUS_UPDATE_NEEDED
    assert result.semantic_packet_sha256 is not None
    assert len(result.semantic_packet_sha256) == 64
    assert paper.read_bytes() == source_before
    assert {path.name for path in output.iterdir()} == _EXPECTED_OUTPUT_FILES

    candidate = (output / "candidate_paper.md").read_bytes()
    assert result.log_start_byte is not None
    assert candidate[: result.log_start_byte] == source_before[: result.log_start_byte]
    assert b"## GTOC/GTLA Iteration Provenance" in candidate
    assert b"DELETED OBSTRUCTION" not in candidate[result.log_start_byte :]
    assert b"`Unresolved`" in candidate[result.log_start_byte :]

    manifest = json.loads((output / "manifest.json").read_text(encoding="utf-8"))
    assert manifest["source_sha256"] == TEST_PAPER_SHA256
    assert manifest["unbound_artifact_reference_count"] == 84
    assert manifest["source_unchanged"] is True
    assert manifest["authority_effect"] == "None"
    assert manifest["status"] == STATUS_UPDATE_NEEDED
    assert manifest["semantic_packet_sha256"] == result.semantic_packet_sha256


def test_gtoc_time_round_trip_repair(tmp_path: Path) -> None:
    """Closed iteration loop: inspect → candidate → re-inspect → NO_UPDATE_NEEDED."""
    paper = _PAPER
    source_before = paper.read_bytes()

    # 1. Original reports 84 unbound entries.
    original_inspection = inspect_paper(source_before)
    assert original_inspection.source_sha256 == TEST_PAPER_SHA256
    assert original_inspection.unbound_entry_count == 84
    assert original_inspection.status == STATUS_UPDATE_NEEDED
    assert original_inspection.log_start_byte is not None

    # 2. Generate the candidate paper.
    output = tmp_path / "round_trip"
    result = sweep_one_paper(
        paper,
        output,
        expected_sha256=TEST_PAPER_SHA256,
    )
    assert result.status == STATUS_UPDATE_NEEDED
    assert result.unbound_entry_count == 84
    candidate_path = output / "candidate_paper.md"
    candidate = candidate_path.read_bytes()

    # 3. Candidate reports 0 unbound entries.
    candidate_inspection = inspect_paper(candidate)
    assert candidate_inspection.unbound_entry_count == 0
    assert candidate_inspection.status == STATUS_NO_UPDATE_NEEDED

    # 4. Candidate contains exactly one provenance section.
    assert candidate_inspection.provenance_section_count == 1
    assert candidate.count(b"## GTOC/GTLA Iteration Provenance") == 1

    # 5. Every byte before the replaced log remains identical.
    log_start = original_inspection.log_start_byte
    assert log_start is not None
    assert candidate[:log_start] == source_before[:log_start]
    assert result.log_start_byte == log_start

    # 6. P1-C2, PL-GTOC-9, PL-GTOC-34, and the four open routes remain present.
    for marker in (b"P1-C2", b"PL-GTOC-9", b"PL-GTOC-34", *_OPEN_ROUTES):
        assert marker in candidate, f"missing preserved marker: {marker!r}"

    # 7. The original paper remains unchanged.
    assert paper.read_bytes() == source_before

    # Rerun returns NO_UPDATE_NEEDED, not an error.
    rerun = sweep_one_paper(candidate_path, tmp_path / "round_trip_rerun")
    assert rerun.status == STATUS_NO_UPDATE_NEEDED
    assert rerun.unbound_entry_count == 0
    assert rerun.candidate_sha256 == candidate_inspection.source_sha256
    assert not (tmp_path / "round_trip_rerun").exists()
    assert paper.read_bytes() == source_before


def test_gtoc_time_symbol_game_packet_deterministic(tmp_path: Path) -> None:
    """Step 1: sealed packet fields and stable semantic hash for same inputs."""
    paper = _PAPER
    source_before = paper.read_bytes()

    first = sweep_one_paper(
        paper,
        tmp_path / "packet_a",
        expected_sha256=TEST_PAPER_SHA256,
    )
    second = sweep_one_paper(
        paper,
        tmp_path / "packet_b",
        expected_sha256=TEST_PAPER_SHA256,
    )

    assert first.semantic_packet_sha256 == second.semantic_packet_sha256
    assert first.candidate_sha256 == second.candidate_sha256
    assert first.finding_count_after == 0

    packet_a = json.loads(
        (tmp_path / "packet_a" / "paper_sweep_packet.json").read_text(encoding="utf-8")
    )
    packet_b = json.loads(
        (tmp_path / "packet_b" / "paper_sweep_packet.json").read_text(encoding="utf-8")
    )
    assert packet_a == packet_b
    assert packet_a["schema_version"] == SCHEMA_VERSION
    assert packet_a["detector_rule"] == DETECTOR_RULE
    assert packet_a["finding_count_before"] == 84
    assert packet_a["finding_count_after"] == 0
    assert packet_a["source"]["path"] == PILOT_FIXTURE_SOURCE_REL_PATH
    assert packet_a["source"]["sha256"] == TEST_PAPER_SHA256
    assert packet_a["source_log_span"]["start_byte"] == first.log_start_byte
    assert packet_a["source_log_span"]["end_byte"] == first.log_end_byte
    assert len(packet_a["source_log_span"]["sha256"]) == 64
    assert packet_a["candidate_paper_sha256"] == first.candidate_sha256
    assert len(packet_a["patch_sha256"]) == 64
    assert packet_a["preserved_markers"]["obligations"] == list(
        PRESERVED_OBLIGATION_MARKERS
    )
    assert packet_a["preserved_markers"]["routes"] == list(PRESERVED_ROUTE_MARKERS)
    assert packet_a["symbol_game"] == {
        "observed_symbol": "UNBOUND_ITERATION_LOG",
        "proposed_move": "REPLACE_WITH_PROVENANCE_NOTE",
        "realization": "TEXTUAL_STRUCTURE",
        "stage": "PACKETIZE_AND_PROPOSE",
    }
    assert packet_a["cochain_realization"] == "UNRESOLVED"
    assert packet_a["candidate_status"] == "PROPOSED_HASH_BOUND"
    assert packet_a["authority_effect"] == "None"
    assert packet_a["semantic_packet_sha256"] == first.semantic_packet_sha256

    # Semantic hash is digest_payload of the body without the hash field.
    body = {
        key: value for key, value in packet_a.items() if key != "semantic_packet_sha256"
    }
    assert digest_payload(body) == packet_a["semantic_packet_sha256"]
    assert semantic_packet_hash(packet_a) == packet_a["semantic_packet_sha256"]

    # Pure builder matches the on-disk seal for the same coordinates.
    rebuilt = build_paper_sweep_packet(
        source_path=packet_a["source"]["path"],
        source_sha256=packet_a["source"]["sha256"],
        finding_count_before=packet_a["finding_count_before"],
        finding_count_after=packet_a["finding_count_after"],
        log_start_byte=packet_a["source_log_span"]["start_byte"],
        log_end_byte=packet_a["source_log_span"]["end_byte"],
        source_log_span_sha256=packet_a["source_log_span"]["sha256"],
        candidate_paper_sha256=packet_a["candidate_paper_sha256"],
        patch_sha256=packet_a["patch_sha256"],
        preserved_obligations=packet_a["preserved_markers"]["obligations"],
        preserved_routes=packet_a["preserved_markers"]["routes"],
    )
    assert rebuilt["semantic_packet_sha256"] == packet_a["semantic_packet_sha256"]
    assert rebuilt == packet_a

    assert paper.read_bytes() == source_before


def test_forged_receipt_token_does_not_bind_entry() -> None:
    """Prose 'receipt' + arbitrary 64-hex is not a bound receipt."""
    forged = (
        b"# Title\n\n"
        b"## GTOC/GTLA Iteration Log\n"
        b"- **Pass 1:** DELETED OBSTRUCTION via Generated DDA module: "
        b"`mod_x` with receipt "
        b"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\n"
    )
    inspection = inspect_paper(forged)
    assert inspection.status == STATUS_UPDATE_NEEDED
    assert inspection.unbound_entry_count == 1


def test_mid_document_log_preserves_byte_identical_suffix(tmp_path: Path) -> None:
    """Log section ending mid-document must keep trailing sections unchanged."""
    suffix = b"## After Log\n\nbyte-identical trailing section\n"
    body = (
        b"# Title\n\n"
        b"Body keeps open routes: `CounterexampleSearch` `LeanObligation` "
        b"`TransportLicenseNeeded` `DetectorAdequacyNeeded` `Unresolved`\n"
        b"P1-C2 PL-GTOC-9 PL-GTOC-34 TypeDetectorAdequacy K6 induction\n\n"
        b"## GTOC/GTLA Iteration Log\n"
        b"- **Pass 1:** DELETED OBSTRUCTION via Generated DDA module: `m`\n\n" + suffix
    )
    src = tmp_path / "mid.md"
    src.write_bytes(body)
    out = tmp_path / "out"
    result = sweep_one_paper(str(src), str(out))
    assert result.status == STATUS_UPDATE_NEEDED
    cand = (out / "candidate_paper.md").read_bytes()
    assert cand.endswith(suffix)
    assert cand[result.log_end_byte :] == suffix or cand.endswith(suffix)
    # Section end is the next H2, not EOF.
    assert result.log_end_byte == body.index(b"## After Log")
