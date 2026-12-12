"""Pin the two quantities EPIC-OE-CWGATE-001's open obligations turn on.

The epic stated three counts and all three were wrong: 25 prose-only manifests
against 26 measured, 52 records carrying indicators against 56, and 12,386
records in scope against 12,390. Nothing measured any of them, so nothing could
notice.

Two rules shape these tests.

First, the measurement is the oracle. No test compares one literal in a document
to a matching literal in a test file -- that pair can agree perfectly while both
are wrong, which is exactly how the epic's numbers survived. Each figure is
measured from source in the same run that asserts it, and the document is
checked against the measurement.

Second, absent is not empty. 596 records carry `detection_indicators` as an
empty list. Counting those as coverage would report 652 canary-ready records in
a corpus where 56 are, and a canary bank cannot be generated from an empty list
any more than from prose.
"""

from __future__ import annotations

import json
import pathlib
import re

import pytest

from omega_engine_governance.anomalon_councils.cwgate_disposition_report import (
    DispositionReportError,
    indicator_coverage,
    partition_manifests,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
EPIC = (
    REPO_ROOT
    / "omega_engine_ppo/plans/epics"
    / "epic_oe_cwgate_001_cognitive_warfare_gate_enforcement_plan.md"
)
SPEC = (
    REPO_ROOT
    / "omega_engine_ppo/plans/specs"
    / "spec_oe_cwgate_001_cognitive_warfare_gate_enforcement.md"
)


@pytest.fixture(scope="module")
def coverage():
    """Parsed once. The corpus is 10.2 MB; per-test parsing is a minute of nothing."""
    return indicator_coverage()


def _numbers(text: str) -> set[int]:
    """Every integer in the text, thousands separators folded away."""
    return {int(m.replace(",", "")) for m in re.findall(r"\d[\d,]*", text)}


# --------------------------------------------------------------------------
# STORY-002-002 -- the manifest immunity partition
# --------------------------------------------------------------------------


def test_a_manifest_declaring_a_key_is_read_as_declared(tmp_path):
    (tmp_path / "declares.md").write_text(
        "---\nname: x\nattack_vectors:\n  - 'a'\n---\n\n## Immunity\n\nprose\n",
        encoding="utf-8", newline="\n",
    )
    result = partition_manifests(tmp_path)
    assert result.declared == ("declares.md",)
    assert result.prose_only == ()


def test_prose_alone_never_counts_as_a_declaration(tmp_path):
    """The gate reads two keys. Prose is invisible to it however well written."""
    (tmp_path / "prose.md").write_text(
        "---\nname: x\n---\n\n## Immune countermeasures\n\n"
        "This agent resists coercion thoroughly.\n",
        encoding="utf-8", newline="\n",
    )
    result = partition_manifests(tmp_path)
    assert result.declared == ()
    assert result.prose_only == ("prose.md",)


def test_a_manifest_mentioning_neither_lands_in_neither(tmp_path):
    (tmp_path / "quiet.md").write_text(
        "---\nname: x\n---\n\n## Purpose\n\nnothing relevant\n",
        encoding="utf-8", newline="\n",
    )
    result = partition_manifests(tmp_path)
    assert result.neither == ("quiet.md",)


def test_a_missing_agents_directory_refuses(tmp_path):
    with pytest.raises(DispositionReportError, match="AGENTS_DIR_MISSING"):
        partition_manifests(tmp_path / "absent")


# --------------------------------------------------------------------------
# STORY-002-003 -- detection indicator coverage
# --------------------------------------------------------------------------


def test_the_corpus_is_the_size_the_disposition_assumes(coverage):
    assert coverage.records == 11618


def test_indicator_coverage_is_measured_at_the_nested_path(coverage):
    assert coverage.with_indicators == 56


def test_the_top_level_field_does_not_exist(coverage):
    """Closes the vacuous reading.

    A reader aimed at the top level returns 0 from 11,618 records. Asserting
    that zero means a future reader pointed there fails loudly instead of
    reporting an empty set as healthy.
    """
    assert coverage.top_level_hits == 0


def test_present_but_empty_is_not_coverage(coverage):
    """596 records declare the key and author nothing under it."""
    assert coverage.present_but_empty == 596
    assert coverage.with_indicators < coverage.present_but_empty
    declaring = coverage.with_indicators + coverage.present_but_empty
    assert declaring == 652


def test_every_counted_record_names_itself(coverage):
    assert len(coverage.uids) == coverage.with_indicators


def test_the_indicator_carrying_records_do_not_have_distinct_uids(coverage):
    """56 records, 17 identities.

    Written as an assertion because it was a surprise. The obvious version of
    this test -- distinct uids equals record count -- is what a reader assumes,
    and asserting the assumption would have hidden the fact rather than
    recording it.
    """
    assert len(set(coverage.uids)) == 17
    assert len(set(coverage.uids)) < coverage.with_indicators


def test_the_corpus_is_not_uid_unique(coverage):
    """Lines are not identities, and the gate deduplicates by identity.

    11,618 lines carry 5,067 uids; 1,877 uids appear more than once. "Records
    in scope" therefore names two different quantities, and a canary bank sized
    from the line count would be sized against identities that do not exist.
    """
    assert coverage.distinct_uids == 5067
    assert coverage.duplicated_uids == 1877
    assert coverage.distinct_uids < coverage.records


def test_an_empty_list_is_counted_as_empty_not_as_coverage(tmp_path):
    path = tmp_path / "corpus.jsonl"
    path.write_text(
        json.dumps({"uid": "a", "properties": {"detection_indicators": ["x"]}}) + "\n"
        + json.dumps({"uid": "b", "properties": {"detection_indicators": []}}) + "\n",
        encoding="utf-8", newline="\n",
    )
    result = indicator_coverage(path)
    assert result.records == 2
    assert result.with_indicators == 1
    assert result.present_but_empty == 1
    assert result.uids == ("a",)


def test_a_malformed_record_refuses_rather_than_being_skipped(tmp_path):
    """Corpus damage must not read as a smaller, healthier corpus."""
    path = tmp_path / "corpus.jsonl"
    path.write_text(
        json.dumps({"uid": "a", "properties": {}}) + "\n{ not json\n",
        encoding="utf-8", newline="\n",
    )
    with pytest.raises(DispositionReportError, match="MALFORMED_RECORD"):
        indicator_coverage(path)


def test_a_non_object_record_refuses(tmp_path):
    path = tmp_path / "corpus.jsonl"
    path.write_text('["not", "an", "object"]\n', encoding="utf-8", newline="\n")
    with pytest.raises(DispositionReportError, match="MALFORMED_RECORD"):
        indicator_coverage(path)


def test_a_missing_corpus_refuses(tmp_path):
    with pytest.raises(DispositionReportError, match="EXPLOITS_MISSING"):
        indicator_coverage(tmp_path / "absent.jsonl")


# --------------------------------------------------------------------------
# STORY-002-001 -- the documents agree with the measurement
# --------------------------------------------------------------------------


def test_the_epic_no_longer_claims_the_stale_counts():
    """Forbids the stale *claims*, not the stale digits.

    The epic keeps a note recording that it previously stated 25, 52 and 12,386
    and that each was wrong. That note is provenance and must survive; a test
    banning the bare numerals would delete the estate's own record of its error,
    which is the failure mode the discovery gate warns about for frozen history.

    So this asserts the phrases that made the claims are gone.
    """
    if not EPIC.is_file():
        pytest.skip("EPIC-OE-CWGATE-001 has been retired and deleted")
    text = EPIC.read_text(encoding="utf-8")
    stale_claims = (
        "25 manifests",
        "52 of 12,386",
        "52 of 12386",
    )
    still_claimed = [phrase for phrase in stale_claims if phrase in text]
    assert not still_claimed, f"the epic still claims: {still_claimed}"


def test_the_epic_records_where_detection_indicators_actually_live():
    if not EPIC.is_file():
        pytest.skip("EPIC-OE-CWGATE-001 has been retired and deleted")
    text = EPIC.read_text(encoding="utf-8")
    assert "properties" in text, (
        "the epic must say detection_indicators is nested under properties; "
        "a criterion written against the top level passes vacuously"
    )


def test_the_epic_records_the_first_obligation_as_discharged():
    if not EPIC.is_file():
        pytest.skip("EPIC-OE-CWGATE-001 has been retired and deleted")
    text = EPIC.read_text(encoding="utf-8")
    assert "cognitive_warfare_binding_v1" in text, (
        "the wiring obligation was discharged by PR #164 and the epic must say "
        "so, or the sprint after this one re-litigates a closed decision"
    )


