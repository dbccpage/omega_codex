"""Independently held head anchors detect deletion of final journal records.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_prompt_civilization.infrastructure.persistence import (
    CORRUPTION_CODES,
    JournalHeadAnchor,
    VerifiedProjectionEngineV1,
    head_anchor_of,
    verify_head_anchor,
)


def _journal(tmp_path, n=4):
    engine = VerifiedProjectionEngineV1(tmp_path / "log.jsonl")
    for i in range(n):
        engine.append_event(prompt_id="p1", kind="ExecutionPass", payload={"i": i})
    return engine


def test_empty_journal_has_no_anchor_and_codes_are_registered(tmp_path) -> None:
    assert head_anchor_of([]) is None
    assert {"TAIL_TRUNCATED", "HEAD_ANCHOR_MISMATCH"} <= CORRUPTION_CODES


def test_intact_and_extended_journals_satisfy_the_anchor(tmp_path) -> None:
    engine = _journal(tmp_path)
    anchor = engine.head_anchor()
    assert anchor is not None and anchor.seq == 3
    assert engine.verify_against_anchor(anchor) is None
    engine.append_event(prompt_id="p1", kind="ExecutionPass", payload={"i": 4})
    assert engine.verify_against_anchor(anchor) is None


def test_deleting_the_final_record_is_not_visible_to_the_chain_but_is_to_the_anchor(tmp_path) -> None:
    engine = _journal(tmp_path)
    anchor = engine.head_anchor()
    path = tmp_path / "log.jsonl"
    lines = path.read_text(encoding="utf-8").splitlines()
    path.write_text("\n".join(lines[:-1]) + "\n", encoding="utf-8")
    reloaded = VerifiedProjectionEngineV1(path)
    assert reloaded.recover_from_crash().is_consistent
    refusal = reloaded.verify_against_anchor(anchor)
    assert refusal is not None and refusal[0] == "TAIL_TRUNCATED"


def test_deleting_several_records_and_replacing_the_anchored_record_are_refused(tmp_path) -> None:
    engine = _journal(tmp_path)
    anchor = engine.head_anchor()
    shorter = [dict(e) for e in engine.events[:2]]
    assert verify_head_anchor(shorter, anchor)[0] == "TAIL_TRUNCATED"
    swapped = [dict(e) for e in engine.events]
    swapped[3] = {**swapped[3], "event_sha256": "f" * 64}
    assert verify_head_anchor(swapped, anchor)[0] == "HEAD_ANCHOR_MISMATCH"
    assert verify_head_anchor(swapped, JournalHeadAnchor(seq=0, event_sha256=swapped[0]["event_sha256"])) is None
