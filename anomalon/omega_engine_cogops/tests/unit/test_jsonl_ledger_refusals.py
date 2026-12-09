"""get_bout refuses a malformed ledger line and a bout id that escapes the folder."""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_cognitive_operations.domain.refusal import RefusalCode
from omega_engine_cognitive_operations.infrastructure.jsonl_ledger import JsonlLedger
from omega_engine_cognitive_operations.use_cases.query_bout import get_bout

BOUT = "sha256:" + "a" * 64


def test_malformed_line_is_an_err_refusal(tmp_path: Path) -> None:
    (tmp_path / ("a" * 64 + ".jsonl")).write_text("{not json}\n", encoding="ascii")
    result = get_bout(JsonlLedger(tmp_path), BOUT)
    assert result.is_err()
    assert result.unwrap_err().code is RefusalCode.UNREADABLE_SUBJECT


def test_line_missing_a_field_is_an_err_refusal(tmp_path: Path) -> None:
    (tmp_path / ("a" * 64 + ".jsonl")).write_text('{"body":{}}\n', encoding="ascii")
    result = get_bout(JsonlLedger(tmp_path), BOUT)
    assert result.is_err()


@pytest.mark.parametrize("bout_id", ["../x", "sha256:../x", "a/b", "..\\x", "sha256:", ""])
def test_escaping_bout_id_is_refused(tmp_path: Path, bout_id: str) -> None:
    ledger_dir = tmp_path / "ledger"
    ledger_dir.mkdir()
    (tmp_path / "x.jsonl").write_text('{"body":{}}\n', encoding="ascii")
    result = get_bout(JsonlLedger(ledger_dir), bout_id)
    assert result.is_err()
    assert result.unwrap_err().code is RefusalCode.OUTSIDE_CONTAINMENT


def test_ledger_itself_refuses_an_escaping_id_on_read(tmp_path: Path) -> None:
    with pytest.raises(ValueError):
        JsonlLedger(tmp_path / "ledger").events_for("../x")


def test_absent_bout_is_still_an_empty_ok(tmp_path: Path) -> None:
    result = get_bout(JsonlLedger(tmp_path), BOUT)
    assert result.is_ok() and result.unwrap() == ()


def _written(tmp_path: Path):
    from omega_engine_cognitive_operations.domain.events import make_event

    events = (make_event(BOUT, 0, "started", {"k": "v"}), make_event(BOUT, 1, "done", {"k": "w"}))
    ledger = JsonlLedger(tmp_path)
    assert ledger.append(events).is_ok()
    return ledger, tmp_path / ("a" * 64 + ".jsonl"), events


def _rewrite_line(path: Path, index: int, change) -> None:
    import json

    lines = path.read_text(encoding="ascii").splitlines()
    row = json.loads(lines[index])
    change(row)
    lines[index] = json.dumps(row, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    path.write_text("\n".join(lines) + "\n", encoding="ascii")


def test_events_for_recompute_round_trip(tmp_path: Path) -> None:
    ledger, _, events = _written(tmp_path)
    assert ledger.events_for(BOUT) == events


def test_events_for_recompute_refuses_edited_body(tmp_path: Path) -> None:
    from omega_engine_cognitive_operations.infrastructure import jsonl_ledger as implementation

    ledger, path, _ = _written(tmp_path)
    _rewrite_line(path, 0, lambda row: row["body"].update(k="EDITED"))
    with pytest.raises(implementation.LedgerReadbackRefused) as error:
        ledger.events_for(BOUT)
    assert (error.value.code, error.value.line) == ("LEDGER_EVENT_ID_MISMATCH", 1)
    result = get_bout(ledger, BOUT)
    assert result.is_err() and result.unwrap_err().code is RefusalCode.UNREADABLE_SUBJECT


def test_foreign_bout_is_refused_even_with_recomputed_id(tmp_path: Path) -> None:
    from omega_engine_cognitive_operations.domain.events import digest_payload
    from omega_engine_cognitive_operations.infrastructure import jsonl_ledger as implementation

    ledger, path, _ = _written(tmp_path)

    def change(row):
        row["bout_id"] = "sha256:" + "b" * 64
        row["event_id"] = digest_payload({key: value for key, value in row.items() if key != "event_id"})

    _rewrite_line(path, 0, change)
    with pytest.raises(implementation.LedgerReadbackRefused) as error:
        ledger.events_for(BOUT)
    assert (error.value.code, error.value.line) == ("LEDGER_BOUT_MISMATCH", 1)


@pytest.mark.parametrize("kind", ["removed_first", "duplicate_first"])
def test_index_gap_or_duplicate_is_refused(tmp_path: Path, kind: str) -> None:
    from omega_engine_cognitive_operations.infrastructure import jsonl_ledger as implementation

    ledger, path, _ = _written(tmp_path)
    lines = path.read_text(encoding="ascii").splitlines()
    changed = lines[1:] if kind == "removed_first" else [lines[0], *lines]
    path.write_text("\n".join(changed) + "\n", encoding="ascii")
    with pytest.raises(implementation.LedgerReadbackRefused) as error:
        ledger.events_for(BOUT)
    assert error.value.code == "LEDGER_INDEX_GAP"
    assert error.value.line == (1 if kind == "removed_first" else 2)


def test_non_string_body_mutation_does_not_get_string_coerced(tmp_path: Path) -> None:
    from omega_engine_cognitive_operations.infrastructure import jsonl_ledger as implementation

    ledger, path, _ = _written(tmp_path)
    _rewrite_line(path, 0, lambda row: row["body"].update(k=42))
    with pytest.raises(implementation.LedgerReadbackRefused) as error:
        ledger.events_for(BOUT)
    assert (error.value.code, error.value.line) == ("LEDGER_EVENT_ID_MISMATCH", 1)


def test_blank_lines_do_not_create_false_index_gaps(tmp_path: Path) -> None:
    ledger, path, events = _written(tmp_path)
    lines = path.read_text(encoding="ascii").splitlines()
    path.write_text("\n" + lines[0] + "\n\n" + lines[1] + "\n", encoding="ascii")
    assert ledger.events_for(BOUT) == events


def test_rehashed_non_string_body_is_still_malformed(tmp_path: Path) -> None:
    from omega_engine_cognitive_operations.domain.events import digest_payload

    ledger, path, _ = _written(tmp_path)

    def change(row):
        row["body"]["k"] = 42
        row["event_id"] = digest_payload({key: value for key, value in row.items() if key != "event_id"})

    _rewrite_line(path, 0, change)
    result = get_bout(ledger, BOUT)
    assert result.is_err() and result.unwrap_err().code is RefusalCode.UNREADABLE_SUBJECT
