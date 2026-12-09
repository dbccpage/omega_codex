"""Archive byte custody and restart controls on scratch storage.

Filesystem controls use the existing lifecycle double. The explicitly pinned
native control proves only the exercised existing binary, not a candidate build.
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from functools import partial
from pathlib import Path
from typing import Any

import pytest

from anomalon.omega_engine.os.adapters.intelligence_custody.ic_routing import (
    intelligence_path,
    intelligence_source_locator,
    resolve_source_directory,
)
from anomalon.omega_engine.os.adapters.rust_host.ffi import RustSymbolGameHost
from anomalon.omega_engine.operations.infrastructure.intelligence_digestion import (
    DurableIntelligenceCollector,
    NativeIntelligenceLifecycle,
)
from anomalon.omega_engine.operations.tests.intelligence_digestion.test_digestion_service import (
    _Lifecycle,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.intelligence_digestion import digestion_service
from omega_engine_woland.use_cases.intelligence_digestion.digestion_service import (
    DigestionReceipt,
    IntelligenceDigestionService,
    digest_and_archive_intelligence,
)


def _json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def _write_json(path: Path, value: Mapping[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, sort_keys=True) + "\n", encoding="utf-8")


def _bytes(directory: Path) -> dict[str, bytes]:
    return {
        path.relative_to(directory).as_posix(): path.read_bytes()
        for path in directory.rglob("*")
        if path.is_file()
    }


def _bundle(directory: Path) -> dict[str, bytes]:
    directory.mkdir(parents=True)
    files = {
        "novella.md": b"A finite archive witness.\r\n",
        "dda_actions.jsonl": b'{"event":"sealed"}\n',
        "ddc.jsonl": b'{"event":"sealed"}\n',
        "summary.json": b'{"failure_modes":[]}\n',
    }
    receipt: dict[str, Any] = {
        key: "sha256:" + hashlib.sha256(files[name]).hexdigest()
        for name, key in (
            ("novella.md", "novella_sha256"),
            ("dda_actions.jsonl", "dda_actions_sha256"),
            ("ddc.jsonl", "ddc_sha256"),
            ("summary.json", "summary_sha256"),
        )
    }
    receipt["failure_modes"] = []
    files["receipt.json"] = (json.dumps(receipt, sort_keys=True) + "\n").encode("utf-8")
    for name, raw in files.items():
        (directory / name).write_bytes(raw)
    return files


def _service(root: Path, lifecycle: Any = None) -> IntelligenceDigestionService:
    return IntelligenceDigestionService(
        root,
        lifecycle=_Lifecycle() if lifecycle is None else lifecycle,
        collection=DurableIntelligenceCollector(root),
        intelligence_path=intelligence_path,
        source_locator=partial(intelligence_source_locator, root),
        resolve_source_directory=partial(resolve_source_directory, root),
        antibodies_dir=root / ".agents/antibodies",
        native_support=DefaultNativeOperationPort(),
    )


def _events(service: IntelligenceDigestionService) -> list[dict[str, Any]]:
    return [json.loads(line) for line in service.journal_file.read_text(encoding="utf-8").splitlines()]


def _write_events(service: IntelligenceDigestionService, events: list[dict[str, Any]]) -> None:
    service.journal_file.write_text(
        "".join(json.dumps(event, sort_keys=True) + "\n" for event in events), encoding="utf-8"
    )


def _terminals(service: IntelligenceDigestionService) -> list[dict[str, Any]]:
    return [
        event for event in _events(service)
        if event["event_type"] in {"ARCHIVE_COMMITTED", "ARCHIVE_RECOVERED"}
    ]


def _fail_write(*args: Any, **kwargs: Any) -> None:
    raise OSError("injected archive projection write failure")


def _fail_move(*args: Any, **kwargs: Any) -> None:
    raise OSError("injected before archive move")


@dataclass
class _Prepared:
    root: Path
    service: IntelligenceDigestionService
    hot: Path
    cold: Path
    record: dict[str, Any]
    original: dict[str, bytes]

    @property
    def source_id(self) -> str:
        return self.record["source_id"]

    @property
    def source_manifest(self) -> Path:
        return self.service.source_manifest_root / f"{self.source_id.removeprefix('sha256:')}.json"

    def reopen(self, lifecycle: Any = None) -> IntelligenceDigestionService:
        return _service(self.root, lifecycle)

    def pending(self) -> list[dict[str, str]]:
        return DurableIntelligenceCollector(self.root).pending_work()


def _prepared(
    root: Path, monkeypatch: pytest.MonkeyPatch, *, moved: bool = True
) -> _Prepared:
    hot = root / "intelligence_community/darpa/woland/runs/recovery-control"
    original = _bundle(hot)
    collector = DurableIntelligenceCollector(root)
    collector.collect(hot, outcome="COMPOSTED", origin="woland", producer_id="omega_woland")
    service = _service(root)
    with monkeypatch.context() as fault:
        if moved:
            fault.setattr(service, "_write_manifest", _fail_write)
        else:
            fault.setattr(digestion_service.shutil, "move", _fail_move)
        receipt = service.digest_and_archive()
    assert receipt.errors
    assert receipt.total_runs_archived == 0
    assert len(collector.pending_work()) == 1
    prepared = [event for event in _events(service) if event["event_type"] == "ARCHIVE_PREPARED"]
    assert len(prepared) == 1
    record = prepared[0]["record"]
    cold = root / record["archive_path"]
    assert _terminals(service) == []
    assert _bytes(cold if moved else hot) == original
    assert hot.exists() is not moved
    return _Prepared(root, service, hot, cold, record, original)


def _assert_custody_refusal(receipt: DigestionReceipt) -> None:
    assert receipt.total_runs_archived == 0
    assert receipt.records == []
    details = receipt.errors + [residual for item in receipt.blocked for residual in item.residuals]
    assert any("ARCHIVE_CUSTODY" in detail for detail in details), details


def _assert_unregistered(case: _Prepared) -> None:
    if case.service.manifest_file.exists():
        assert case.source_id not in _json(case.service.manifest_file)["archived_sources"]
    assert _terminals(case.service) == []
    assert len(case.pending()) == 1


def test_prepared_before_move_preserves_source_and_retries(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    case = _prepared(tmp_path, monkeypatch, moved=False)
    assert not case.cold.exists()
    receipt = case.reopen().digest_and_archive()
    assert receipt.errors == []
    assert receipt.blocked == []
    assert receipt.total_runs_archived == 1
    assert not case.hot.exists()
    assert _bytes(case.cold) == case.original
    assert case.pending() == []
    terminal_before = _terminals(case.service)
    assert len(terminal_before) == 1
    again = case.reopen().digest_and_archive()
    assert again.errors == []
    assert again.total_runs_archived == 0
    assert _terminals(case.service) == terminal_before


def test_prepared_move_recovery_is_idempotent(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    case = _prepared(tmp_path, monkeypatch)
    receipt = case.reopen().digest_and_archive()
    assert receipt.errors == []
    assert receipt.blocked == []
    assert _json(case.service.manifest_file)["archived_sources"] == {case.source_id: case.record}
    terminal_before = _terminals(case.service)
    assert [row["event_type"] for row in terminal_before] == ["ARCHIVE_RECOVERED"]
    assert case.pending() == []
    again = case.reopen().digest_and_archive()
    assert again.errors == []
    assert again.total_runs_archived == 0
    assert _terminals(case.service) == terminal_before
    assert _bytes(case.cold) == case.original
    assert not case.hot.exists()


def test_prepared_before_move_preserves_corrupt_retained_manifest(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    case = _prepared(tmp_path, monkeypatch, moved=False)
    corrupt = b"{retained corrupt source manifest\r\n"
    case.source_manifest.write_bytes(corrupt)
    receipt = case.reopen().digest_and_archive()
    assert _bytes(case.hot) == case.original
    assert case.source_manifest.read_bytes() == corrupt
    assert not case.cold.exists()
    _assert_unregistered(case)
    _assert_custody_refusal(receipt)


def test_existing_recovered_event_rebuilds_missing_projection(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    case = _prepared(tmp_path, monkeypatch)
    case.service._append_journal("ARCHIVE_RECOVERED", source_id=case.source_id, record=case.record)
    journal_before = case.service.journal_file.read_bytes()
    receipt = case.reopen().digest_and_archive()
    assert receipt.errors == []
    assert receipt.blocked == []
    assert _json(case.service.manifest_file)["archived_sources"] == {case.source_id: case.record}
    assert case.service.journal_file.read_bytes() == journal_before
    assert _bytes(case.cold) == case.original
    assert case.pending() == []


def test_recovery_manifest_write_failure_has_no_premature_terminal(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    case = _prepared(tmp_path, monkeypatch)
    reopened = case.reopen()
    with monkeypatch.context() as fault:
        fault.setattr(reopened, "_write_manifest", _fail_write)
        receipt = reopened.digest_and_archive()
    assert receipt.errors
    assert receipt.total_runs_archived == 0
    _assert_unregistered(case)
    assert _bytes(case.cold) == case.original
    recovered = case.reopen().digest_and_archive()
    assert recovered.errors == []
    assert case.pending() == []
    assert len(_terminals(case.service)) == 1


@pytest.mark.parametrize("damage", ["empty", "partial", "changed", "extra"])
def test_prepared_archive_requires_exact_sealed_bytes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, damage: str
) -> None:
    case = _prepared(tmp_path, monkeypatch)
    if damage == "empty":
        for path in case.cold.iterdir():
            path.unlink()
    elif damage == "partial":
        (case.cold / "summary.json").unlink()
    elif damage == "changed":
        (case.cold / "novella.md").write_bytes(b"changed cold bytes\n")
    else:
        (case.cold / "unexpected.bin").write_bytes(b"unsealed addition")
    before = _bytes(case.cold)
    receipt = case.reopen().digest_and_archive()
    _assert_unregistered(case)
    _assert_custody_refusal(receipt)
    assert _bytes(case.cold) == before
    assert not case.hot.exists()


def test_absent_hot_and_corrupt_committed_cold_never_retires_collection(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    case = _prepared(tmp_path, monkeypatch)
    recovered = case.reopen().digest_and_archive()
    assert recovered.errors == []
    collector = DurableIntelligenceCollector(tmp_path)
    collector.collect(case.hot, outcome="REFUSED", origin="woland", producer_id="omega_woland")
    (case.cold / "receipt.json").write_bytes(b"corrupt cold receipt")
    before = _bytes(case.cold)
    journal_before = case.service.journal_file.read_bytes()
    receipt = case.reopen().digest_and_archive()
    _assert_custody_refusal(receipt)
    assert len(collector.pending_work()) == 1
    assert _bytes(case.cold) == before
    assert case.service.journal_file.read_bytes() == journal_before


@pytest.mark.parametrize("resolver", ["production", "direct"])
def test_archived_source_cannot_retire_another_producers_work(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, resolver: str
) -> None:
    case = _prepared(tmp_path, monkeypatch)
    assert case.reopen().digest_and_archive().errors == []
    assert case.pending() == []
    collector = DurableIntelligenceCollector(tmp_path)
    collector.collect(
        case.hot, outcome="COMPOSTED", origin="other-producer", producer_id="omega_other",
    )
    assert len(collector.pending_work()) == 1
    journal_before = case.service.journal_file.read_bytes()
    if resolver == "production":
        receipt = digest_and_archive_intelligence(
            tmp_path, lifecycle=_Lifecycle(), collection=collector,
            native_support=DefaultNativeOperationPort(),
        )
    else:
        service = case.reopen()
        service.resolve_source_directory = lambda locator: tmp_path / locator
        receipt = service.digest_and_archive()
    assert len(collector.pending_work()) == 1
    _assert_custody_refusal(receipt)
    assert _bytes(case.cold) == case.original
    assert case.service.journal_file.read_bytes() == journal_before
    assert not case.hot.exists()


def test_archive_projection_boolean_count_cannot_equal_integer_count(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    case = _prepared(tmp_path, monkeypatch)
    assert case.reopen().digest_and_archive().errors == []
    collector = DurableIntelligenceCollector(tmp_path)
    collector.collect(case.hot, outcome="REFUSED", origin="woland", producer_id="omega_woland")
    manifest = _json(case.service.manifest_file)
    assert manifest["archived_sources"][case.source_id]["defects_count"] == 0
    manifest["archived_sources"][case.source_id]["defects_count"] = False
    _write_json(case.service.manifest_file, manifest)
    journal_before = case.service.journal_file.read_bytes()
    receipt = case.reopen().digest_and_archive()
    _assert_custody_refusal(receipt)
    assert len(collector.pending_work()) == 1
    assert _bytes(case.cold) == case.original
    assert case.service.journal_file.read_bytes() == journal_before


@pytest.mark.parametrize("moved", [False, True])
def test_mixed_producer_work_keys_do_not_share_archive_completion(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, moved: bool
) -> None:
    case = _prepared(tmp_path, monkeypatch, moved=moved)
    collector = DurableIntelligenceCollector(tmp_path)
    collector.collect(
        case.hot, outcome="COMPOSTED", origin="other-producer", producer_id="omega_other",
    )
    assert {row["producer_id"] for row in collector.pending_work()} == {"omega_woland", "omega_other"}
    service = case.reopen()
    service.resolve_source_directory = lambda locator: tmp_path / locator
    receipt = service.digest_and_archive()
    pending = collector.pending_work()
    assert [row["producer_id"] for row in pending] == ["omega_other"]
    assert any("ARCHIVE_CUSTODY" in detail for detail in receipt.errors)
    assert _bytes(case.cold) == case.original
    assert not case.hot.exists()
    assert len(_terminals(case.service)) == 1


def test_corrupt_main_manifest_is_retained_and_projection_excludes_bad_bytes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    case = _prepared(tmp_path, monkeypatch)
    case.service._append_journal("ARCHIVE_COMMITTED", source_id=case.source_id, record=case.record)
    case.service.manifest_file.write_bytes(b"{broken original projection\r\n")
    (case.cold / "summary.json").write_bytes(b"altered")
    before = _bytes(case.cold)
    receipt = case.reopen().digest_and_archive()
    assert any("ARCHIVE_MANIFEST_UNREADABLE" in detail for detail in receipt.errors)
    assert case.service.manifest_file.read_bytes() == b"{broken original projection\r\n"
    projection = _json(case.service.recovery_projection_file)
    assert projection["archived_sources"] == {}
    assert projection["recovery_residuals"]
    assert _bytes(case.cold) == before
    assert len(case.pending()) == 1


def test_corrupt_main_and_malformed_journal_kind_return_typed_receipt(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    case = _prepared(tmp_path, monkeypatch)
    corrupt = b"{unreadable retained archive projection\r\n"
    case.service.manifest_file.write_bytes(corrupt)
    events = _events(case.service)
    events[-1]["event_type"] = []
    _write_events(case.service, events)
    journal_before = case.service.journal_file.read_bytes()
    receipt = case.reopen().digest_and_archive()
    assert any("ARCHIVE_JOURNAL_UNREADABLE" in detail for detail in receipt.errors)
    assert receipt.records == []
    assert receipt.total_runs_archived == 0
    assert case.service.manifest_file.read_bytes() == corrupt
    assert case.service.journal_file.read_bytes() == journal_before
    assert _bytes(case.cold) == case.original
    assert len(case.pending()) == 1


@pytest.mark.parametrize("damage", ["missing", "corrupt", "transplanted"])
def test_source_manifest_custody_failure_preserves_archive(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, damage: str
) -> None:
    case = _prepared(tmp_path, monkeypatch)
    if damage == "missing":
        case.source_manifest.unlink()
    elif damage == "corrupt":
        case.source_manifest.write_bytes(b"{bad source manifest")
    else:
        original = _json(case.source_manifest)
        transplanted = _Lifecycle().seal_manifest({
            "producer_id": original["producer_id"],
            "source_class": original["source_class"],
            "source_locator": "intelligence_community/darpa/woland/runs/another-source",
            "entries": original["entries"],
        })
        _write_json(case.source_manifest, transplanted)
    manifest_before = case.source_manifest.read_bytes() if case.source_manifest.exists() else None
    receipt = case.reopen().digest_and_archive()
    _assert_custody_refusal(receipt)
    _assert_unregistered(case)
    assert _bytes(case.cold) == case.original
    assert (case.source_manifest.read_bytes() if case.source_manifest.exists() else None) == manifest_before


@pytest.mark.parametrize("path_kind", ["outside_archive", "outside_repo", "absolute"])
def test_prepared_archive_path_escape_is_refused(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, path_kind: str
) -> None:
    case = _prepared(tmp_path / "repo", monkeypatch)
    outside = tmp_path / "outside"
    shutil.copytree(case.cold, outside)
    paths = {
        "outside_archive": case.hot.relative_to(case.root).as_posix(),
        "outside_repo": "../outside",
        "absolute": outside.as_posix(),
    }
    if path_kind == "outside_archive":
        shutil.copytree(case.cold, case.hot)
    events = _events(case.service)
    for event in events:
        if event["event_type"] == "ARCHIVE_PREPARED":
            event["record"]["archive_path"] = paths[path_kind]
    _write_events(case.service, events)
    receipt = case.reopen().digest_and_archive()
    _assert_custody_refusal(receipt)
    _assert_unregistered(case)
    assert _bytes(case.cold) == case.original
    assert _bytes(outside) == case.original
    if path_kind == "outside_archive":
        assert _bytes(case.hot) == case.original


def test_archive_directory_junction_or_symlink_is_refused(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    case = _prepared(tmp_path / "repo", monkeypatch)
    outside = tmp_path / "outside"
    case.cold.rename(outside)
    if os.name == "nt":
        subprocess.run(
            ["cmd", "/c", "mklink", "/J", str(case.cold), str(outside)],
            check=True, capture_output=True,
        )
        assert case.cold.is_junction()
    else:
        case.cold.symlink_to(outside, target_is_directory=True)
        assert case.cold.is_symlink()
    try:
        receipt = case.reopen().digest_and_archive()
        _assert_custody_refusal(receipt)
        _assert_unregistered(case)
        assert _bytes(outside) == case.original
    finally:
        if os.name == "nt":
            case.cold.rmdir()
        else:
            case.cold.unlink()


def test_native_unavailable_preserves_prepared_cold_and_pending_work(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    case = _prepared(tmp_path, monkeypatch)
    unavailable = NativeIntelligenceLifecycle(RustSymbolGameHost(binary=tmp_path / "missing.exe"))
    receipt = case.reopen(unavailable).digest_and_archive()
    _assert_custody_refusal(receipt)
    _assert_unregistered(case)
    assert _bytes(case.cold) == case.original
    assert not case.hot.exists()


@pytest.mark.parametrize("conflict", ["prepared", "terminal", "terminal_only"])
def test_conflicting_or_unbound_journal_records_refuse_recovery(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, conflict: str
) -> None:
    case = _prepared(tmp_path, monkeypatch)
    events = _events(case.service)
    prepared = next(event for event in events if event["event_type"] == "ARCHIVE_PREPARED")
    changed = json.loads(json.dumps(prepared))
    if conflict == "prepared":
        changed["record"]["certificate_id"] = "sha256:" + "9" * 64
    else:
        changed["event_type"] = "ARCHIVE_COMMITTED"
        if conflict == "terminal":
            changed["record"]["certificate_id"] = "sha256:" + "9" * 64
        else:
            events = [event for event in events if event["event_type"] != "ARCHIVE_PREPARED"]
    events.append(changed)
    _write_events(case.service, events)
    journal_before = case.service.journal_file.read_bytes()
    receipt = case.reopen().digest_and_archive()
    _assert_custody_refusal(receipt)
    assert case.service.journal_file.read_bytes() == journal_before
    assert not case.service.manifest_file.exists()
    assert _bytes(case.cold) == case.original
    assert len(case.pending()) == 1


@pytest.mark.parametrize("relative", ["intelligence_community/nara/historical/control", "intelligence_community/odni/migrations/control",
                                     "intelligence_community/odni/migration/control", "intelligence_community/nara"])
def test_protected_historical_custody_cannot_be_moved(tmp_path: Path, relative: str) -> None:
    source = tmp_path / relative
    original = _bundle(source)
    collector = DurableIntelligenceCollector(tmp_path)
    collector.collect(source, outcome="COMPOSTED", origin="test", producer_id="omega_woland")
    service = _service(tmp_path)
    receipt = service.digest_and_archive()
    _assert_custody_refusal(receipt)
    assert len(collector.pending_work()) == 1
    # Service projections may be siblings below intelligence_community/nara, but each sealed source byte stays put.
    assert all((source / name).read_bytes() == raw for name, raw in original.items())
    assert not service.manifest_file.exists()
    assert not [event for event in _events(service) if event["event_type"] == "ARCHIVE_PREPARED"]


def _framed_digest(domain: str, payload: bytes) -> str:
    encoded = domain.encode("utf-8")
    framed = len(encoded).to_bytes(4, "big") + encoded + len(payload).to_bytes(8, "big") + payload
    return "sha256:" + hashlib.sha256(framed).hexdigest()


def _independent_manifest(files: Mapping[str, bytes], locator: str) -> dict[str, Any]:
    entries = []
    manifest = len(files).to_bytes(4, "big")
    for name in sorted(files, key=lambda value: value.encode("utf-8")):
        path = name.encode("utf-8")
        raw = files[name]
        digest = hashlib.sha256(raw).digest()
        manifest += len(path).to_bytes(4, "big") + path + len(raw).to_bytes(8, "big") + digest
        entries.append({"path": name, "size_bytes": len(raw), "sha256": "sha256:" + digest.hex()})
    manifest_id = _framed_digest("omega.intelligence.framed-manifest.v1", manifest)
    source = b""
    for field in ("omega_woland", "run_bundle", locator, manifest_id):
        encoded = field.encode("utf-8")
        source += len(encoded).to_bytes(4, "big") + encoded
    return {
        "schema_version": "omega.intelligence.source-manifest.v1",
        "source_id": _framed_digest("omega.intelligence.source-id.v1", source),
        "producer_id": "omega_woland",
        "source_class": "run_bundle",
        "source_locator": locator,
        "manifest_sha256": manifest_id,
        "entries": entries,
        "authority_effect": "None",
    }


def test_native_service_archive_and_restart_match_independent_framing(
    tmp_path: Path, record_property: Callable[[str, object], None]
) -> None:
    configured = os.environ.get("OMEGA_SYMBOL_GAME_HOST")
    expected_hash = os.environ.get("OMEGA_INTELLIGENCE_TEST_HOST_SHA256", "").lower()
    assert configured, "Set OMEGA_SYMBOL_GAME_HOST to the explicitly selected existing binary"
    assert len(expected_hash) == 64, "Set OMEGA_INTELLIGENCE_TEST_HOST_SHA256 to its reviewed SHA256"
    binary = Path(configured).resolve(strict=True)
    assert hashlib.sha256(binary.read_bytes()).hexdigest() == expected_hash
    record_property("native_host_path", str(binary))
    record_property("native_host_sha256", expected_hash)
    record_property("native_evidence_scope", "existing binary; not a current-candidate build")
    lifecycle = NativeIntelligenceLifecycle(RustSymbolGameHost(binary=binary))
    hot = tmp_path / "intelligence_community/darpa/woland/runs/native-recovery-control"
    original = _bundle(hot)
    expected = _independent_manifest(original, hot.relative_to(tmp_path).as_posix())
    collector = DurableIntelligenceCollector(tmp_path)
    collector.collect(hot, outcome="COMPOSTED", origin="woland", producer_id="omega_woland")
    first = digest_and_archive_intelligence(tmp_path, lifecycle=lifecycle, collection=collector, native_support=DefaultNativeOperationPort())
    assert first.errors == []
    assert first.blocked == []
    assert first.total_runs_archived == 1
    record = first.records[0]
    assert record.source_id == expected["source_id"]
    assert record.evidence_sha256 == expected["manifest_sha256"]
    assert record.digestion_state == "DISCHARGED"
    assert record.authority_effect == "None"
    assert not hot.exists()
    cold = tmp_path / record.archive_path
    assert _bytes(cold) == original
    assert collector.pending_work() == []
    service = _service(tmp_path, lifecycle)
    source_manifest = service.source_manifest_root / f"{record.source_id.removeprefix('sha256:')}.json"
    assert _json(source_manifest) == expected
    evaluated = [event for event in _events(service) if event["event_type"] == "LIFECYCLE_EVALUATED"]
    assert evaluated[0]["decision"]["state"] == "DISCHARGED"
    assert evaluated[0]["decision"]["certificate"]["kind"] == "DISCHARGE"
    projection_before = _json(service.manifest_file)["archived_sources"]
    journal_before = service.journal_file.read_bytes()
    service.manifest_file.unlink()
    collector.collect(hot, outcome="REFUSED", origin="woland", producer_id="omega_woland")
    assert len(collector.pending_work()) == 1
    reopened = digest_and_archive_intelligence(
        tmp_path, lifecycle=NativeIntelligenceLifecycle(RustSymbolGameHost(binary=binary)),
        collection=DurableIntelligenceCollector(tmp_path),
        native_support=DefaultNativeOperationPort(),
    )
    assert reopened.errors == []
    assert reopened.blocked == []
    assert reopened.total_runs_archived == 0
    assert _json(service.manifest_file)["archived_sources"] == projection_before
    assert service.journal_file.read_bytes() == journal_before
    assert collector.pending_work() == []
    assert _bytes(cold) == original
    assert _json(source_manifest) == expected
    assert hashlib.sha256(binary.read_bytes()).hexdigest() == expected_hash
