"""Scoped native lifecycle controls on scratch bytes. AuthorityEffect: None."""

from __future__ import annotations

import hashlib
import json
import os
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
from anomalon.omega_engine.operations.infrastructure.intelligence_digestion.routed_pharmacy import (
    build_routed_pharmacy_seeder,
    routed_catalog_path,
)
from anomalon.omega_engine.operations.tests.intelligence_digestion.test_digestion_service import (
    _write_bundle,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.intelligence_digestion import digestion_service
from omega_engine_woland.use_cases.intelligence_digestion.digestion_service import (
    IntelligenceDigestionService,
)

FINDING = "missing exact receipt digest in transfer"


def _digest(raw: bytes) -> str:
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def _certificate_id(certificate: dict[str, Any]) -> str:
    material = {k: v for k, v in certificate.items() if k not in {"certificate_id", "authority_effect"}}
    raw = json.dumps(material, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()
    domain = b"omega.intelligence.lifecycle-certificate.v2"
    return _digest(len(domain).to_bytes(4, "big") + domain + len(raw).to_bytes(8, "big") + raw)


@pytest.fixture
def native(record_property):
    configured = os.environ.get("OMEGA_SYMBOL_GAME_HOST")
    expected = os.environ.get("OMEGA_INTELLIGENCE_TEST_HOST_SHA256", "").lower()
    assert configured, "Select the native host explicitly"
    assert len(expected) == 64, "Pin the selected host SHA256 explicitly"
    binary = Path(configured).resolve(strict=True)
    assert hashlib.sha256(binary.read_bytes()).hexdigest() == expected
    record_property("native_host_path", str(binary))
    record_property("native_host_sha256", expected)
    yield NativeIntelligenceLifecycle(RustSymbolGameHost(binary=binary))
    assert hashlib.sha256(binary.read_bytes()).hexdigest() == expected


def _service(root: Path, native, seeder_factory=build_routed_pharmacy_seeder):
    return IntelligenceDigestionService(
        root, lifecycle=native, collection=DurableIntelligenceCollector(root),
        intelligence_path=intelligence_path,
        source_locator=partial(intelligence_source_locator, root),
        resolve_source_directory=partial(resolve_source_directory, root),
        antibodies_dir=routed_catalog_path(root).parent, seeder_factory=seeder_factory,
        native_support=DefaultNativeOperationPort(),
    )


def _snapshot(root: Path) -> dict[str, bytes]:
    return {p.relative_to(root).as_posix(): p.read_bytes() for p in root.rglob("*") if p.is_file()}


def _events(service) -> list[dict[str, Any]]:
    return [json.loads(line) for line in service.journal_file.read_text(encoding="utf-8").splitlines()]


def _decision(service) -> dict[str, Any]:
    return [e["decision"] for e in _events(service) if e["event_type"] == "LIFECYCLE_EVALUATED"][-1]


def _queue(root: Path, name: str, *, defects=None):
    hot = root / "intelligence_community/darpa/woland/runs" / name
    _write_bundle(hot, defects=defects)
    collector = DurableIntelligenceCollector(root)
    collector.collect(hot, outcome="COMPOSTED", origin="woland", producer_id="omega_woland")
    return hot, collector


@pytest.mark.parametrize("invalid", ["started", "malformed"])
def test_native_incomplete_source_stays_hot(tmp_path, native, invalid):
    hot, collector = _queue(tmp_path, invalid)
    if invalid == "started":
        for path in hot.iterdir():
            path.unlink()
        (hot / "trace.jsonl").write_bytes(b'{"event":"started"}\n')
    else:
        (hot / "receipt.json").write_bytes(b"{not-json")
    original = _snapshot(hot)
    service = _service(tmp_path, native)
    result = service.digest_and_archive()
    assert result.total_runs_archived == 0
    assert _decision(service)["state"] == "BLOCKED"
    assert _snapshot(hot) == original
    assert len(collector.pending_work()) == 1
    assert not [e for e in _events(service) if e["event_type"] == "ARCHIVE_COMMITTED"]


def test_native_clean_source_discharges_with_exact_cold_bytes(tmp_path, native):
    hot, collector = _queue(tmp_path, "clean")
    original = _snapshot(hot)
    service = _service(tmp_path, native)
    result = service.digest_and_archive()
    assert result.errors == [] and result.blocked == []
    assert result.total_runs_archived == 1
    certificate = _decision(service)["certificate"]
    assert certificate["kind"] == "DISCHARGE"
    assert certificate["schema_version"] == "omega.intelligence.lifecycle-certificate.v2"
    assert certificate["transfer_bindings"] == []
    assert certificate["certificate_id"] == _certificate_id(certificate)
    assert _snapshot(tmp_path / result.records[0].archive_path) == original
    assert not hot.exists() and collector.pending_work() == []


def _tampered_factory(mode: str):
    def factory(root: Path):
        seeder = build_routed_pharmacy_seeder(root)
        farm = seeder.farm_antibodies_from_defects

        def tamper(defects, *, run_id, task_id):
            antibodies = farm(defects, run_id=run_id, task_id=task_id)
            for antibody in antibodies:
                path = seeder.get_antibody_path(antibody.antibody_id)
                value = json.loads(path.read_bytes())
                if mode == "malformed":
                    raw = b"{bad-json"
                elif mode == "duplicate":
                    raw = json.dumps(value).replace('"pharmacy_status":', '"pharmacy_status":"admitted","pharmacy_status":').encode()
                elif mode == "nonfinite":
                    value["times_seen"] = float("nan")
                    raw = json.dumps(value).encode()
                elif mode == "nonobject":
                    raw = b"[]"
                else:
                    if mode == "missing":
                        del value["source_task_id"]
                    else:
                        value[mode] = "transplanted"
                    raw = json.dumps(value).encode()
                path.write_bytes(raw)
            return antibodies

        seeder.farm_antibodies_from_defects = tamper
        return seeder
    return factory


@pytest.mark.parametrize("mode", [
    "antibody_id", "target_pattern", "pharmacy_status", "authority_effect",
    "source_run_id", "source_task_id", "malformed", "duplicate", "nonfinite", "nonobject", "missing",
])
def test_native_refuses_transplanted_or_invalid_candidate(tmp_path, native, mode):
    hot, collector = _queue(tmp_path, "target-control", defects=[FINDING])
    original = _snapshot(hot)
    service = _service(tmp_path, native, _tampered_factory(mode))
    result = service.digest_and_archive()
    assert result.total_runs_archived == 0
    decision = _decision(service)
    assert decision["state"] == "EXTRACTED"
    assert "FINDINGS_PENDING_TRANSFER" in {r["code"] for r in decision["residuals"]}
    assert any("FINDING_DESTINATION_INVALID:" in warning for warning in result.warnings)
    assert _snapshot(hot) == original and len(collector.pending_work()) == 1
    assert not list(service.transfer_root.glob("*.json"))
    assert not [e for e in _events(service) if e["event_type"] == "ARCHIVE_COMMITTED"]
    if mode == "target_pattern":
        recovered = _service(tmp_path, native).digest_and_archive()
        assert recovered.errors == [] and recovered.blocked == []
        assert recovered.total_runs_archived == 1
        assert recovered.records[0].digestion_state == "ABSORBED"
        assert _snapshot(tmp_path / recovered.records[0].archive_path) == original
        assert collector.pending_work() == []


def test_native_candidate_revisions_survive_later_source_observation(tmp_path, native):
    revisions = []
    for name in ("first", "second"):
        hot, collector = _queue(tmp_path, name, defects=[FINDING])
        original = _snapshot(hot)
        service = _service(tmp_path, native)
        result = service.digest_and_archive()
        assert result.errors == [] and result.blocked == []
        assert result.total_runs_archived == 1
        record = result.records[0]
        assert record.digestion_state == "ABSORBED"
        assert _snapshot(tmp_path / record.archive_path) == original
        assert collector.pending_work() == []
        persisted = json.loads((service.transfer_root / (record.source_id[7:] + ".json")).read_bytes())
        transfer = persisted["transfers"][0]
        raw = (tmp_path / transfer["target_revision_locator"]).read_bytes()
        assert _digest(raw) == transfer["target_revision"] == transfer["acknowledgement_ref"]
        payload = json.loads(raw)
        assert payload["target_pattern"] == FINDING
        assert payload["source_run_id"] == name
        assert payload["source_task_id"] == "digestion:" + record.source_id
        assert payload["pharmacy_status"] == "candidate" and payload["authority_effect"] == "None"
        certificate = _decision(service)["certificate"]
        assert certificate["kind"] == "ABSORPTION"
        assert certificate["certificate_id"] == _certificate_id(certificate)
        finding_id = "finding:" + _digest(FINDING.encode())
        assert certificate["open_obligation_finding_ids"] == [finding_id]
        binding = certificate["transfer_bindings"][0]
        assert binding["finding_id"] == finding_id
        for field in ("destination_id", "target_revision", "acknowledgement_ref", "kind"):
            assert binding[field] == transfer[field]
        revisions.append((tmp_path / transfer["target_revision_locator"], raw))
    assert revisions[0][0] != revisions[1][0]
    assert all(path.read_bytes() == raw for path, raw in revisions)


def _prepared_native(root, native, monkeypatch, fault_point):
    hot, collector = _queue(root, "native-recovery")
    original = _snapshot(hot)
    service = _service(root, native)

    def fail(*args, **kwargs):
        raise OSError("injected archive boundary failure")

    append = service._append_journal

    def fail_commit(event_type, **payload):
        if event_type == "ARCHIVE_COMMITTED":
            fail()
        return append(event_type, **payload)

    with monkeypatch.context() as fault:
        if fault_point == "before_move":
            fault.setattr(digestion_service.shutil, "move", fail)
        elif fault_point == "after_move":
            fault.setattr(service, "_write_manifest", fail)
        else:
            fault.setattr(service, "_append_journal", fail_commit)
        result = service.digest_and_archive()
    assert result.errors and result.total_runs_archived == 0
    assert len(collector.pending_work()) == 1
    prepared = [e for e in _events(service) if e["event_type"] == "ARCHIVE_PREPARED"]
    assert len(prepared) == 1
    record = prepared[0]["record"]
    cold = root / record["archive_path"]
    assert _snapshot(hot if fault_point == "before_move" else cold) == original
    assert not [e for e in _events(service) if e["event_type"] in {"ARCHIVE_COMMITTED", "ARCHIVE_RECOVERED"}]
    return service, collector, hot, cold, record, original


@pytest.mark.parametrize("fault_point", ["before_move", "after_move", "commit_event"])
def test_native_recovery_fault_boundaries_are_idempotent(tmp_path, native, monkeypatch, fault_point):
    service, collector, hot, cold, record, original = _prepared_native(tmp_path, native, monkeypatch, fault_point)
    recovered = _service(tmp_path, native).digest_and_archive()
    assert recovered.errors == [] and recovered.blocked == []
    assert not hot.exists() and _snapshot(cold) == original
    assert collector.pending_work() == []
    assert json.loads(service.manifest_file.read_bytes())["archived_sources"] == {record["source_id"]: record}
    terminals = [e for e in _events(service) if e["event_type"] in {"ARCHIVE_COMMITTED", "ARCHIVE_RECOVERED"}]
    assert len(terminals) == 1
    journal = service.journal_file.read_bytes()
    again = _service(tmp_path, native).digest_and_archive()
    assert again.errors == [] and again.total_runs_archived == 0
    assert service.journal_file.read_bytes() == journal and _snapshot(cold) == original


@pytest.mark.parametrize("failure", ["manifest", "host"])
def test_native_recovery_refusal_preserves_bytes_until_restored(tmp_path, native, monkeypatch, failure):
    service, collector, hot, cold, record, original = _prepared_native(tmp_path, native, monkeypatch, "after_move")
    manifest = service.source_manifest_root / (record["source_id"][7:] + ".json")
    retained = manifest.read_bytes()
    selected = native
    if failure == "manifest":
        manifest.write_bytes(b"{invalid-retained-manifest")
    else:
        selected = NativeIntelligenceLifecycle(RustSymbolGameHost(binary=tmp_path / "missing.exe"))
    result = _service(tmp_path, selected).digest_and_archive()
    assert result.errors and result.total_runs_archived == 0
    assert not hot.exists() and _snapshot(cold) == original
    assert len(collector.pending_work()) == 1
    assert not service.manifest_file.exists()
    assert not [e for e in _events(service) if e["event_type"] == "ARCHIVE_RECOVERED"]
    if failure == "manifest":
        assert manifest.read_bytes() == b"{invalid-retained-manifest"
        manifest.write_bytes(retained)
    recovered = _service(tmp_path, native).digest_and_archive()
    assert recovered.errors == [] and collector.pending_work() == []
    assert _snapshot(cold) == original and manifest.read_bytes() == retained


@pytest.mark.parametrize("change,cold,disposal,residual", [
    ({}, True, True, None),
    ({"digestion_state": "ABSORBED"}, True, False, "TRANSFERRED_OPEN_OBLIGATIONS_RETAIN_REQUIRED_EVIDENCE"),
    ({"active_lease": True}, False, False, "ACTIVE_LEASE_RETAINS_SOURCE"),
    ({"evidence_reachable": False}, False, False, "EVIDENCE_REACHABILITY_UNVERIFIED"),
    ({"holds": ["human-hold"]}, True, False, "RETENTION_HOLD_ACTIVE"),
    ({"dependency_refs": ["still-needed"]}, True, False, "DEPENDENCY_REFERENCES_RETAIN_SOURCE"),
    ({"grace_elapsed": False}, True, False, "RETENTION_GRACE_NOT_ELAPSED"),
])
def test_native_retention_fences_are_decisions_without_deletion(tmp_path, native, change, cold, disposal, residual):
    evidence = tmp_path / "retained-evidence.bin"
    evidence.write_bytes(b"Retain these bytes even when disposal is eligible.")
    before = evidence.read_bytes()
    request = {"digestion_state": "DISCHARGED", "storage_state": "HOT", "active_lease": False,
               "evidence_reachable": True, "holds": [], "dependency_refs": [], "grace_elapsed": True}
    decision = native.evaluate_retention({**request, **change})
    assert decision["cold_eligible"] is cold
    assert decision["disposal_eligible"] is disposal
    assert decision["target_storage_state"] == ("DISPOSAL_ELIGIBLE" if disposal else "COLD" if cold else "HOT")
    assert decision["authority_effect"] == "None"
    if residual:
        assert residual in decision["residuals"]
    assert evidence.read_bytes() == before
