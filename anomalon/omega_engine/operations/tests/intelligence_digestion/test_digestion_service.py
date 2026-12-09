"""Focused lifecycle-boundary tests for intelligence digestion.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import shutil
from pathlib import Path
from types import SimpleNamespace
from typing import Any

from omega_engine_epistemic_immune_system.domain.pharmacy_catalog import (
    PharmacyCatalogRepository,
)
from omega_engine_epistemic_immune_system.infrastructure.pharmacy_writer import (
    filesystem_catalog_bytes,
)
from anomalon.omega_engine.os.adapters.intelligence_custody.ic_routing import (
    intelligence_path,
)
from anomalon.omega_engine.operations.infrastructure.intelligence_digestion import (
    DurableIntelligenceCollector,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.intelligence_digestion.digestion_service import (
    IntelligenceDigestionService,
)


def _digest(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


class _Lifecycle:
    """Test double: native crate tests own the real transition predicate."""

    def __init__(self) -> None:
        self.requests: list[dict[str, Any]] = []

    def seal_manifest(self, request: dict[str, Any]) -> dict[str, Any]:
        material = json.dumps(request, sort_keys=True, separators=(",", ":")).encode("utf-8")
        digest = hashlib.sha256(material).hexdigest()
        return {
            "schema_version": "omega.intelligence.source-manifest.v1",
            "source_id": "sha256:"
            + hashlib.sha256((request["source_locator"] + digest).encode("utf-8")).hexdigest(),
            "producer_id": request["producer_id"],
            "source_class": request["source_class"],
            "source_locator": request["source_locator"],
            "manifest_sha256": "sha256:" + digest,
            "entries": request["entries"],
            "authority_effect": "None",
        }

    def evaluate_lifecycle(self, request: dict[str, Any]) -> dict[str, Any]:
        self.requests.append(request)
        extraction = request["extraction"]
        if extraction["parse_residuals"]:
            return {"state": "BLOCKED", "archive_eligible": False, "residuals": []}
        if extraction["coverage_gaps"] or not extraction["complete"]:
            return {"state": "EXTRACTED", "archive_eligible": False, "residuals": []}
        pending = [row for row in request["findings"] if "transfer" not in row]
        if pending:
            return {"state": "EXTRACTED", "archive_eligible": False, "residuals": []}
        if request["findings"]:
            return {
                "state": "ABSORBED",
                "archive_eligible": True,
                "residuals": [],
                "certificate": {"certificate_id": "sha256:" + "1" * 64},
            }
        return {
            "state": "DISCHARGED",
            "archive_eligible": True,
            "residuals": [],
            "certificate": {"certificate_id": "sha256:" + "2" * 64},
        }

    def evaluate_retention(self, request: dict[str, Any]) -> dict[str, Any]:
        return request


class _Seeder:
    def __init__(self, root: Path, *, fail: bool = False) -> None:
        self.root = root
        self.fail = fail

    def farm_antibodies_from_defects(
        self, defects: list[str], *, run_id: str, task_id: str
    ) -> list[SimpleNamespace]:
        if self.fail:
            raise RuntimeError("farm failed")
        directory = PharmacyCatalogRepository.catalog_path(
            self.root, filesystem_catalog_bytes
        ).parent
        directory.mkdir(parents=True, exist_ok=True)
        result = []
        for defect in defects:
            antibody_id = "ab_" + hashlib.sha256(defect.encode("utf-8")).hexdigest()[:12]
            payload = {
                "antibody_id": antibody_id,
                "target_pattern": defect,
                "pharmacy_status": "candidate",
                "authority_effect": "None",
                "source_run_id": run_id,
                "source_task_id": task_id,
            }
            (directory / f"{antibody_id}.json").write_text(
                json.dumps(payload, sort_keys=True), encoding="utf-8"
            )
            result.append(SimpleNamespace(antibody_id=antibody_id, target_pattern=defect))
        return result


def _seeder_factory(*, fail: bool = False):
    return lambda root: _Seeder(root, fail=fail)


def _write_bundle(directory: Path, *, defects: list[str] | None = None) -> None:
    directory.mkdir(parents=True, exist_ok=True)
    novella = b"A bounded witness.\n"
    tape = b'{"event":"sealed"}\n'
    summary = json.dumps({"failure_modes": list(defects or [])}, sort_keys=True).encode("utf-8")
    (directory / "novella.md").write_bytes(novella)
    (directory / "dda_actions.jsonl").write_bytes(tape)
    (directory / "ddc.jsonl").write_bytes(tape)
    (directory / "summary.json").write_bytes(summary)
    receipt = {
        "novella_sha256": _digest(novella),
        "dda_actions_sha256": _digest(tape),
        "ddc_sha256": _digest(tape),
        "summary_sha256": _digest(summary),
        "failure_modes": list(defects or []),
    }
    (directory / "receipt.json").write_text(json.dumps(receipt, sort_keys=True), encoding="utf-8")


def _service(
    tmp_path: Path, lifecycle: _Lifecycle, *, fail_seeder: bool = False
) -> IntelligenceDigestionService:
    return IntelligenceDigestionService(
        tmp_path, lifecycle=lifecycle, seeder_factory=_seeder_factory(fail=fail_seeder)
    , native_support=DefaultNativeOperationPort())


def test_empty_estate_writes_only_the_archive_projection(tmp_path: Path) -> None:
    service = _service(tmp_path, _Lifecycle())
    receipt = service.digest_and_archive()
    assert receipt.total_runs_examined == 0
    assert receipt.total_runs_archived == 0
    assert receipt.authority_effect == "None"
    assert not intelligence_path(
        tmp_path, "_intelligence/archive/digested_runs/archive_manifest.json"
    ).exists()


def test_started_trace_cannot_be_archived(tmp_path: Path) -> None:
    run_dir = intelligence_path(tmp_path, "_intelligence/_woland/runs/live")
    run_dir.mkdir(parents=True)
    (run_dir / "trace.jsonl").write_text('{"event":"started"}\n', encoding="utf-8")

    receipt = _service(tmp_path, _Lifecycle()).digest_and_archive()

    assert receipt.total_runs_examined == 1
    assert receipt.total_runs_archived == 0
    assert run_dir.is_dir()
    assert receipt.blocked[0].state == "BLOCKED"


def test_malformed_receipt_remains_active_with_a_parse_residual(tmp_path: Path) -> None:
    run_dir = intelligence_path(tmp_path, "_intelligence/_woland/runs/malformed")
    _write_bundle(run_dir)
    (run_dir / "receipt.json").write_text("{not-json", encoding="utf-8")

    receipt = _service(tmp_path, _Lifecycle()).digest_and_archive()

    assert receipt.total_runs_archived == 0
    assert run_dir.is_dir()
    assert receipt.blocked[0].state == "BLOCKED"


def test_sealed_clean_bundle_discharges_and_uses_source_identity(tmp_path: Path) -> None:
    run_dir = intelligence_path(tmp_path, "_intelligence/_woland/runs/run_test_001")
    _write_bundle(run_dir)

    receipt = _service(tmp_path, _Lifecycle()).digest_and_archive()

    assert receipt.total_runs_archived == 1
    record = receipt.records[0]
    assert record.status == "DISCHARGED"
    assert record.storage_state == "COLD"
    assert record.source_id.startswith("sha256:")
    assert not run_dir.exists()
    assert (tmp_path / record.archive_path / "receipt.json").is_file()
    manifest = json.loads(
        intelligence_path(
            tmp_path, "_intelligence/archive/digested_runs/archive_manifest.json"
        ).read_text(encoding="utf-8")
    )
    assert record.source_id in manifest["archived_sources"]


def test_defect_transfer_becomes_absorbed_open_obligation(tmp_path: Path) -> None:
    run_dir = intelligence_path(tmp_path, "_intelligence/_woland/runs/defect")
    _write_bundle(run_dir, defects=["defect:test_failure:alpha"])

    receipt = _service(tmp_path, _Lifecycle()).digest_and_archive()

    assert receipt.total_runs_archived == 1
    assert receipt.records[0].status == "ABSORBED"
    transfers = list(intelligence_path(tmp_path, "_intelligence/oeos/transfers").glob("*.json"))
    assert len(transfers) == 1
    transfer = json.loads(transfers[0].read_text(encoding="utf-8"))
    assert transfer["transfers"][0]["kind"] == "CANDIDATE_ANTIBODY_OPEN_OBLIGATION"


def test_collected_source_work_retires_only_after_archive(tmp_path: Path) -> None:
    run_dir = intelligence_path(tmp_path, "_intelligence/_woland/runs/collected")
    _write_bundle(run_dir)
    collector = DurableIntelligenceCollector(tmp_path)
    assert collector.database == intelligence_path(
        tmp_path, "_intelligence/oeos/snapshots/intelligence_state.sqlite3"
    )
    collector.collect(
        run_dir,
        outcome="COMPOSTED",
        origin="woland",
        producer_id="omega_woland",
    )
    service = IntelligenceDigestionService(
        tmp_path,
        lifecycle=_Lifecycle(),
        collection=collector,
        seeder_factory=_seeder_factory(),
        native_support=DefaultNativeOperationPort(),
    )

    receipt = service.digest_and_archive()

    assert receipt.total_runs_archived == 1
    assert collector.pending_work() == []


def test_restored_archived_source_stays_pending_while_the_hot_copy_remains(
    tmp_path: Path,
) -> None:
    run_dir = intelligence_path(tmp_path, "_intelligence/_woland/runs/restored")
    _write_bundle(run_dir)
    collector = DurableIntelligenceCollector(tmp_path)
    collector.collect(
        run_dir,
        outcome="COMPOSTED",
        origin="woland",
        producer_id="omega_woland",
    )
    service = IntelligenceDigestionService(
        tmp_path,
        lifecycle=_Lifecycle(),
        collection=collector,
        seeder_factory=_seeder_factory(),
        native_support=DefaultNativeOperationPort(),
    )

    first = service.digest_and_archive()

    assert first.total_runs_archived == 1
    assert not run_dir.exists()
    archive_dir = tmp_path / first.records[0].archive_path
    shutil.copytree(archive_dir, run_dir)
    created = collector.collect(
        run_dir,
        outcome="REFUSED",
        origin="woland",
        producer_id="omega_woland",
    )
    assert created.created is True

    second = service.digest_and_archive()

    assert second.total_runs_archived == 0
    assert run_dir.is_dir()
    assert second.blocked[0].state == "BLOCKED"
    assert second.blocked[0].residuals == ["ARCHIVE_ALREADY_REGISTERED_SOURCE_STILL_PRESENT"]
    pending = collector.pending_work()
    assert len(pending) == 1
    assert pending[0]["last_lifecycle_state"] == "BLOCKED"
    assert "ARCHIVE_ALREADY_REGISTERED_SOURCE_STILL_PRESENT" in pending[0]["last_detail_json"]


def test_later_collection_of_a_missing_archived_source_still_retires(tmp_path: Path) -> None:
    run_dir = intelligence_path(tmp_path, "_intelligence/_woland/runs/gone")
    _write_bundle(run_dir)
    collector = DurableIntelligenceCollector(tmp_path)
    collector.collect(
        run_dir,
        outcome="COMPOSTED",
        origin="woland",
        producer_id="omega_woland",
    )
    service = IntelligenceDigestionService(
        tmp_path,
        lifecycle=_Lifecycle(),
        collection=collector,
        seeder_factory=_seeder_factory(),
        native_support=DefaultNativeOperationPort(),
    )

    first = service.digest_and_archive()

    assert first.total_runs_archived == 1
    assert not run_dir.exists()
    collector.collect(
        run_dir,
        outcome="REFUSED",
        origin="woland",
        producer_id="omega_woland",
    )
    assert len(collector.pending_work()) == 1

    second = service.digest_and_archive()

    assert second.total_runs_archived == 0
    assert second.blocked == []
    assert collector.pending_work() == []


def test_failed_transfer_cannot_archive_the_source(tmp_path: Path) -> None:
    run_dir = intelligence_path(tmp_path, "_intelligence/_woland/runs/blocked")
    _write_bundle(run_dir, defects=["defect:test_failure:alpha"])

    receipt = _service(tmp_path, _Lifecycle(), fail_seeder=True).digest_and_archive()

    assert receipt.total_runs_archived == 0
    assert run_dir.is_dir()
    assert receipt.blocked[0].state == "EXTRACTED"
    assert any(item.startswith("DEFECT_TRANSFER_FAILED") for item in receipt.warnings)


def test_same_run_name_in_two_queues_never_overwrites_a_manifest_record(tmp_path: Path) -> None:
    _write_bundle(intelligence_path(tmp_path, "_intelligence/_woland/runs/same_run"))
    _write_bundle(intelligence_path(tmp_path, "_intelligence/symbol_game/runs/same_run"))

    receipt = _service(tmp_path, _Lifecycle()).digest_and_archive()

    assert receipt.total_runs_archived == 2
    assert len({record.source_id for record in receipt.records}) == 2
    assert len({record.archive_path for record in receipt.records}) == 2


def test_corrupt_archive_manifest_is_preserved_and_blocks_new_archival(tmp_path: Path) -> None:
    run_dir = intelligence_path(tmp_path, "_intelligence/_woland/runs/valid")
    _write_bundle(run_dir)
    manifest = intelligence_path(
        tmp_path, "_intelligence/archive/digested_runs/archive_manifest.json"
    )
    manifest.parent.mkdir(parents=True)
    manifest.write_text("{broken", encoding="utf-8")

    receipt = _service(tmp_path, _Lifecycle()).digest_and_archive()

    assert receipt.total_runs_archived == 0
    assert run_dir.is_dir()
    assert manifest.read_text(encoding="utf-8") == "{broken"
    assert receipt.errors[0].startswith("ARCHIVE_MANIFEST_UNREADABLE")
    recovery_projection = manifest.with_name("archive_manifest.recovered.json")
    assert json.loads(recovery_projection.read_text(encoding="utf-8"))["recovery_mode"] == (
        "DERIVED_FROM_ARCHIVE_JOURNAL"
    )


def test_research_envelope_with_coda_defects_absorbs(tmp_path: Path) -> None:
    task_dir = intelligence_path(tmp_path, "_intelligence/research/runs/research_task_001")
    task_dir.mkdir(parents=True)
    envelope = {
        "task_id": "research_task_001",
        "coda_evaluation": {
            "layer_records": [
                {
                    "layer_id": "L1",
                    "defect_mass": "1",
                    "diagnostic": "unhedged assertion in layer 1",
                }
            ],
            "firewall_decision": "Reject",
        },
    }
    (task_dir / "research_evidence_envelope.json").write_text(
        json.dumps(envelope), encoding="utf-8"
    )

    receipt = _service(tmp_path, _Lifecycle()).digest_and_archive()

    assert receipt.total_runs_archived == 1
    record = receipt.records[0]
    assert record.status == "ABSORBED"
    assert record.defects_count == 2
    assert "coda_firewall:Reject" in record.defects_extracted
    assert not task_dir.exists()
    assert (tmp_path / record.archive_path / "research_evidence_envelope.json").is_file()


def test_research_run_verified_discharges(tmp_path: Path) -> None:
    run_dir = intelligence_path(tmp_path, "_intelligence/research/runs/PFP_20261007_SN09_02")
    run_dir.mkdir(parents=True)
    summary = {
        "disposition": "Verified",
        "residual_ids": [],
        "oeeis_candidates": [],
    }
    (run_dir / "summary.json").write_text(json.dumps(summary), encoding="utf-8")

    receipt = _service(tmp_path, _Lifecycle()).digest_and_archive()

    assert receipt.total_runs_archived == 1
    record = receipt.records[0]
    assert record.status == "DISCHARGED"
    assert record.defects_count == 0
    assert not run_dir.exists()
    assert (tmp_path / record.archive_path / "summary.json").is_file()


def test_omc_dag_jsonl_digestion_with_defects(tmp_path: Path) -> None:
    omc_dir = intelligence_path(tmp_path, "_intelligence/omc_dags")
    omc_dir.mkdir(parents=True)
    report_file = omc_dir / "omc_report_000.jsonl"
    line = json.dumps(
        {
            "decisive_blockers": ["unhedged_limit_assertion"],
            "natural_science_gates": {"LIMIT_HONESTY": "FAIL"},
            "verdict": "NO_GO",
        }
    )
    report_file.write_text(line + "\n", encoding="utf-8")

    receipt = _service(tmp_path, _Lifecycle()).digest_and_archive()

    assert receipt.total_runs_archived == 1
    record = receipt.records[0]
    assert record.status == "ABSORBED"
    assert "decisive_blocker:unhedged_limit_assertion" in record.defects_extracted
    assert "gate_failure:LIMIT_HONESTY:FAIL" in record.defects_extracted
    assert not report_file.exists()
    assert (tmp_path / record.archive_path / "omc_report_000.jsonl").is_file()


def test_omega_paper_review_receipt_clean_discharges(tmp_path: Path) -> None:
    reviews_dir = intelligence_path(tmp_path, "_intelligence/omega_paper_reviews")
    reviews_dir.mkdir(parents=True)
    receipt_file = reviews_dir / "review_001.json"
    content = {
        "status": "PASS",
        "stages": [
            {"stage_name": "lint", "status": "PASS", "errors": []},
            {"stage_name": "proof_audit", "status": "PASS", "errors": []},
        ],
    }
    receipt_file.write_text(json.dumps(content), encoding="utf-8")

    receipt = _service(tmp_path, _Lifecycle()).digest_and_archive()

    assert receipt.total_runs_archived == 1
    record = receipt.records[0]
    assert record.status == "DISCHARGED"
    assert record.defects_count == 0
    assert not receipt_file.exists()
    assert (tmp_path / record.archive_path / "review_001.json").is_file()


def test_harvest_snapshots_dry_run_leaves_files_intact(tmp_path: Path) -> None:
    snap_dir = intelligence_path(tmp_path, "_intelligence/harvest/snapshots")
    snap_dir.mkdir(parents=True)
    receipt_dir = intelligence_path(tmp_path, "_intelligence/harvest")
    receipt_file = receipt_dir / "harvest_test.receipt.json"
    receipt_file.write_text(
        json.dumps({
            "receipt_id": "harvest_test_01",
            "teamwork_files_preserved": 10,
            "merkle_roots": {"antibodies": "root123"},
            "authority_effect": "None",
        }),
        encoding="utf-8",
    )

    snap_file = snap_dir / "snap_antibodies_test.json"
    snap_file.write_text(
        json.dumps({
            "snapshot_id": "snap_antibodies_test",
            "source_name": "antibodies",
            "merkle_root": "root123",
            "record_count": 1,
            "records": [{"relative_path": "ab_test_defect.json", "sha256": "abc"}],
        }),
        encoding="utf-8",
    )

    service = _service(tmp_path, _Lifecycle())
    result = service.mine_harvest_snapshots(dry_run=True)

    assert result["dry_run"] is True
    assert result["total_snapshots_examined"] == 1
    assert result["snapshots_archived_count"] == 0
    assert result["retained_receipts_count"] == 1
    assert result["categories"] == {"antibodies": 1}
    assert result["mined_antibody_references_count"] == 1

    # Files must remain intact in active directory
    assert snap_file.is_file()
    assert receipt_file.is_file()
    assert not intelligence_path(
        tmp_path, "_intelligence/archive/corpora_archive_manifest.json"
    ).exists()


def test_harvest_snapshots_digested_into_corpora_manifest_and_receipts_retained(tmp_path: Path) -> None:
    snap_dir = intelligence_path(tmp_path, "_intelligence/harvest/snapshots")
    snap_dir.mkdir(parents=True)
    receipt_dir = intelligence_path(tmp_path, "_intelligence/harvest")
    receipt_file = receipt_dir / "harvest_20260930_223820.receipt.json"
    receipt_content = json.dumps({
        "receipt_id": "harvest_20260930_223820",
        "timestamp": "2026-09-30T22:38:16.429356+00:00",
        "teamwork_files_preserved": 1495,
        "antibodies_cataloged": 67,
        "merkle_roots": {"antibodies": "root_ab_1", "teamwork": "root_tw_1"},
        "authority_effect": "None",
    })
    receipt_file.write_text(receipt_content, encoding="utf-8")

    snap_ab = snap_dir / "snap_antibodies_01.json"
    snap_ab.write_text(
        json.dumps({
            "snapshot_id": "snap_antibodies_01",
            "source_name": "antibodies",
            "merkle_root": "root_ab_1",
            "record_count": 2,
            "records": [
                {"relative_path": "ab_defect_1.json", "sha256": "hash1"},
                {"relative_path": "ab_defect_2.json", "sha256": "hash2"},
            ],
        }),
        encoding="utf-8",
    )

    snap_tw = snap_dir / "snap_teamwork_01.json"
    snap_tw.write_text(
        json.dumps({
            "snapshot_id": "snap_teamwork_01",
            "source_name": "teamwork",
            "merkle_root": "root_tw_1",
            "record_count": 1,
            "records": [
                {"relative_path": "auditor_1/handoff.md", "sha256": "hash3"},
            ],
        }),
        encoding="utf-8",
    )

    service = _service(tmp_path, _Lifecycle())
    result = service.mine_harvest_snapshots()

    assert result["dry_run"] is False
    assert result["total_snapshots_examined"] == 2
    assert result["snapshots_archived_count"] == 2
    assert result["retained_receipts_count"] == 1
    assert result["categories"] == {"antibodies": 1, "teamwork": 1}
    assert result["mined_antibody_references_count"] == 2
    assert result["mined_teamwork_sessions_count"] == 1

    # Receipts must be RETAINED in active harvest directory
    assert receipt_file.is_file(), "Harvest receipt must be retained intact in harvest directory"
    assert receipt_file.read_text(encoding="utf-8") == receipt_content

    # Snapshots must be archived to cold storage
    archive_dir = intelligence_path(tmp_path, "_intelligence/archive/harvest/snapshots")
    assert (archive_dir / "snap_antibodies_01.json").is_file()
    assert (archive_dir / "snap_teamwork_01.json").is_file()
    assert not snap_ab.exists()
    assert not snap_tw.exists()

    # Corpora manifest must be updated with harvest_snapshots
    manifest_path = intelligence_path(tmp_path, "_intelligence/archive/corpora_archive_manifest.json")
    assert manifest_path.is_file()
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert "harvest_snapshots" in manifest
    entry = manifest["harvest_snapshots"]
    assert entry["total_snapshots_examined"] == 2
    assert entry["snapshots_archived_count"] == 2
    assert entry["snapshots_archived"] == ["snap_antibodies_01.json", "snap_teamwork_01.json"]
    assert entry["total_records_indexed"] == 3
    assert sorted(entry["unique_merkle_roots"]) == ["root_ab_1", "root_tw_1"]
    assert entry["mined_antibody_references"] == ["ab_defect_1.json", "ab_defect_2.json"]
    assert len(entry["retained_receipts"]) == 1
    assert entry["retained_receipts"][0]["receipt_id"] == "harvest_20260930_223820"
    assert entry["retained_receipts"][0]["status"] == "RETAINED"

    # Idempotent re-run
    rerun_result = service.mine_harvest_snapshots()
    assert rerun_result["total_snapshots_examined"] == 2
    assert rerun_result["snapshots_archived_count"] == 2
    assert receipt_file.is_file()


