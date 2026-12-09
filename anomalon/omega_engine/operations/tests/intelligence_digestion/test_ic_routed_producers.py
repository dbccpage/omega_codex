"""Routed existing writers and readers; no migration or admission is inferred."""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from pathlib import Path

import pytest

from anomalon.omega_engine.operads.infrastructure.file_receipt_writer import (
    receipt_destination_allowed,
)
from anomalon.omega_engine.operads.domain.autopoiesis.entities import HarvestSnapshot
from anomalon.omega_engine.operads.frontend.cli import harvest_cli
from anomalon.omega_engine.operads.infrastructure.autopoiesis.file_harvest_vault import (
    FileHarvestVault,
)
from anomalon.omega_engine.operads.infrastructure.fs.governance_corpus_adapter import (
    FsGovernanceCorpusAdapter,
)
from anomalon.omega_engine.os.adapters.intelligence_custody.ic_routing import (
    intelligence_path,
    json_bytes,
)
from anomalon.omega_engine.operations.domain.rop.result import Err, Refusal
from anomalon.omega_engine.operations.infrastructure.intelligence_digestion.collection import (
    DurableIntelligenceCollector,
)
from anomalon.omega_engine.pfp.domain.ports.run_recorder import RunStream, RunTrigger
from anomalon.omega_engine.pfp.infrastructure.persistence.file_run_recorder import (
    FileRunRecorder,
)
from omega_engine_woland.infrastructure import native_bout
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.intelligence_digestion.digestion_service import (
    DigestionReceipt,
    IntelligenceDigestionService,
)


def activate(root: Path) -> None:
    """Minimal routing metadata fixture, not a migration-executor receipt."""
    control = root / "intelligence_community/odni/migration"
    control.mkdir(parents=True)
    inventory = json_bytes(
        {
            "schema": "omega.ic.inventory.v1",
            "routing_profile": "omega.ic.routes.v1",
            "repository_root": str(root.absolute()),
            "source_revision": "a" * 40,
            "repository": "dbccpage/the_symbol_game",
            "authority_effect": "None",
            "files": [],
            "directories": [],
            "destination_baseline": [],
        }
    )
    (control / "inventory.json").write_bytes(inventory)
    (control / "activation.json").write_bytes(
        json_bytes(
            {
                "schema": "omega.ic.activation.v1",
                "state": "ACTIVATED",
                "authority_effect": "None",
                "repository_root": str(root.absolute()),
                "source_revision": "a" * 40,
                "inventory_sha256": hashlib.sha256(inventory).hexdigest(),
            }
        )
    )


@pytest.mark.parametrize("active", [False, True])
def test_sealed_recorder_to_durable_queue_and_discovery(tmp_path, active):
    if active:
        activate(tmp_path)
    recorder = FileRunRecorder(tmp_path)
    opened = recorder.open_run(RunTrigger.CLI, "routing_fixture").unwrap()
    assert recorder.append(opened, RunStream.PACKETS, {"finite": True}).is_ok
    folder = Path(
        recorder.close(opened, summary={"status": "SEALED"}, report_md="bounded").unwrap()
    )
    expected = intelligence_path(tmp_path, "_intelligence/symbol_game/runs")
    assert folder.parent == expected
    receipt_bytes = (folder / "receipt.json").read_bytes()
    receipt = json.loads(receipt_bytes)
    for name, digest in receipt["files"].items():
        assert hashlib.sha256((folder / name).read_bytes()).hexdigest() == digest
    collector = DurableIntelligenceCollector(tmp_path)
    first = collector.collect(folder, outcome="SEALED", origin="cli", producer_id="symbol_game")
    reopened = DurableIntelligenceCollector(tmp_path)
    assert reopened.database == intelligence_path(
        tmp_path, "_intelligence/oeos/snapshots/intelligence_state.sqlite3"
    )
    pending = reopened.pending_work()
    assert pending[0]["source_locator"] == folder.relative_to(tmp_path).as_posix()
    assert pending[0]["work_key"] == first.work_key
    service = IntelligenceDigestionService(
        tmp_path,
        collection=reopened,
        intelligence_path=intelligence_path,
        native_support=DefaultNativeOperationPort(),
    )
    report = DigestionReceipt("fixture", "fixture", "None", 0, 0)
    discovered = service._source_work_items(report)
    assert [row.run_path for row in discovered] == [folder]
    assert discovered[0].work_keys == (first.work_key,)
    assert not report.errors
    assert (folder / "receipt.json").read_bytes() == receipt_bytes
    assert not (tmp_path / "_intelligence").exists()


def test_routed_discovery_without_queue_and_control_directories(tmp_path):
    activate(tmp_path)
    folder = tmp_path / "intelligence_community/darpa/woland/runs/bounded"
    folder.mkdir(parents=True)
    (folder / "novella.md").write_bytes(b"bounded\n")
    service = IntelligenceDigestionService(
        tmp_path, intelligence_path=intelligence_path, native_support=DefaultNativeOperationPort()
    )
    report = DigestionReceipt("fixture", "fixture", "None", 0, 0)
    assert [row.run_path for row in service._source_work_items(report)] == [folder]
    assert service.archive_root == tmp_path / "intelligence_community/nara/_archive/digested_runs"
    assert service.oeos_root == tmp_path / "intelligence_community/odni/oeos"
    assert service.antibodies_dir == tmp_path / "omega_engine_epistemic_immune_system/antibodies"
    assert not (tmp_path / "_intelligence").exists()


def test_existing_queue_locator_ids_are_not_rewritten_after_activation(tmp_path):
    collector = DurableIntelligenceCollector(tmp_path)
    original = tmp_path / "_intelligence/_woland/runs/original"
    original.mkdir(parents=True)
    first = collector.collect(
        original, outcome="REFUSE", origin="woland", producer_id="omega_woland"
    )
    old_rows = collector.pending_work()
    # Simulate a verified executor's cold DB copy; never copy a live WAL.
    with collector._connect() as connection:
        connection.execute("PRAGMA wal_checkpoint(TRUNCATE)")
    destination = tmp_path / "intelligence_community/odni/oeos/snapshots/intelligence_state.sqlite3"
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(collector.database.read_bytes())
    activate(tmp_path)
    reopened = DurableIntelligenceCollector(tmp_path)
    assert reopened.pending_work() == old_rows
    assert reopened.pending_work()[0]["event_id"] == first.event_id
    service = IntelligenceDigestionService(
        tmp_path,
        collection=reopened,
        intelligence_path=intelligence_path,
        native_support=DefaultNativeOperationPort(),
    )
    report = DigestionReceipt("fixture", "fixture", "None", 0, 0)
    discovered = service._source_work_items(report)
    assert discovered[0].run_path == original
    assert discovered[0].work_keys == (first.work_key,)


@dataclass
class Event:
    ie_id: str = "routed_event"
    ts_utc: str = "2026-10-10T00:00:00Z"


def test_harvest_cli_defaults_and_governance_read_same_routed_corpus(tmp_path, monkeypatch):
    activate(tmp_path)
    observed = []
    monkeypatch.setattr(harvest_cli, "default_repo_root", lambda: tmp_path)
    monkeypatch.setattr(
        harvest_cli.HarvestPresenter, "dispatch", lambda args: observed.append(args) or 0
    )
    assert harvest_cli.main(["status"]) == 0
    args = observed[0]
    assert args.vault_dir == tmp_path / "intelligence_community/nara/harvest"
    vault = FileHarvestVault(args.vault_dir)
    raw = b"sealed harvest source\r\n"
    digest = hashlib.sha256(raw).hexdigest()
    assert vault.put_file(raw, digest).unwrap()
    receipt = args.vault_dir / "fixture.receipt.json"
    receipt.write_bytes(b'{"authority_effect":"None"}\n')
    corpus = FsGovernanceCorpusAdapter(tmp_path).load()
    assert corpus.harvest_receipts[0].relative_path == receipt.relative_to(tmp_path).as_posix()
    assert FileHarvestVault(args.vault_dir).get_file(digest).unwrap() == raw
    assert not (tmp_path / "_intelligence").exists()


def test_harvest_reads_archived_and_active_snapshots_without_writing_archive(tmp_path):
    active = tmp_path / "intelligence_community/nara/harvest"
    archive = tmp_path / "intelligence_community/nara/_archive/harvest/snapshots"
    archive.mkdir(parents=True)
    frozen = HarvestSnapshot.create("old", "fixture", (), "2026-10-09T00:00:00Z")
    frozen_bytes = json.dumps(frozen.to_dict(), indent=2, sort_keys=True).encode()
    (archive / "old.json").write_bytes(frozen_bytes)
    vault = FileHarvestVault(active, archive_snapshots_dir=archive)
    fresh = HarvestSnapshot.create("new", "fixture", (), "2026-10-10T00:00:00Z")
    assert vault.save_snapshot(fresh).unwrap().parent == active / "snapshots"
    assert vault.list_snapshots().unwrap() == ["new", "old"]
    assert vault.get_snapshot("old").unwrap() == frozen
    assert (archive / "old.json").read_bytes() == frozen_bytes
    assert vault.save_snapshot(frozen).unwrap().parent == active / "snapshots"
    assert (archive / "old.json").read_bytes() == frozen_bytes


@pytest.mark.parametrize("active", [False, True])
def test_native_adapter_projects_one_validated_output_namespace(tmp_path, monkeypatch, active):
    if active:
        activate(tmp_path)
    observed = []

    class Host:
        def __init__(self, **kwargs):
            pass

        def invoke_runtime(self, action, payload):
            observed.append((action, payload))
            return Err(Refusal("FIXTURE_STOP", "no native execution", "test"))

    monkeypatch.setattr(native_bout, "RustSymbolGameHost", Host)
    result = native_bout.run_native_bout(
        "fixture", "bounded", repo_root=tmp_path, ledger_path=tmp_path / "calls", bout_id="fixture"
    )
    assert result.unwrap_err().code == "FIXTURE_STOP"
    assert observed[0][0] == "woland_bout"
    assert observed[0][1]["woland_output_dir"] == str(
        intelligence_path(tmp_path, "_intelligence/_woland")
    )


def test_native_adapter_invalid_activation_does_not_invoke_host(tmp_path, monkeypatch):
    activate(tmp_path)
    (tmp_path / "intelligence_community/odni/migration/inventory.json").write_bytes(b"transplanted")
    monkeypatch.setattr(
        native_bout,
        "RustSymbolGameHost",
        lambda **kwargs: pytest.fail("invalid route reached native"),
    )
    result = native_bout.run_native_bout(
        "fixture", "bounded", repo_root=tmp_path, ledger_path=tmp_path / "calls", bout_id="fixture"
    )
    assert result.is_err
    assert result.unwrap_err().code == "ACTIVATION_INVALID"
    assert not (tmp_path / "_intelligence").exists()


@pytest.mark.parametrize(
    "destination", ["intelligence_community/darpa/woland/receipt.json", "intelligence_community/nara/harvest/new.json"]
)
def test_governance_receipt_output_cannot_write_ic_corpus(tmp_path, destination):
    assert not receipt_destination_allowed(destination, tmp_path)
    assert not receipt_destination_allowed(str(tmp_path / destination), tmp_path)


def test_pharmacy_explicit_storage_ports_keep_admitted_records(tmp_path):
    from omega_engine_epistemic_immune_system.domain.pharmacy_catalog import (
        PharmacyCatalogRepository,
    )
    from omega_engine_epistemic_immune_system.domain.pharmacy_seeder import (
        PharmacySeeder,
    )

    activate(tmp_path)
    catalog = tmp_path / "omega_engine_epistemic_immune_system/antibodies/pharmacy_catalog.json"
    telemetry = intelligence_path(tmp_path, "_intelligence/archive/telemetry/antibodies")
    from omega_engine_epistemic_immune_system.infrastructure.pharmacy_writer import (
        filesystem_byte_writer,
        filesystem_catalog_bytes,
    )

    repository = PharmacyCatalogRepository(
        tmp_path,
        catalog_file=catalog,
        telemetry_dir=telemetry,
        byte_writer=filesystem_byte_writer,
        byte_source=filesystem_catalog_bytes,
    )
    seeder = PharmacySeeder(repository=repository)
    defect = "missing digest witness in receipt"
    candidate = seeder.farm_antibodies_from_defects([defect], run_id="finite", task_id="fixture")[0]
    assert candidate.pharmacy_status == "candidate"
    path = seeder.get_antibody_path(candidate.antibody_id)
    assert path.parent == telemetry
    assert json.loads(path.read_bytes()) == candidate.to_dict()
    admitted = candidate.to_dict()
    admitted["pharmacy_status"] = "admitted"
    document = repository.load_catalog()
    document["antibodies"][candidate.antibody_id] = admitted
    catalog.write_bytes(json.dumps(document, sort_keys=True).encode())
    admitted_path = repository.antibodies_dir / (candidate.antibody_id + ".json")
    admitted_path.write_bytes(json.dumps(admitted, sort_keys=True).encode())
    frozen_catalog, frozen_admitted = catalog.read_bytes(), admitted_path.read_bytes()
    assert seeder.farm_antibodies_from_defects([defect], run_id="again", task_id="fixture") == []
    assert seeder.preserved_judged == [candidate.antibody_id]
    assert catalog.read_bytes() == frozen_catalog
    assert admitted_path.read_bytes() == frozen_admitted
    assert not (tmp_path / "_intelligence").exists()


@pytest.mark.parametrize("agents_priority", [False, True])
def test_canonical_routed_pharmacy_factory_writes_and_reopens_candidates(tmp_path, agents_priority):
    from anomalon.omega_engine.operations.infrastructure.intelligence_digestion.routed_pharmacy import (
        build_routed_pharmacy_seeder,
        routed_catalog_path,
    )

    activate(tmp_path)
    mapped = intelligence_path(tmp_path, "_intelligence/antibodies/pharmacy_catalog.json")
    mapped.parent.mkdir(parents=True)
    mapped.write_bytes(b'{"antibodies":{},"authority_effect":"None"}\n')
    agents = tmp_path / "omega_engine_epistemic_immune_system/antibodies/pharmacy_catalog.json"
    if agents_priority:
        agents.parent.mkdir(parents=True)
        agents.write_bytes(b'{"antibodies":{},"authority_effect":"None"}\n')
    assert routed_catalog_path(tmp_path) == (agents if agents_priority else mapped)
    untouched = mapped.read_bytes()
    first = build_routed_pharmacy_seeder(tmp_path)
    candidate = first.farm_antibodies_from_defects(
        ["missing receipt digest"], run_id="fixture", task_id="finite"
    )[0]
    reopened = build_routed_pharmacy_seeder(tmp_path)
    candidate_file = reopened.get_antibody_path(candidate.antibody_id)
    assert candidate_file.parent == intelligence_path(
        tmp_path, "_intelligence/archive/telemetry/antibodies"
    )
    assert json.loads(candidate_file.read_bytes()) == candidate.to_dict()
    assert reopened.load_catalog()["antibodies"][candidate.antibody_id] == candidate.to_dict()
    if agents_priority:
        assert mapped.read_bytes() == untouched
    assert not (tmp_path / "_intelligence").exists()


def test_actual_candidate_telemetry_is_read_back_before_transfer_ack(tmp_path):
    from anomalon.omega_engine.operations.infrastructure.intelligence_digestion.routed_pharmacy import (
        build_routed_pharmacy_seeder,
        routed_catalog_path,
    )

    activate(tmp_path)
    service = IntelligenceDigestionService(
        tmp_path,
        intelligence_path=intelligence_path,
        antibodies_dir=routed_catalog_path(tmp_path).parent,
        seeder_factory=build_routed_pharmacy_seeder,
        native_support=DefaultNativeOperationPort(),
    )
    finding = "missing exact receipt digest in transfer"
    transfers, warnings = service._transfers_for_findings(
        findings=[finding],
        run_id="finite",
        source_id="sha256:" + "a" * 64,
        manifest_sha256="sha256:" + "b" * 64,
    )
    assert not warnings
    transfer = transfers[finding]
    identifier = transfer["destination_id"].removeprefix("candidate_antibody:")
    candidate_file = intelligence_path(tmp_path, "_intelligence/archive/telemetry/antibodies") / (
        identifier + ".json"
    )
    digest = "sha256:" + hashlib.sha256(candidate_file.read_bytes()).hexdigest()
    assert transfer["acknowledgement_ref"] == digest
    assert transfer["target_revision"] == digest
    assert transfer["kind"] == "CANDIDATE_ANTIBODY_OPEN_OBLIGATION"
    assert json.loads(candidate_file.read_bytes())["pharmacy_status"] == "candidate"
    persisted = json.loads((service.transfer_root / ("a" * 64 + ".json")).read_bytes())
    assert persisted["transfers"][0]["acknowledgement_ref"] == digest
    assert not (tmp_path / "_intelligence").exists()
