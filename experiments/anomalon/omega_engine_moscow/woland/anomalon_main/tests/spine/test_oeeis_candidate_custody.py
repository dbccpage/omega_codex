"""Finite real OEEIS candidate custody; farming grants no admission."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
from dataclasses import replace

import pytest

from omega_engine_epistemic_immune_system.domain.pharmacy_catalog import (
    PharmacyCatalogRepository,
)
from omega_engine_epistemic_immune_system.infrastructure.pharmacy_writer import (
    filesystem_catalog_bytes,
)
from omega_engine_epistemic_immune_system.domain.pharmacy_models import Antibody
from omega_engine_epistemic_immune_system.domain.pharmacy_seeder import PharmacySeeder
from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_woland.infrastructure.estates.oeeis_immune import OeeisImmuneAdapter


@pytest.mark.parametrize("raw", [b"[]", b'{"antibodies": []}'])
def test_wrong_catalog_container_returns_typed_refusal_and_preserves_bytes(tmp_path, raw):
    catalog = tmp_path / "omega_engine_epistemic_immune_system/antibodies/pharmacy_catalog.json"
    catalog.parent.mkdir(parents=True)
    catalog.write_bytes(raw)
    result = OeeisImmuneAdapter(tmp_path).record_candidates(
        ["CHECKER_UNBOUND: no independent witness"], run_id="run-A", task_id="task-A"
    )
    assert isinstance(result, Err)
    assert result.error.code == "OEEIS_COMPOST_FAILED"
    assert catalog.read_bytes() == raw
    assert not list((tmp_path / "_ic").rglob("ab_*.json"))


def test_actual_candidate_write_readback_and_healthy_control_never_admit(tmp_path):
    adapter = OeeisImmuneAdapter(tmp_path)
    defect = "CHECKER_UNBOUND: no independent witness"
    result = adapter.record_candidates([defect], run_id="run-A", task_id="task-A")
    assert isinstance(result, Ok)
    assert len(result.value) == 1
    antibody_id = result.value[0]
    candidate_path = tmp_path / "_ic/nara/_archive/telemetry/antibodies" / f"{antibody_id}.json"
    payload = json.loads(candidate_path.read_bytes())
    catalog_path = PharmacyCatalogRepository.catalog_path(tmp_path, filesystem_catalog_bytes)
    catalog = json.loads(catalog_path.read_bytes())
    assert catalog["antibodies"][antibody_id] == payload
    assert (catalog["last_mined_run_id"], catalog["last_mined_task_id"]) == ("run-A", "task-A")
    assert payload["target_pattern"] == defect
    assert (
        payload["evidence_sha256"]
        == hashlib.sha256(f"{antibody_id}:{defect}:run-A:task-A".encode("utf-8")).hexdigest()
    )
    assert payload["pharmacy_status"] == "candidate"
    assert payload["authority_effect"] == catalog["authority_effect"] == "None"
    assert adapter.admitted_guidance().unwrap().lines == ()
    before = {p: p.read_bytes() for p in (candidate_path, catalog_path)}
    assert adapter.record_candidates([], run_id="healthy", task_id="healthy").unwrap() == ()
    assert all(p.read_bytes() == raw for p, raw in before.items())
    assert adapter.admitted_guidance().unwrap().lines == ()
    assert not (tmp_path / "_intelligence").exists()


def test_real_unwritable_candidate_directory_is_typed_without_admission(tmp_path):
    obstruction = tmp_path / "_ic/nara/_archive/telemetry"
    obstruction.parent.mkdir(parents=True)
    obstruction.write_bytes(b"occupied by a file")
    adapter = OeeisImmuneAdapter(tmp_path)
    result = adapter.record_candidates(["CHECKER_UNBOUND"], run_id="r", task_id="t")
    assert isinstance(result, Err)
    assert result.error.code == "OEEIS_COMPOST_FAILED"
    assert obstruction.read_bytes() == b"occupied by a file"
    assert adapter.admitted_guidance().unwrap().lines == ()


@pytest.mark.parametrize(
    "fault",
    [
        "missing_payload",
        "altered_payload",
        "whitespace_payload",
        "altered_catalog",
        "missing_catalog",
    ],
)
def test_actual_post_write_custody_fault_cannot_return_success(tmp_path, monkeypatch, fault):
    original = PharmacySeeder.farm_antibodies_from_defects

    def farm_then_corrupt(self, defects, *, run_id, task_id):
        farmed = original(self, defects, run_id=run_id, task_id=task_id)
        payload = self.repository.candidates_dir / f"{farmed[0].antibody_id}.json"
        match fault:
            case "missing_payload":
                payload.unlink()
            case "altered_payload":
                data = json.loads(payload.read_bytes())
                data["description"] = "tampered after write"
                payload.write_bytes(json.dumps(data, indent=2).encode())
            case "whitespace_payload":
                payload.write_bytes(payload.read_bytes() + b" ")
            case "altered_catalog":
                data = self.repository.load_catalog()
                data["antibodies"][farmed[0].antibody_id]["source_task_id"] = "other-task"
                self.catalog_file.write_bytes(json.dumps(data, indent=2).encode())
            case "missing_catalog":
                self.catalog_file.unlink()
        return farmed

    monkeypatch.setattr(PharmacySeeder, "farm_antibodies_from_defects", farm_then_corrupt)
    result = OeeisImmuneAdapter(tmp_path).record_candidates(
        ["CHECKER_UNBOUND: no independent witness"], run_id="run-A", task_id="task-A"
    )
    assert isinstance(result, Err)
    assert result.error.code == "OEEIS_COMPOST_FAILED"
    assert OeeisImmuneAdapter(tmp_path).admitted_guidance().unwrap().lines == ()


def test_each_candidate_retains_its_own_run_task_after_another_run(tmp_path):
    adapter = OeeisImmuneAdapter(tmp_path)
    first = adapter.record_candidates(
        ["CHECKER_UNBOUND first"], run_id="run-A", task_id="task-A"
    ).unwrap()
    second = adapter.record_candidates(
        ["CHECKER_UNBOUND second"], run_id="run-B", task_id="task-B"
    ).unwrap()
    catalog = json.loads(PharmacyCatalogRepository.catalog_path(tmp_path, filesystem_catalog_bytes).read_bytes())
    assert catalog["last_mined_run_id"] == "run-B"
    for antibody_id, run_id, task_id in [
        (first[0], "run-A", "task-A"),
        (second[0], "run-B", "task-B"),
    ]:
        payload = catalog["antibodies"][antibody_id]
        assert (payload["source_run_id"], payload["source_task_id"]) == (run_id, task_id)
        actual = (
            tmp_path / "_ic/nara/_archive/telemetry/antibodies" / f"{antibody_id}.json"
        ).read_bytes()
        assert json.loads(actual) == payload
        assert (
            payload["evidence_sha256"]
            == hashlib.sha256(
                f"{antibody_id}:{payload['target_pattern']}:{run_id}:{task_id}".encode()
            ).hexdigest()
        )
    assert adapter.admitted_guidance().unwrap().lines == ()


def test_repeated_candidate_updates_latest_correlation_without_admitting(tmp_path):
    adapter = OeeisImmuneAdapter(tmp_path)
    defect = "CHECKER_UNBOUND repeated"
    first = adapter.record_candidates([defect], run_id="run-A", task_id="task-A").unwrap()
    repeated = adapter.record_candidates(
        [defect, defect], run_id="run-B", task_id="task-B"
    ).unwrap()
    assert repeated == (first[0], first[0])
    payload = json.loads(PharmacyCatalogRepository.catalog_path(tmp_path, filesystem_catalog_bytes).read_bytes())[
        "antibodies"
    ][first[0]]
    assert payload["times_seen"] == 3
    assert (payload["source_run_id"], payload["source_task_id"]) == ("run-B", "task-B")
    assert payload["pharmacy_status"] == "candidate"
    assert adapter.admitted_guidance().unwrap().lines == ()


def test_legacy_antibody_reads_without_provenance_and_preserves_bytes(tmp_path):
    legacy = {
        "antibody_id": "ab_legacy",
        "failure_class": "legacy",
        "target_pattern": "legacy",
        "constraint_type": "ProjectOut",
        "operatorizability": "repairable",
        "action": "repair",
        "severity": "P1",
        "description": "legacy record",
        "negative_fixture": "negative",
        "positive_fixture": "positive",
    }
    catalog_path = PharmacyCatalogRepository.catalog_path(tmp_path, filesystem_catalog_bytes)
    catalog_path.parent.mkdir(parents=True)
    raw = json.dumps({"antibodies": {"ab_legacy": legacy}}, indent=2).encode()
    catalog_path.write_bytes(raw)
    loaded = PharmacyCatalogRepository(
        tmp_path, byte_source=filesystem_catalog_bytes
    ).load_catalog()["antibodies"]["ab_legacy"]
    antibody = Antibody(**loaded)
    assert (antibody.source_run_id, antibody.source_task_id) == ("", "")
    assert antibody.pharmacy_status == "candidate"
    assert catalog_path.read_bytes() == raw


@pytest.mark.parametrize("field", ["source_run_id", "source_task_id", "evidence_sha256"])
def test_consistent_files_cannot_hide_wrong_producer_correlation(tmp_path, monkeypatch, field):
    original = PharmacySeeder.farm_antibodies_from_defects

    def farm_with_wrong_source(self, defects, *, run_id, task_id):
        farmed = original(self, defects, run_id=run_id, task_id=task_id)
        wrong = replace(farmed[0], **{field: "wrong-evidence"})
        self.repository.save_antibody(wrong)
        self.repository.update_catalog([wrong], run_id=run_id, task_id=task_id)
        return [wrong]

    monkeypatch.setattr(PharmacySeeder, "farm_antibodies_from_defects", farm_with_wrong_source)
    result = OeeisImmuneAdapter(tmp_path).record_candidates(
        ["CHECKER_UNBOUND"], run_id="run-A", task_id="task-A"
    )
    assert isinstance(result, Err)
    assert result.error.code == "OEEIS_COMPOST_FAILED"
    assert OeeisImmuneAdapter(tmp_path).admitted_guidance().unwrap().lines == ()


def test_iterator_input_is_materialized_once_without_losing_defects(tmp_path):
    defects = iter(["CHECKER_UNBOUND iterator"])
    result = OeeisImmuneAdapter(tmp_path).record_candidates(defects, run_id="r", task_id="t")
    assert isinstance(result, Ok)
    assert len(result.value) == 1
    catalog = json.loads(PharmacyCatalogRepository.catalog_path(tmp_path, filesystem_catalog_bytes).read_bytes())
    assert catalog["antibodies"][result.value[0]]["target_pattern"] == "CHECKER_UNBOUND iterator"


@pytest.mark.parametrize(
    "defects,run_id,task_id",
    [
        ("CHECKER_UNBOUND", "r", "t"),
        ([3], "r", "t"),
        (["defect"], "", "t"),
        (["defect"], "r", None),
    ],
)
def test_invalid_record_input_is_typed_before_creating_custody(tmp_path, defects, run_id, task_id):
    result = OeeisImmuneAdapter(tmp_path).record_candidates(defects, run_id=run_id, task_id=task_id)
    assert isinstance(result, Err)
    assert result.error.code == "OEEIS_COMPOST_FAILED"
    assert list(tmp_path.iterdir()) == []


def test_invalid_activation_refuses_before_either_candidate_destination_is_created(tmp_path):
    control = tmp_path / "_ic/odni/migration"
    control.mkdir(parents=True)
    activation = control / "activation.json"
    activation.write_bytes(b'{"state":"foreign"}')
    result = OeeisImmuneAdapter(tmp_path).record_candidates(["defect"], run_id="r", task_id="t")
    assert isinstance(result, Err)
    assert "ACTIVATION_INVALID" in result.error.message
    assert OeeisImmuneAdapter(tmp_path).probe(str(tmp_path)).connected is False
    assert not (tmp_path / "_ic/cdc").exists()
    assert not (tmp_path / "_ic/nara").exists()
    activation.unlink()
    assert OeeisImmuneAdapter(tmp_path).record_candidates(["defect"], run_id="r", task_id="t").is_ok


@pytest.mark.parametrize(
    "channel", ["_ic/nara", "omega_engine_epistemic_immune_system/antibodies"]
)
def test_reparse_destination_refuses_before_catalog_or_telemetry_write_then_recovers(
    tmp_path, channel
):
    repo = tmp_path / "repo"
    outside = tmp_path / "outside"
    junction = repo / channel
    junction.parent.mkdir(parents=True)
    outside.mkdir()
    if os.name == "nt":
        subprocess.run(
            ["cmd", "/c", "mklink", "/J", str(junction), str(outside)],
            check=True,
            capture_output=True,
        )
    else:
        junction.symlink_to(outside, target_is_directory=True)
    try:
        result = OeeisImmuneAdapter(repo).record_candidates(["defect"], run_id="r", task_id="t")
        assert isinstance(result, Err)
        assert "REPARSE_REFUSED" in result.error.message
        assert list(outside.iterdir()) == []
        assert not (repo / "_ic/cdc").exists()
    finally:
        if os.name == "nt":
            junction.rmdir()
        else:
            junction.unlink()
    recovered = OeeisImmuneAdapter(repo).record_candidates(["defect"], run_id="r", task_id="t")
    assert isinstance(recovered, Ok)
    assert OeeisImmuneAdapter(repo).admitted_guidance().unwrap().lines == ()
