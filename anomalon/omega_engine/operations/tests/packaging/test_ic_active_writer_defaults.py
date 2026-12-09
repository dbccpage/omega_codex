"""Actual writers use canonical DEV roots and preserve payload behavior."""

from pathlib import Path

import pytest

from omega_engine_epistemic_immune_system.domain.pharmacy_catalog import PharmacyCatalogRepository
from omega_engine_governance.infrastructure.intelligence.intelligence_emitter import (
    IntelligenceEmitter,
)
from omega_engine_prompt_civilization.infrastructure.cas import ContentAddressedStorageV1


def test_governance_writer_emits_both_streams_only_under_ic(tmp_path):
    emitter = IntelligenceEmitter(str(tmp_path))
    result = emitter.emit_meeting_session(
        "fixed-session", "Council", [{"event": "real"}], "minute\n"
    )
    assert set(result) == {"jsonl_path", "md_path"}
    assert Path(result["jsonl_path"]).is_relative_to(tmp_path / "intelligence_community/fbi/council_meetings")
    assert Path(result["jsonl_path"]).read_text().strip() == '{"event": "real"}'
    assert Path(result["md_path"]).read_text() == "minute\n"
    assert not (tmp_path / "_intelligence").exists()


def test_prompt_cas_default_reopen_and_corruption_control(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    payload = b"old and new prompts\r\n\x00"
    digest = ContentAddressedStorageV1().store(payload)
    assert ContentAddressedStorageV1().retrieve(digest) == payload
    target = tmp_path / "intelligence_community/odni/oeos/cas" / digest.removeprefix("sha256:")
    assert target.read_bytes() == payload
    target.write_bytes(payload + b"tamper")
    with pytest.raises(ValueError, match="CAS_DIGEST_MISMATCH"):
        ContentAddressedStorageV1().retrieve(digest)
    assert not (tmp_path / "_intelligence").exists()


def test_pharmacy_default_keeps_admission_separate_from_candidate_telemetry(tmp_path):
    admitted = tmp_path / "omega_engine_epistemic_immune_system/antibodies/pharmacy_catalog.json"
    admitted.parent.mkdir(parents=True)
    admitted.write_bytes(b"{}\r\n")
    repository = PharmacyCatalogRepository(tmp_path)
    assert repository.catalog_file == admitted
    assert admitted.read_bytes() == b"{}\r\n"
    assert repository.telemetry_dir == tmp_path / "intelligence_community/nara/_archive/telemetry/antibodies"
    assert not (tmp_path / "_intelligence").exists()
