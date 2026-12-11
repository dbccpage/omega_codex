"""Versioned nine-pair conformance executes the existing native consumers."""

from __future__ import annotations

import copy
import json
from pathlib import Path

import pytest

from omega_engine_woland.infrastructure.wire_contracts import (
    load_wire_pair_contracts,
    run_wire_pair_conformance,
)

ROOT = Path(__file__).resolve().parents[3]


def test_wire_pair_conformance_nine_pair_vectors_agree(tmp_path):
    report = run_wire_pair_conformance(ROOT, output_dir=tmp_path)
    (tmp_path / "wire-pair-report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    assert report["schema_version"] == "woland.wire-pair-report.v1"
    assert report["status"] == "PASS"
    assert report["authority_effect"] == "None"
    assert [row["pair"] for row in report["pairs"]] == [
        "runtime", "symbol-game", "intergates", "eis", "pciv",
        "operads", "canon", "pfp-operads", "pfp-immune",
    ]
    for row in report["pairs"]:
        assert row["executed_consumers"] == row["declared_consumers"]
        assert row["baseline_producer_binding"] == "GIT_OBJECT_MATCH"
        assert row["current_consumer_binding"] == "SOURCE_FINGERPRINT_STABLE"
        saved = row["pair"] in {"runtime", "eis", "pciv", "operads"}
        expected_scope = ("SOURCE_PINNED_SAVED_VECTORS" if saved
                          else "SOURCE_PINNED_CONTRACT_CASES")
        assert row["producer_evidence"] == expected_scope
        assert row["current_fixture_binding"] == ("MATCH" if saved else "NOT_A_FIXTURE")
        assert row["status"] == "PASS"
        for run in row["runs"]:
            assert run["exit"] == 0
            assert run["failed"] == 0
            assert run["ignored"] == 0
            assert run["passed"] != 0
            assert (tmp_path / run["log"]).is_file()


@pytest.mark.parametrize("mutation", ["version", "status", "source", "row-count"])
def test_wire_pair_conformance_unsupported_dialect_refused(tmp_path, mutation):
    manifest = copy.deepcopy(load_wire_pair_contracts(ROOT))
    if mutation == "version":
        manifest["pairs"][0]["reader_profile"] = "woland.wire-pair.runtime.v999"
    elif mutation == "status":
        manifest["pairs"][2]["normalization"]["AUTHORIZED"] = "REFUTED_ON_TERMS"
    elif mutation == "source":
        manifest["pairs"][0]["producer_revision"] = "0" * 40
    else:
        manifest["pairs"].pop()
    external = tmp_path / "changed.json"
    external.write_text(json.dumps(manifest), encoding="utf-8")
    with pytest.raises(ValueError, match="WIRE_PAIR_CONTRACT_MISMATCH"):
        load_wire_pair_contracts(ROOT, manifest_path=external)


def test_wire_pair_conformance_decision_vectors():
    manifest = load_wire_pair_contracts(ROOT)
    assert len(manifest["pairs"]) == 9
    pciv = next(row for row in manifest["pairs"] if row["pair"] == "pciv")
    assert pciv["normalization"] == {
        "Repaired": "Repaired",
        "saved_unevidenced_Repaired": "FAMILY_REPAIRED_UNEVIDENCED",
    }
    legacy = next(row for row in manifest["pairs"] if row["pair"] == "intergates")
    assert legacy["normalization"]["AUTHORIZED"] == "CHECK_PASSED"
    assert legacy["normalization"]["CHECK_FAILED"] == "CHECK_FAILED"

def test_wire_pair_legacy_status_uses_the_registered_reader():
    from hashlib import sha256

    from omega_engine_woland.domain.legacy_bout_wire import read_bout_receipt

    fixture = ROOT / "omega_engine_woland/tests/fixtures/legacy_bout_wire/receipt_pre_rename_v1.json"
    raw = fixture.read_bytes()
    old = read_bout_receipt(raw)
    assert old.wire == "pre-rename"
    assert old.receipt.status == "CHECK_PASSED"
    assert old.original_bytes == raw
    assert old.original_sha256 == sha256(raw).hexdigest()
    current = json.loads(raw)
    current["status"] = "CHECK_PASSED"
    current["check_evidence"] = current.pop("authorization_evidence")
    current_raw = json.dumps(current).encode()
    new = read_bout_receipt(current_raw)
    assert new.wire == "current"
    assert new.receipt.status == old.receipt.status
    assert new.receipt.check_evidence == old.receipt.check_evidence
    assert new.original_bytes == current_raw
    mixed = {**current, "status": "AUTHORIZED"}
    with pytest.raises(ValueError, match="MIXED_BOUT_WIRE"):
        read_bout_receipt(json.dumps(mixed).encode())
    assert fixture.read_bytes() == raw

@pytest.mark.parametrize("defect", ["missing", "duplicate", "wrong-target"])
def test_compiled_reader_artifact_is_bound_to_its_exact_target(tmp_path, defect):
    from omega_engine_woland.infrastructure.wire_contracts import _test_executable

    executable = tmp_path / "fixture-only-parser-input.exe"
    executable.write_bytes(b"parser fixture; never executed")
    artifact = {"reason": "compiler-artifact", "executable": str(executable),
                "target": {"name": "wire_reader", "kind": ["test"]}}
    assert _test_executable(json.dumps(artifact), "wire_reader") == executable.resolve()
    if defect == "missing":
        artifact["executable"] = str(tmp_path / "absent.exe")
        payload = json.dumps(artifact)
    elif defect == "duplicate":
        payload = json.dumps(artifact) + "\n" + json.dumps(artifact)
    else:
        artifact["target"]["name"] = "another-reader"
        payload = json.dumps(artifact)
    with pytest.raises(ValueError, match="WIRE_PAIR_TEST_ARTIFACT_UNBOUND"):
        _test_executable(payload, "wire_reader")
