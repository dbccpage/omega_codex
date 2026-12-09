"""Independently check the retained exact-source projection checkpoint custody."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import xml.etree.ElementTree as ET

from anomalon.omega_engine.operations.use_cases.verification.windows_contract_dispatch_probe import test_result as parse_test_result

ROOT = Path(__file__).resolve().parents[5]
EVIDENCE = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/projection_registry_001"
SOURCE = "c89c985b2b32490f8d09ff1e6ba387b8c9f63f92"
TREE = "c6b33dd180b3329dd8c9c73482658274e1871765"


def read(relative):
    return json.loads((EVIDENCE / relative).read_bytes())


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(path):
    return subprocess.check_output(["git", "cat-file", "blob", f"{SOURCE}:{path}"], cwd=ROOT)


def test_inventory_pins_every_retained_artifact_without_self_reference():
    index = read("index.json")
    assert index["authority_effect"] == "None" and index["tested_source"] == SOURCE
    names = [row["path"] for row in index["files"]]
    actual = sorted(p.relative_to(EVIDENCE).as_posix() for p in EVIDENCE.rglob("*") if p.is_file() and p.name != "index.json")
    assert names == actual and len(names) == len(set(names)) > 0
    for row in index["files"]:
        path = EVIDENCE / row["path"]
        assert path.resolve().is_relative_to(EVIDENCE)
        raw = path.read_bytes()
        assert sha(raw) == row["sha256"] and len(raw) == row["bytes"]
    audit = read("checkpoint/binding-audit/receipt.json")
    assert index["excluded_native_input"]["sha256"] == audit["input_sha256"]
    assert index["excluded_native_input"]["bytes"] == 51_869_836
    assert not (EVIDENCE / "checkpoint/binding-audit/native.stdin.json").exists()


def test_clean_checkpoint_and_raw_command_outputs_bind_the_exact_source():
    paths = ["checkpoint/receipt.json", "python/receipt.json"]
    paths += [f"mutations/{case}/receipt.json" for case in ("source-pin", "population", "review-decision", "restored", "build-negative", "build-restored")]
    for path in paths:
        receipt = read(path)
        assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE
        assert receipt["authority_effect"] == "None"
        directory = (EVIDENCE / path).parent
        for command in receipt["commands"]:
            assert command["failure"] is None
            for label in ("stdout", "stderr"):
                raw = (directory / f"{command['name']}.{label}.log").read_bytes()
                assert sha(raw) == command[f"{label}_sha256"]
    checkpoint = read("checkpoint/receipt.json")
    assert checkpoint["tracked_dirty"] is False and checkpoint["source_unchanged_after"] is True
    assert checkpoint["lockfiles"]["omega_engine/crates_rs/Cargo.lock"] == sha(blob("omega_engine/crates_rs/Cargo.lock"))
    assert checkpoint["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
    assert checkpoint["reconciliation"] == "INCOMPLETE" and checkpoint["clippy"] == "PASS"


def test_native_test_counts_come_from_completed_producer_populations():
    receipt = read("checkpoint/receipt.json")
    assert {r["name"] for r in receipt["populations"]} == {"core", "projections", "corpus", "images"}
    total = 0
    for row in receipt["populations"]:
        command = next(c for c in receipt["commands"] if c["name"] == row["name"])
        population = parse_test_result((EVIDENCE / f"checkpoint/{row['name']}.stdout.log").read_bytes(), (EVIDENCE / f"checkpoint/{row['name']}.stderr.log").read_bytes(), command["exit_code"])
        assert all(row[k] == v for k, v in population.items())
        assert len(row["binary"]["sha256"]) == 64
        total += population["executed"]
    assert total == 98


def test_python_counts_cross_check_controller_and_junit_no_setup_or_skip_credit():
    receipt = read("python/receipt.json")
    cases = list(ET.parse(EVIDENCE / "python/pytest.junit.xml").iter("testcase"))
    session = read("python/pytest.session.json")
    assert receipt["pytest"]["workers"] == 8 and receipt["pytest"]["import_mode"] == "importlib"
    assert receipt["pytest"]["counts"]["collected"] == receipt["pytest"]["counts"]["executed"] == len(cases) == 95
    assert receipt["pytest"]["session_stats"]["testscollected"] == 95
    assert session["testscollected"] == 95
    assert all(c.find("failure") is None and c.find("error") is None and c.find("skipped") is None for c in cases)


def test_mutation_anchors_results_and_restoration_are_independently_replayable():
    restored = read("mutations/restored/receipt.json")
    assert restored["status"] == "BYTE_IDENTICAL_RESTORATION_PASSED" and restored["tracked_dirty"] is False
    for case in ("source-pin", "population", "review-decision"):
        receipt = read(f"mutations/{case}/receipt.json")
        mutation = receipt["mutation"]
        raw = blob(mutation["path"])
        assert raw.count(mutation["anchor"].encode()) == 1
        altered = raw.replace(mutation["anchor"].encode(), mutation["applied"].encode())
        assert altered != raw
        assert sha(raw) == mutation["original_sha256"] == restored["restoration_sha256"][mutation["path"]]
        assert sha(altered) == mutation["applied_sha256"]
        assert receipt["status"] == "EXPECTED_BYPASS_REJECTED"
        row = receipt["populations"][0]
        assert row["executed"] == row["failed"] == 1 and row["failing_tests"] == [mutation["expected_failure"]]
        if case != "review-decision":
            command = next(c for c in receipt["commands"] if c["name"] == "rust-witness")
            observed = parse_test_result((EVIDENCE / f"mutations/{case}/rust-witness.stdout.log").read_bytes(), (EVIDENCE / f"mutations/{case}/rust-witness.stderr.log").read_bytes(), command["exit_code"], mutation["expected_failure"])
            assert observed["failing_tests"] == row["failing_tests"]
        else:
            cases = list(ET.parse(EVIDENCE / f"mutations/{case}/pytest.junit.xml").iter("testcase"))
            assert len(cases) == 1 and cases[0].find("failure") is not None and cases[0].find("error") is None
    assert sum(row["executed"] for row in restored["populations"]) == 59
    assert read("mutations/journal.json")["state"] == "BYTE_IDENTICAL_RESTORATION_PASSED"


def test_actual_build_ingress_refusal_is_not_counted_as_a_mutant_kill():
    negative = read("mutations/build-negative/receipt.json")
    restored = read("mutations/build-restored/receipt.json")
    assert negative["status"] == "EXPECTED_BUILD_INGRESS_REFUSAL"
    assert restored["status"] == "BYTE_IDENTICAL_BUILD_RESTORATION_PASSED"
    original = blob(negative["source"])
    assert sha(original) == negative["source_before_sha256"] == restored["observed_sha256"]
    assert sha(negative["fixture_prefix"].encode() + original) == negative["observed_sha256"]
    assert negative["counts"]["tests_executed"] == 0
    stderr = (EVIDENCE / "mutations/build-negative/consumer-check.stderr.log").read_text(encoding="utf-8")
    assert negative["expected_refusal"] in stderr and "error[E" not in stderr


def test_complete_input_audit_keeps_open_findings_and_all_new_binding_identities():
    inventory = read("checkpoint/binding-audit/inventory.json")
    receipt = read("checkpoint/binding-audit/receipt.json")
    native = read("checkpoint/binding-audit/native.stdout.log")
    assert inventory["counts"] == {"rust_sources": 1414, "governance_yaml": 771, "native_documents": 108, "bindings": 9}
    assert receipt["status"] == "STATIC_INCOMPLETE" and receipt["finding_counts"]["UNBOUND_SOURCE"] == 1405
    assert sha((EVIDENCE / "checkpoint/binding-audit/native.stdout.log").read_bytes()) == receipt["stdout_sha256"]
    assert native["static_bindings_complete"] is False
    bindings = json.loads(blob("omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json"))
    reviewed = {b["source"] for b in bindings} | {b["document"] for b in bindings}
    assert not [f for f in native["audit"]["findings"] if f["path"] in reviewed]


def test_post_integration_receipts_are_separate_and_preserve_open_findings():
    directory = EVIDENCE.parent / "projection_integration_001"
    index = json.loads((directory / "index.json").read_bytes())
    source = "70fefe118ee1bd10585cac9cb3086cd029acf23d"
    tree = "827603b5f4299d5955a89503ed276eed9ac43406"
    assert index["tested_source"] == source and index["authority_effect"] == "None"
    actual = sorted(p.relative_to(directory).as_posix() for p in directory.rglob("*") if p.is_file() and p.name != "index.json")
    assert [r["path"] for r in index["files"]] == actual and actual
    assert len(actual) == len(set(actual))
    for row in index["files"]:
        path = directory / row["path"]
        assert path.resolve().is_relative_to(directory)
        raw = path.read_bytes()
        assert sha(raw) == row["sha256"] and len(raw) == row["bytes"]
    native = json.loads((directory / "native/receipt.json").read_bytes())
    python = json.loads((directory / "python/receipt.json").read_bytes())
    for receipt, prefix in ((native, "native"), (python, "python")):
        assert receipt["source_commit"] == source and receipt["source_tree"] == tree
        assert receipt["tracked_dirty"] is False and receipt["authority_effect"] == "None"
        for command in receipt["commands"]:
            assert command["failure"] is None
            for stream in ("stdout", "stderr"):
                assert sha((directory / prefix / f"{command['name']}.{stream}.log").read_bytes()) == command[f"{stream}_sha256"]
    total = 0
    for row in native["populations"]:
        command = next(c for c in native["commands"] if c["name"] == row["name"])
        observed = parse_test_result((directory / f"native/{row['name']}.stdout.log").read_bytes(), (directory / f"native/{row['name']}.stderr.log").read_bytes(), command["exit_code"])
        assert all(row[k] == v for k, v in observed.items())
        total += observed["executed"]
    assert total == 34 and native["reconciliation"] == "INCOMPLETE"
    assert native["binding_audit"]["status"] == "STATIC_INCOMPLETE"
    assert native["binding_audit"]["finding_counts"]["UNBOUND_SOURCE"] == 1405
    cases = list(ET.parse(directory / "python/pytest.junit.xml").iter("testcase"))
    assert len(cases) == python["pytest"]["counts"]["executed"] == 163
    assert python["status"] == "PASS"
    assert all(c.find("failure") is None and c.find("error") is None and c.find("skipped") is None for c in cases)
    assert source != SOURCE
