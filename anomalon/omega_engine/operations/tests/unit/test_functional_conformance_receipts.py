"""Custody of the clean canonical-conformance checkpoint, not later port evidence."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[5]
DATA = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/functional_conformance_001"
SOURCE = "1e8f28b884032a99ff82fe6329a79577cdff1fd5"
TREE = "82d8328788c90c717f2619c3a433f55c66fca2b6"


def read(path):
    return json.loads((DATA / path).read_bytes())


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def test_conformance_capsule_retains_every_indexed_byte_and_producer_output():
    index = read("index.json")
    assert index["authority_effect"] == "None" and index["source_commit"] == SOURCE and index["source_tree"] == TREE
    actual = sorted(p.relative_to(DATA).as_posix() for p in DATA.rglob("*") if p.is_file() and p != DATA / "index.json")
    assert [r["path"] for r in index["files"]] == actual and len(actual) == len(set(actual)) > 0
    for row in index["files"]:
        path = DATA / row["path"]
        assert path.resolve().is_relative_to(DATA)
        raw = path.read_bytes()
        assert len(raw) == row["bytes"] and sha(raw) == row["sha256"]
    for group in ("native", "python", "bindings"):
        receipt = read(group + "/receipt.json")
        assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE
        assert receipt["authority_effect"] == "None" and receipt["source_unchanged_after"] is True
        assert receipt["tracked_dirty"] is False
        if group != "python":
            assert receipt["runner_sha256"] == sha((DATA / group / "driver.py").read_bytes())
        for command in receipt["commands"]:
            assert command["failure"] is None
            for stream in ("stdout", "stderr"):
                assert sha((DATA / group / (command["name"] + "." + stream + ".log")).read_bytes()) == command[stream + "_sha256"]


def test_conformance_native_population_keeps_its_one_actual_registry_failure():
    receipt = read("native/receipt.json")
    assert receipt["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
    assert sum(p["executed"] for p in receipt["populations"]) == 216
    assert sum(p["passed"] for p in receipt["populations"]) == 215
    assert [n for p in receipt["populations"] for n in p["failing_tests"]] == ["every_canonical_omega_functional_contract_is_registered"]
    for row in receipt["populations"]:
        text = (DATA / "native" / (row["name"] + ".stdout.log")).read_text(encoding="utf-8")
        values = re.findall(r"test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored; (\d+) measured; (\d+) filtered out;", text)
        assert len(values) == 1
        label, passed, failed, ignored, measured, filtered = values[0]
        assert int(passed) == row["passed"] and int(failed) == row["failed"]
        assert int(ignored) == int(measured) == int(filtered) == 0
        assert "The system cannot find" not in text
        command = next(c for c in receipt["commands"] if c["name"] == row["name"])
        assert command["exit_code"] == (101 if label == "FAILED" else 0)
    assert next(c for c in receipt["commands"] if c["name"] == "all-target-clippy")["exit_code"] == 0
    assert next(p for p in receipt["populations"] if p["name"] == "documentation")["kind"] == "compile-time documentation witness"


def test_conformance_python_receipt_has_thirteen_executed_nonvacuous_cases():
    receipt = read("python/receipt.json")
    cases = list(ET.parse(DATA / "python/pytest.junit.xml").iter("testcase"))
    assert receipt["status"] == "PASS" and receipt["pytest"]["workers"] == 8
    assert receipt["pytest"]["import_mode"] == "importlib"
    assert receipt["pytest"]["counts"]["executed"] == len(cases) == 13
    assert all(c.find("failure") is None and c.find("error") is None and c.find("skipped") is None for c in cases)


def test_conformance_binding_audit_keeps_uncovered_sources_and_scoped_nonclaims():
    receipt = read("bindings/audit/receipt.json")
    inventory = read("bindings/audit/inventory.json")
    assert receipt["status"] == "STATIC_INCOMPLETE" and receipt["finding_counts"]["UNBOUND_SOURCE"] == 1397
    assert inventory["counts"]["rust_sources"] == 1414 and inventory["counts"]["bindings"] == 17
    assert read("index.json")["excluded_native_input"]["sha256"] == receipt["input_sha256"]
    raw = (DATA / "bindings/audit/native.stdout.log").read_bytes()
    assert sha(raw) == receipt["stdout_sha256"]
    result = json.loads(raw)
    path = "omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json"
    bindings = json.loads(subprocess.check_output(["git", "cat-file", "blob", SOURCE + ":" + path], cwd=ROOT))
    owned = {r["source"] for r in bindings} | {r["document"] for r in bindings}
    assert not [f for f in result["audit"]["findings"] if f["path"] in owned]
    assert result["static_bindings_complete"] is False
