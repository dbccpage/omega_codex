"""Check retained DDA facts without promoting type admission to semantic proof."""
import ast
import hashlib
import json
from pathlib import Path
import re
import subprocess
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[5]
DATA = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/dda_packet_fence_001"
BEFORE = "1c14a480965c68607fe533672bb3ad77da9e9894"
SOURCE = "a679378d22dde5f07ad05f20263fb4b756ebcf93"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read(path):
    return json.loads((DATA / path).read_bytes())


def blob(source, path):
    return subprocess.check_output(["git", "cat-file", "blob", source + ":" + path], cwd=ROOT)


def test_dda_capsule_accounts_for_every_raw_output_at_its_own_source():
    index = read("index.json")
    assert index["authority_effect"] == "None"
    assert [row["commit"] for row in index["sources"]] == [BEFORE, SOURCE]
    for source in index["sources"]:
        tree = subprocess.check_output(["git", "rev-parse", source["commit"] + "^{tree}"], cwd=ROOT).decode().strip()
        assert tree == source["tree"]
    actual = sorted(p.relative_to(DATA).as_posix() for p in DATA.rglob("*") if p.is_file() and p != DATA / "index.json")
    assert actual == [row["path"] for row in index["files"]]
    assert len(actual) == len(set(actual)) > 0
    for row in index["files"]:
        target = DATA / row["path"]
        assert target.resolve().is_relative_to(DATA)
        raw = target.read_bytes()
        assert sha(raw) == row["sha256"] and len(raw) == row["bytes"]
    traces = [
        DATA.relative_to(ROOT).as_posix() + "/mutations/" + name + "/" + filename
        for name in ("fidelity-exact-class", "frontend-proposal-wiring", "obstruction-exact-class",
                     "optimized-refusal", "proposal-exact-class", "refusal-code")
        for filename in ("pytest-witness.stdout.log", "pytest.junit.xml")
    ]
    attributes = subprocess.check_output(["git", "check-attr", "-z", "whitespace", "--", *traces], cwd=ROOT).split(b"\0")
    assert [p.decode() for p in attributes[:-1]] == [v for p in traces for v in (p, "whitespace", "cr-at-eol,-blank-at-eol")]
    for run in index["runs"]:
        receipt = read(run["path"] + "/receipt.json")
        assert receipt["source_commit"] == run["source_commit"]
        assert receipt["source_tree"] == run["source_tree"]
        assert receipt["authority_effect"] == "None" and receipt["status"] == run["status"]
        if run["driver"]:
            assert receipt["runner_sha256"] == sha((DATA / run["driver"]).read_bytes())
        for command in receipt["commands"]:
            assert command["failure"] is None
            for stream in ("stdout", "stderr"):
                raw = (DATA / run["path"] / (command["name"] + "." + stream + ".log")).read_bytes()
                assert sha(raw) == command[stream + "_sha256"]


def test_pre_repair_optimization_bypass_is_preserved_as_observations_not_pytest():
    receipt = read("pre-repair/receipt.json")
    assert receipt["source_commit"] == BEFORE
    assert receipt["status"] == "BASELINE_BYPASS_REPRODUCED"
    assert receipt["tracked_dirty"] is False and receipt["source_unchanged_after"] is True
    assert len(receipt["commands"]) == len(receipt["observations"]) == 3
    for command, observation in zip(receipt["commands"], receipt["observations"]):
        payload = read("pre-repair/" + command["name"] + ".stdout.log")
        assert payload["optimized"] == observation["optimized"]
        assert len(payload["observations"]) == observation["cases"] == 9
        expected = [] if observation["optimized"] == 0 else [
            row["case"] for row in payload["observations"] if not row["expected_accept"]]
        assert payload["bypasses"] == observation["bypasses"] == expected
        assert len(expected) == (0 if observation["optimized"] == 0 else 8)
        assert command["exit_code"] == (0 if not expected else 1)
    assert "pytest" not in receipt and "pytest cases" in receipt["nonclaims"]


def test_clean_affected_and_legacy_batches_retain_real_non_skipped_bodies():
    for prefix, expected in (("python", 31), ("legacy", 28)):
        receipt = read(prefix + "/receipt.json")
        cases = list(ET.parse(DATA / prefix / "pytest.junit.xml").iter("testcase"))
        session = read(prefix + "/pytest.session.json")
        assert receipt["source_commit"] == SOURCE and receipt["status"] == "PASS"
        assert receipt["tracked_dirty"] is False and receipt["source_unchanged_after"] is True
        counts = receipt["pytest"]["counts"]
        assert counts["collected"] == counts["executed"] == counts["passed"] == len(cases) == expected
        assert session["testscollected"] == expected and session["exitstatus"] == 0
        assert receipt["pytest"]["workers"] == 8 and receipt["pytest"]["import_mode"] == "importlib"
        assert all(c.find("failure") is None and c.find("error") is None and c.find("skipped") is None for c in cases)


def test_ten_isolated_bypasses_have_named_failed_bodies_and_exact_restoration():
    journal = read("mutations/journal.json")
    assert journal["state"] == "BYTE_IDENTICAL_RESTORATION_PASSED" and journal["pending"] is None
    assert len(journal["cases"]) == len(journal["completed"]) == 10
    assert set(journal["completed"]) == set(journal["cases"])
    for name in ("baseline", "restored"):
        receipt = read("mutations/" + name + "/receipt.json")
        assert receipt["source_commit"] == SOURCE and receipt["tracked_dirty"] is False
        assert receipt["counts"]["collected"] == receipt["counts"]["executed"] == receipt["counts"]["passed"] == 25
        assert receipt["status"] == ("UNMODIFIED_BASELINE_PASSED" if name == "baseline" else "BYTE_IDENTICAL_RESTORATION_PASSED")
    for name, case in journal["cases"].items():
        prefix = "mutations/" + name
        receipt = read(prefix + "/receipt.json")
        mutation = receipt["mutation"]
        assert all(mutation[k] == case[k] for k in ("path", "anchor", "applied", "test"))
        original = blob(SOURCE, case["path"])
        assert original.count(case["anchor"].encode()) == 1
        changed = original.replace(case["anchor"].encode(), case["applied"].encode())
        assert original != changed and sha(changed) == mutation["applied_sha256"]
        assert sha(original) == mutation["original_sha256"] == receipt["restoration_sha256"][case["path"]]
        assert receipt["restoration_sha256"] == journal["original_sha256"]
        assert receipt["restoration_status"] == "BYTE_IDENTICAL"
        assert receipt["status"] == "EXPECTED_BYPASS_REJECTED"
        assert receipt["counts"]["collected"] == receipt["counts"]["executed"] == receipt["counts"]["failed"] == 1
        assert receipt["counts"]["errors"] == receipt["counts"]["skipped"] == receipt["counts"]["xfailed"] == 0
        assert receipt["failing_tests"] == [case["test"]] and receipt["commands"][0]["exit_code"] == 1
        stdout = (DATA / prefix / "pytest-witness.stdout.log").read_text(encoding="utf-8")
        assert re.findall(r"^FAILED\s+(\S+)", stdout, re.M) == [case["test"]]
        cases = list(ET.parse(DATA / prefix / "pytest.junit.xml").iter("testcase"))
        assert len(cases) == 1 and cases[0].find("failure") is not None and cases[0].find("error") is None
    for path, expected in journal["original_sha256"].items():
        assert sha(blob(SOURCE, path)) == expected


def test_setup_refusal_and_incomplete_packet_obligations_are_not_erased():
    setup = read("setup-byte-rejection/receipt.json")
    assert setup["status"] == "SETUP_BYTE_MISMATCH_REFUSED_NO_TEST_CREDIT"
    assert setup["completed_test_bodies"] == setup["mutation_kills"] == 0
    assert setup["only_trailing_newlines_differ"] is True
    assert setup["observed_applied_sha256"] != setup["expected_applied_sha256"]
    assert setup["commands"][0]["exit_code"] == 1
    assert "APPLIED_BYTES_NOT_OBSERVED" in (DATA / "setup-byte-rejection/byte-precondition.stderr.log").read_text(encoding="utf-8")
    failed = read("surface-initial-failed/receipt.json")
    assert failed["status"] == "FAILED"
    surface = read("surface/receipt.json")
    assert surface["status"] == "SCOPED_TYPE_FENCE_WITH_OPEN_PACKET_OBLIGATIONS"
    assert surface["packet_schema_reconciliation"] == "OPEN"
    declaration = surface["declaration"]
    assert blob(BEFORE, declaration["path"]) == blob(SOURCE, declaration["path"])
    assert sha(blob(SOURCE, declaration["path"])) == declaration["sha256"]
    assert declaration["contract_id"] == "urn:omega:contracts:dda_packets:v1.0.0"
    assert declaration["schema"] == "omega.file_contract.v1"
    assert declaration["findings"] == [
        {"code": "MISSING_FIELD", "severity": "error", "detail": "Missing required field: crate"},
        {"code": "MISSING_FIELD", "severity": "error", "detail": "Missing required field: file"},
    ]
    packet = "omega_engine_governance/contracts/dda_packets.py"
    for row in surface["unchanged_packet_nodes"]:
        dumps = [ast.dump(next(n for n in ast.parse(blob(source, packet)).body if getattr(n, "name", None) == row["node"])) for source in (BEFORE, SOURCE)]
        assert dumps[0] == dumps[1] and sha(dumps[0].encode()) == row["ast_sha256"]
    assert len(surface["unchanged_packet_nodes"]) == 6 and surface["frontend"]["remaining_findings"]
    for query in surface["queries"]:
        result = subprocess.run(["git", "grep", "-l", "-z", "-F", query["literal"], BEFORE, "--", "*.py"], cwd=ROOT, capture_output=True, check=False)
        assert result.returncode == 0
        paths = [p.decode().removeprefix(BEFORE + ":") for p in result.stdout.split(b"\0") if p]
        assert paths == [row["path"] for row in query["hits"]]
        for row in query["hits"]:
            assert sha(blob(BEFORE, row["path"])) == row["sha256"]
