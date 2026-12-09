"""Custody of bounded state/trace-distance evidence, not campaign completion."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import textwrap
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[5]
DATA = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/trace_accumulator_native_001"
SOURCE = "4ff77c231d3b98987e39717a4f224cf883d2e3e9"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read(path):
    return json.loads((DATA / path).read_bytes())


def blob(commit, path):
    return subprocess.check_output(["git", "cat-file", "blob", commit + ":" + path], cwd=ROOT)


def test_trace_accumulator_capsule_indexes_all_files_and_every_actual_producer_output():
    index = read("index.json")
    assert index["authority_effect"] == "None"
    assert [s["commit"] for s in index["sources"]] == [SOURCE]
    for source in index["sources"]:
        tree = subprocess.check_output(["git", "rev-parse", source["commit"] + "^{tree}"], cwd=ROOT).decode().strip()
        assert tree == source["tree"]
    actual = sorted(p.relative_to(DATA).as_posix() for p in DATA.rglob("*") if p.is_file() and p != DATA / "index.json")
    assert actual == [r["path"] for r in index["files"]] and len(actual) == len(set(actual)) > 0
    for row in index["files"]:
        target = DATA / row["path"]
        assert target.resolve().is_relative_to(DATA)
        raw = target.read_bytes()
        assert sha(raw) == row["sha256"] and len(raw) == row["bytes"]
    for run in index["runs"]:
        receipt = read(run["path"] + "/receipt.json")
        assert receipt["source_commit"] == run["source_commit"] and receipt["source_tree"] == run["source_tree"]
        assert receipt["authority_effect"] == "None" and receipt["status"] == run["status"]
        if run["driver"]:
            assert receipt["runner_sha256"] == sha((DATA / run["driver"]).read_bytes())
        for command in receipt["commands"]:
            assert command["failure"] is None
            for stream in ("stdout", "stderr"):
                path = DATA / run["path"] / (command["name"] + "." + stream + ".log")
                assert sha(path.read_bytes()) == command[stream + "_sha256"]


def test_trace_accumulator_owning_package_keeps_the_remaining_transport_gap_explicit():
    receipt = read("native/receipt.json")
    assert receipt["source_commit"] == SOURCE and receipt["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
    assert receipt["tracked_dirty"] is False and receipt["source_unchanged_after"] is True
    assert sum(p["executed"] for p in receipt["populations"]) == 346
    assert sum(p["passed"] for p in receipt["populations"]) == 345
    assert [n for p in receipt["populations"] for n in p["failing_tests"]] == ["every_canonical_omega_functional_contract_is_registered"]
    for row in receipt["populations"]:
        stdout = (DATA / "native" / (row["name"] + ".stdout.log")).read_text(encoding="utf-8")
        summaries = re.findall(r"test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored; (\d+) measured; (\d+) filtered out;", stdout)
        assert len(summaries) == 1
        label, passed, failed, ignored, measured, filtered = summaries[0]
        assert int(passed) == row["passed"] and int(failed) == row["failed"]
        assert int(ignored) == int(measured) == int(filtered) == 0
        assert next(c for c in receipt["commands"] if c["name"] == row["name"])["exit_code"] == (101 if label == "FAILED" else 0)
    assert next(c for c in receipt["commands"] if c["name"] == "all-target-clippy")["exit_code"] == 0

def test_trace_accumulator_python_checkpoint_has_eleven_real_cases_at_the_exact_source():
    receipt = read("python/receipt.json")
    cases = list(ET.parse(DATA / "python/pytest.junit.xml").iter("testcase"))
    assert receipt["source_commit"] == SOURCE and receipt["status"] == "PASS"
    assert receipt["tracked_dirty"] is False and receipt["pytest"]["workers"] == 8
    assert receipt["pytest"]["import_mode"] == "importlib"
    assert receipt["pytest"]["counts"]["executed"] == len(cases) == 11
    assert all(c.find("failure") is None and c.find("error") is None and c.find("skipped") is None for c in cases)



def test_ten_trace_accumulator_bypasses_fail_named_tests_and_restore_exactly():
    journal = read("mutations/journal.json")
    assert journal["status"] == "BYTE_IDENTICAL_RESTORATION_PASSED"
    assert len(journal["cases"]) == len({c["name"] for c in journal["cases"]}) == 10
    assert journal["setup_failures"] == [] and journal["restoration_failures"] == []
    for name in ("baseline", "restored"):
        receipt = read("mutations/" + name + "/receipt.json")
        assert receipt["source_commit"] == SOURCE and receipt["tracked_dirty"] is False
        assert receipt["populations"][0]["passed"] == receipt["populations"][0]["executed"] == 285
        assert receipt["status"] == ("UNMODIFIED_BASELINE_PASSED" if name == "baseline" else "BYTE_IDENTICAL_RESTORATION_PASSED")
    restored = read("mutations/restored/receipt.json")
    for case in journal["cases"]:
        name = case["name"]
        prefix = "mutations/" + name
        receipt = read(prefix + "/receipt.json")
        mutation = receipt["mutation"]
        assert all(mutation[k] == case[k] for k in ("path", "anchor", "applied"))
        assert mutation["test"] == case["expected_test"]
        assert case["restored_clean"] is True
        assert case["restored_sha256"] == journal["original_sha256"]
        assert case["receipt_status"] == "EXPECTED_BYPASS_REJECTED"
        original = blob(SOURCE, mutation["path"])
        assert original.count(mutation["anchor"].encode()) == 1
        changed = original.replace(mutation["anchor"].encode(), mutation["applied"].encode())
        assert changed != original and sha(changed) == mutation["applied_sha256"]
        assert sha(original) == mutation["original_sha256"] == restored["restoration_sha256"][mutation["path"]]
        assert receipt["status"] == "EXPECTED_BYPASS_REJECTED"
        population = receipt["populations"][0]
        assert population["executed"] == population["failed"] == 1
        assert population["failing_tests"] == [mutation["test"]]
        assert next(c for c in receipt["commands"] if c["name"] == "native-witness")["exit_code"] == 101
        assert population["ignored"] == 0 and population["filtered_out"] == 284
        assert "could not compile" not in (DATA / prefix / "native-witness.stderr.log").read_text(encoding="utf-8")
        assert "test " + mutation["test"] + " ... FAILED" in (DATA / prefix / "native-witness.stdout.log").read_text(encoding="utf-8")


def test_trace_accumulator_complete_input_binding_audit_preserves_the_real_unbound_population():
    inventory, receipt = read("binding/audit/inventory.json"), read("binding/audit/receipt.json")
    outcome, outer = read("binding/audit/native.stdout.log"), read("binding/receipt.json")
    assert inventory["source_commit"] == receipt["source_commit"] == SOURCE
    paths = subprocess.check_output(["git", "ls-tree", "-r", "--name-only", "-z", SOURCE], cwd=ROOT).split(b"\0")
    rust = sorted(p.decode() for p in paths if p.endswith(b".rs"))
    assert rust == sorted(r["path"] for r in inventory["sources"])
    assert len(rust) == outcome["audit"]["supplied_sources"] == 1423
    assert len(inventory["reviewed_bindings"]) == outcome["audit"]["supplied_bindings"] == 29
    assert receipt["status"] == "STATIC_INCOMPLETE" and receipt["finding_counts"]["UNBOUND_SOURCE"] == 1394
    assert outcome["static_bindings_complete"] is False and outcome["audit"]["behavioral_validation"] == "NOT_PERFORMED"
    owned = {r[k] for r in outcome["audit"]["checked_bindings"] for k in ("document", "source")}
    assert not [f for f in outcome["audit"]["findings"] if f["path"] in owned]
    assert outer["binary"] == receipt["native_binary"] and outer["source_unchanged_after"] is True
    for stream in ("stdout", "stderr"):
        assert sha((DATA / "binding/audit" / ("native." + stream + ".log")).read_bytes()) == receipt[stream + "_sha256"]
    excluded = read("index.json")["excluded_inputs"]
    assert len(excluded) == 1 and excluded[0]["path"] == "binding/audit/native.stdin.json"
    assert excluded[0]["sha256"] == inventory["input_sha256"] == receipt["input_sha256"] == outcome["input_sha256"]
    assert excluded[0]["bytes"] == inventory["input_bytes"] and not (DATA / excluded[0]["path"]).exists()


def test_extraction_scope_replays_unchanged_admission_and_the_actual_moved_arithmetic():
    proof = read("extraction_scope.json")
    assert proof["authority_effect"] == "None" and proof["source_commit"] == SOURCE
    original = blob(proof["baseline_commit"], proof["path"]).decode("utf-8")
    source = blob(SOURCE, proof["path"]).decode("utf-8")
    assert sha(original.encode()) == proof["baseline_source_sha256"]
    assert sha(source.encode()) == proof["source_sha256"]
    old_start = original.index("        let mut contributions = Vec::with_capacity(difference.eigenvalues().len());")
    old_end = original.index("        Ok(TraceDistanceDiagnostic {", old_start)
    new_start = source.index(proof["new_dispatch"])
    new_end = source.index("        Ok(TraceDistanceDiagnostic {", new_start)
    assert original[:old_start] == source[:new_start]
    assert sha(original[:old_start].encode()) == proof["unchanged_admission_prefix_sha256"]
    old_tail = original[old_end:original.index("#[cfg(test)]")].rstrip()
    new_tail = source[new_end:source.index("// This private arithmetic kernel")].rstrip()
    assert old_tail == new_tail and sha(old_tail.encode()) == proof["unchanged_result_construction_sha256"]
    helper_start = source.index("fn checked_trace_contributions(")
    helper_body = source.index("\n", helper_start) + 1
    helper_end = source.index("    Ok((contributions, sum))", helper_body)
    expected = textwrap.dedent(original[old_start:old_end]).replace(*proof["input_rename"])
    assert expected == textwrap.dedent(source[helper_body:helper_end])
    assert sha(expected.encode()) == proof["normalized_arithmetic_body_sha256"]
