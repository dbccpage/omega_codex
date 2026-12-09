"""A producer/setup failure must not be reported as a decisive mutation kill."""

import json
import fnmatch
from pathlib import Path
import re
import subprocess
import sys

import pytest

from anomalon.omega_engine.operations.use_cases.verification.windows_contract_dispatch_probe import (
    BYPASSES, TARGET, SOURCE_BINDING_BYPASSES, SOURCE_BINDING_TARGET,
    PreflightError, test_result as classify_result,
)
from anomalon.omega_engine.operations.use_cases.verification.windows_campaign_preflight import (
    digest, git,
)


def summary(passed=1, failed=0, ignored=0):
    state = "FAILED" if failed else "ok"
    return (f"test result: {state}. {passed} passed; {failed} failed; {ignored} ignored; "
            "0 measured; 0 filtered out; finished in 0.1s\n").encode()


def test_positive_requires_an_executed_population():
    assert classify_result(summary(79), b"", 0)["executed"] == 79


def test_source_binding_catalog_names_real_unique_anchors_and_distinct_refusals():
    root = Path(__file__).resolve().parents[5]
    source = (root / SOURCE_BINDING_TARGET).read_bytes()
    tests = (root / "omega_engine/crates_rs/tests/omega_contracts/source_bindings.rs").read_text(encoding="utf-8")
    assert len(SOURCE_BINDING_BYPASSES) == 4
    assert len({row.identity for row in SOURCE_BINDING_BYPASSES}) == 4
    for row in SOURCE_BINDING_BYPASSES:
        assert source.count(row.anchor.encode()) == 1
        assert row.applied != row.anchor
        assert f"fn {row.expected_failure}(" in tests


def test_windows_symbol_game_workflow_keeps_one_package_and_bounded_exact_test_inventory():
    import yaml

    root = Path(__file__).resolve().parents[5]
    workflow = yaml.safe_load((root / ".github/workflows/symbol-game-pr.yml").read_text(encoding="utf-8"))
    steps = workflow["jobs"]["code-change"]["steps"]
    cargo_tests = [step["run"] for step in steps if step.get("run", "").startswith("cargo test ")]
    assert cargo_tests
    assert all(command.split().count("-p") == 1 for command in cargo_tests)
    assert all("-j 1" in command for command in cargo_tests)
    suite = next(step["run"] for step in steps if step["name"] == "Symbol Game suites (sequential source-bound batches)")
    assert "$campaignIndex += 3" in suite
    assert "$campaignIndex + 2" in suite
    assert "windows_python_campaign_batch --root ." in suite
    assert "if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }" in suite
    assert "TEST_SOURCE_CHANGED" in suite
    selector = re.search(r'python -c "([^"\n]+)"', suite)
    assert selector is not None
    completed = subprocess.run([sys.executable, "-c", selector.group(1)], cwd=root, capture_output=True, check=True)
    actual = json.loads(completed.stdout)
    tracked = {path.decode("utf-8") for path in git(root, "ls-tree", "-r", "--name-only", "-z", "HEAD").split(b"\0") if path}
    expected = sorted(path for path in tracked if path.startswith("anomalon/omega_engine/pfp/tests/") and (
        fnmatch.fnmatchcase(path.rsplit("/", 1)[-1], "test_*.py")
        or fnmatch.fnmatchcase(path.rsplit("/", 1)[-1], "*_test.py")
    ))
    assert expected
    expected.extend([
        "omega_engine/_tests_unit/test_code_change_proposal_packets.py",
        "omega_engine/_tests_unit/test_llm_turn_packets.py",
    ])
    assert actual == expected
    assert len(actual) == len(set(actual))


def test_named_behavioral_failure_is_a_witness():
    output = b"test example::negative ... FAILED\n" + summary(8, 1)
    result = classify_result(output, b"error: test failed", 101, "example::negative")
    assert result["failing_tests"] == ["example::negative"]
    assert result["executed"] == 9


@pytest.mark.parametrize("stdout,stderr,code,expected", [
    (b"", b"could not compile omega", 101, "negative"),
    (summary(), b"could not compile omega", 101, "negative"),
    (summary(0), b"", 0, None),
    (summary(1, 0, 1), b"", 0, None),
    (summary(), b"", None, None),
    (summary(), b"", 101, "negative"),
    (b"test unrelated ... FAILED\n" + summary(0, 1), b"", 101, "negative"),
    (b"test negative ... FAILED\n" + summary(0, 1), b"", 1, "negative"),
    (summary() + summary(), b"", 0, None),
])
def test_setup_zero_skip_and_unrelated_failure_cannot_kill(stdout, stderr, code, expected):
    with pytest.raises(PreflightError):
        classify_result(stdout, stderr, code, expected)


@pytest.mark.parametrize("checkpoint,target,bypasses,positive_names,expected_source", [
    (
        "contract_dispatch_001", TARGET, BYPASSES,
        ("positive-core", "positive-consumer", "restored-dispatch"),
        "5ecebdb45ef9c62f65a167195b090355a39190fd",
    ),
    (
        "source_bindings_001", SOURCE_BINDING_TARGET, SOURCE_BINDING_BYPASSES,
        ("positive-bindings", "restored-bindings"),
        "d14b551dd1f0348f2ed577bfd3e4249836a815b5",
    ),
])
def test_shipped_experiments_bind_source_outputs_anchors_and_restoration(
    checkpoint, target, bypasses, positive_names, expected_source,
):
    root = Path(__file__).resolve().parents[5]
    directory = root / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign" / checkpoint
    receipt = json.loads((directory / "receipt.json").read_bytes())
    assert receipt["status"] == "PASS"
    assert receipt["authority_effect"] == "None"
    assert receipt["tracked_dirty"] is False and receipt["untracked_paths"] == []
    source = receipt["source_commit"]
    assert source == expected_source
    assert git(root, "rev-parse", f"{source}^{{tree}}").decode().strip() == receipt["source_tree"]
    runner = "anomalon/omega_engine/operations/use_cases/verification/windows_contract_dispatch_probe.py"
    assert digest(git(root, "cat-file", "-p", f"{source}:{runner}")) == receipt["runner_sha256"]
    for path, expected in receipt["lockfiles"].items():
        assert digest(git(root, "cat-file", "-p", f"{source}:{path}")) == expected
    original = (directory / "target.before.bin").read_bytes()
    assert git(root, "cat-file", "-p", f"{source}:{target}") == original
    commands = {row["name"]: row for row in receipt["commands"]}
    assert len(commands) == len(receipt["commands"])
    for name, row in commands.items():
        assert row["failure"] is None
        for stream in ("stdout", "stderr"):
            assert digest((directory / f"{name}.{stream}.log").read_bytes()) == row[f"{stream}_sha256"]
    expected_by_name = {bypass.identity: bypass for bypass in bypasses}
    assert {row["identity"] for row in receipt["mutations"]} == set(expected_by_name)
    for row in receipt["mutations"]:
        bypass = expected_by_name[row["identity"]]
        assert row["target"] == target
        assert row["anchor"] == bypass.anchor and row["applied"] == bypass.applied
        assert row["expected_failure"] == bypass.expected_failure
        assert original.count(bypass.anchor.encode()) == 1
        mutated = original.replace(bypass.anchor.encode(), bypass.applied.encode())
        assert original != mutated
        assert row["before_sha256"] == row["restore_sha256"] == digest(original)
        assert row["mutated_sha256"] == digest(mutated)
        assert row["byte_identical_restore"] is True and row["status"] == "KILLED"
        name = row["identity"]
        outcome = classify_result(
            (directory / f"{name}.stdout.log").read_bytes(),
            (directory / f"{name}.stderr.log").read_bytes(),
            commands[name]["exit_code"], bypass.expected_failure,
        )
        assert outcome == receipt["tests"][name]
        assert outcome["failing_tests"] == row["failing_tests"]
    for name in positive_names:
        assert classify_result(
            (directory / f"{name}.stdout.log").read_bytes(),
            (directory / f"{name}.stderr.log").read_bytes(), commands[name]["exit_code"],
        ) == receipt["tests"][name]
