"""Real pytest 9.1.1 JUnit evidence mapping. AuthorityEffect: None."""
from __future__ import annotations

import hashlib
import os
import subprocess
import sys
from pathlib import Path

import pytest

from omega_engine_woland.infrastructure.pytest_probe import probe_from_junit

CASES = {
    "pass": ("def test_a():\n    assert True\n", "PASSED", 1),
    "fail": ("def test_a():\n    assert 1 == 2\n", "FAILED", 1),
    "skip": ("import pytest\ndef test_a():\n    pytest.skip('x')\n", "SKIPPED", 0),
    "xfail": ("import pytest\n@pytest.mark.xfail\ndef test_a():\n    assert 1 == 2\n", "EXPECTED_FAILURE", 0),
    "xpass": ("import pytest\n@pytest.mark.xfail(strict=True)\ndef test_a():\n    assert True\n", "UNEXPECTED_PASS", 1),
    "unreached": ("def test_a():\n    return\n    assert 1 == 2\n", "PASSED", 1),
    "collect": ("import not_a_module_xyz\ndef test_a():\n    assert True\n", "COLLECTION_ERROR", 0),
}

def run_probe(root: Path, node: str):
    report = root / "r.xml"
    argv = [sys.executable, "-m", "pytest", "-p", "no:cacheprovider", "-q", "--junitxml=" + str(report), node]
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    result = subprocess.run(argv, cwd=root, capture_output=True, check=False, timeout=60, env=env)
    artifact = hashlib.sha256((root / "t.py").read_bytes()).hexdigest()
    invocation = hashlib.sha256("\0".join(argv).encode()).hexdigest()
    return probe_from_junit(action_id="p", node_id=node, junit_xml=report.read_bytes(), exit_status=result.returncode, artifact_digest=artifact, invocation_digest=invocation)

@pytest.mark.parametrize("name", sorted(CASES))
def test_real_pytest_run_maps_to_outcome(tmp_path: Path, name: str):
    source, expected, count = CASES[name]
    (tmp_path / "t.py").write_text(source, encoding="utf-8")
    probe = run_probe(tmp_path, "t.py::test_a")
    assert (probe.outcome, probe.executed) == (expected, count)

def test_missing_node_is_not_found(tmp_path: Path):
    (tmp_path / "t.py").write_text("def test_a():\n    assert True\n", encoding="utf-8")
    probe = run_probe(tmp_path, "t.py::test_missing")
    assert (probe.outcome, probe.executed, probe.exit_status) == ("NOT_FOUND", 0, 4)

@pytest.mark.parametrize("xml", [b"not xml", b"<testsuite><testcase classname='t' name='test_a'/><testcase classname='t' name='test_a'/></testsuite>", b"<testsuite><testcase classname='other' name='test_a'/></testsuite>"])
def test_bad_or_mismatched_reports_are_internal_errors(xml):
    probe = probe_from_junit(action_id="p", node_id="t.py::test_a", junit_xml=xml, exit_status=0, artifact_digest="A", invocation_digest="I")
    assert (probe.outcome, probe.executed) == ("INTERNAL_ERROR", 0)


def test_real_probe_to_adjudication_statuses(tmp_path: Path):
    from omega_engine_woland.use_cases.teamwork.finding import ProbeBinding, ScopeTest, adjudicate
    expected = {"pass": "REFUTED", "fail": "REPRODUCED", "skip": "OPEN", "xfail": "OPEN", "collect": "OPEN", "missing": "OPEN"}
    actual = {}
    for name in expected:
        root = tmp_path / name
        root.mkdir()
        source = CASES["pass" if name == "missing" else name][0]
        (root / "t.py").write_text(source, encoding="utf-8")
        node = "t.py::test_missing" if name == "missing" else "t.py::test_a"
        probe = run_probe(root, node)
        binding = ProbeBinding(artifact_digest=probe.artifact_digest, invocation_digest=probe.invocation_digest)
        actual[name] = adjudicate("yeshua", ScopeTest(kind="test", test=node), [probe], binding).status
    assert actual == expected


def test_setup_error_is_internal_not_a_failed_test(tmp_path: Path):
    (tmp_path / "t.py").write_text("import pytest\n@pytest.fixture(autouse=True)\ndef broken():\n    raise RuntimeError('setup')\ndef test_a():\n    assert True\n", encoding="utf-8")
    probe = run_probe(tmp_path, "t.py::test_a")
    assert (probe.outcome, probe.executed) == ("INTERNAL_ERROR", 0)


def test_unreached_assertion_remains_open(tmp_path: Path):
    from omega_engine_woland.use_cases.teamwork.finding import ProbeBinding, ScopeAssertion, adjudicate
    (tmp_path / "t.py").write_text(CASES["unreached"][0], encoding="utf-8")
    probe = run_probe(tmp_path, "t.py::test_a")
    binding = ProbeBinding(artifact_digest=probe.artifact_digest, invocation_digest=probe.invocation_digest)
    result = adjudicate("yeshua", ScopeAssertion(kind="assertion", test="t.py::test_a", index=0), [probe], binding)
    assert (result.status, result.reason) == ("OPEN", "ASSERTION_UNOBSERVED")
