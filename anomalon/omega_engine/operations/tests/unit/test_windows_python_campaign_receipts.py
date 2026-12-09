"""Independent custody checks for eight bounded Windows Python batch receipts.

These tests bind the retained artifacts to one tested source tree and eight
declared three-file batches.  They do not establish full campaign acceptance,
native verification, live-provider behaviour, or Linux portability.
AuthorityEffect: None.
"""

from __future__ import annotations

from datetime import datetime, timedelta
import hashlib
import json
from pathlib import Path, PurePosixPath, PureWindowsPath
import subprocess
from typing import NamedTuple
import xml.etree.ElementTree as ET

import pytest


ROOT = Path(__file__).resolve().parents[5]
EVIDENCE_ROOT = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign"
PINNED_SOURCE = "6e2ed0af8164e0c06f1712fdee8eee138284732b"
PINNED_TREE = "d55b890a05a6ba1e5652003a72a131b5027e7766"
RUNNER_PATH = (
    "anomalon/omega_engine/operations/use_cases/verification/"
    "windows_python_campaign_batch.py"
)
EMPTY_SHA256 = hashlib.sha256(b"").hexdigest()
EXPECTED_FILES = {
    "pytest-batch.stderr.log",
    "pytest-batch.stdout.log",
    "pytest.junit.xml",
    "pytest.session.json",
    "receipt.json",
}
LOCKFILE_NAMES = {
    "Cargo.lock",
    "Pipfile.lock",
    "npm-shrinkwrap.json",
    "package-lock.json",
    "pdm.lock",
    "pnpm-lock.yaml",
    "poetry.lock",
    "uv.lock",
    "yarn.lock",
}
EXPECTED_LOCKFILES = {
    "_ooutwire/product_backlog/simplex_cosmos/"
    "smplx_002_simplex_virtualization/Cargo.lock",
    "omega_engine/crates_rs/tests/Cargo.lock",
    "package-lock.json",
}


class BatchExpectation(NamedTuple):
    collected: int
    test_files: tuple[str, str, str]


BATCHES = {
    "python_foundations_001": BatchExpectation(
        56,
        (
            "omega_engine_governance/unit/"
            "test_canonical_contract_foundations.py",
            "omega_engine/_tests_unit/test_contract_core.py",
            "omega_engine/_tests_unit/test_validate.py",
        ),
    ),
    "python_boundaries_001": BatchExpectation(
        169,
        (
            "omega_engine_governance/tests/unit/"
            "test_retired_contract_foundation_imports.py",
            "omega_engine_governance/tests/unit/test_contract_import_boundary.py",
            "omega_engine_governance/tests/integration/"
            "test_contract_import_boundary_integration.py",
        ),
    ),
    "python_packets_001": BatchExpectation(
        72,
        (
            "omega_engine/_tests_unit/test_code_change_proposal_packets.py",
            "omega_engine/_tests_unit/test_llm_turn_packets.py",
            "anomalon/omega_engine/pfp/tests/test_research_replay_authority.py",
        ),
    ),
    "python_corpus_001": BatchExpectation(
        56,
        (
            "omega_engine_governance/tests/unit/test_contract_corpus_dispatch.py",
            "omega_engine/_tests_unit/test_omega_contracts_mirror.py",
            "anomalon/omega_engine/operations/tests/unit/"
            "test_windows_python_campaign_batch.py",
        ),
    ),
    "python_callers_001": BatchExpectation(
        31,
        (
            "omega_engine/_tests_unit/test_evidence_fail_closed.py",
            "omega_engine/_tests_unit/test_omega_py.py",
            "omega_engine/_tests_unit/test_atlas_reconciliation_python.py",
        ),
    ),
    "python_replay_001": BatchExpectation(
        26,
        (
            "omega_engine/_tests_unit/test_replay_authority_firewall.py",
            "omega_engine/_tests_unit/test_universal_obstruction_solver.py",
            "omega_engine/_tests_unit/test_text_to_proposal.py",
        ),
    ),
    "python_compatibility_001": BatchExpectation(
        33,
        (
            "omega_engine/_tests_unit/test_nomos_urn_golden_parity.py",
            "omega_engine/_tests_unit/test_new_foundation_types.py",
            "omega_engine/_tests_unit/test_omega_engine_subsystems.py",
        ),
    ),
    "python_woland_001": BatchExpectation(
        24,
        (
            "omega_engine_woland/stage/tests/test_live_run_probe.py",
            "omega_engine/_tests_unit/test_omega_contracts_converted.py",
            "omega_engine/_tests_unit/"
            "test_c2s1_parity_classification_smoke.py",
        ),
    ),
}


def _sha256(payload: bytes) -> str:
    return hashlib.sha256(payload).hexdigest()


def _git(*arguments: str) -> bytes:
    completed = subprocess.run(
        ["git", *arguments],
        cwd=ROOT,
        capture_output=True,
        check=False,
    )
    assert completed.returncode == 0, completed.stderr.decode(
        "utf-8", errors="replace"
    )
    return completed.stdout


def _pinned_blob(relative: str) -> tuple[str, bytes]:
    listing = _git("ls-tree", "-z", PINNED_SOURCE, "--", relative)
    assert listing.endswith(b"\0"), f"missing pinned tree entry: {relative}"
    records = listing[:-1].split(b"\0")
    assert len(records) == 1, f"ambiguous pinned tree entry: {relative}"
    header, observed_path = records[0].split(b"\t", 1)
    _mode, object_type, blob_oid = header.decode("ascii").split()
    assert object_type == "blob"
    assert observed_path.decode("utf-8") == relative
    payload = _git("cat-file", "blob", blob_oid)
    return blob_oid, payload


def _assert_blob_identity(identity: object, expected_path: str) -> None:
    assert isinstance(identity, dict)
    assert identity["path"] == expected_path
    blob_oid, payload = _pinned_blob(expected_path)
    assert identity["blob_oid"] == blob_oid
    assert identity["blob_bytes"] == len(payload)
    assert identity["blob_sha256"] == _sha256(payload)

    # A clean Windows checkout can apply Git text conversion.  These fields
    # describe that captured worktree, not the raw Git blob, so do not equate
    # them unless the bytes actually coincide.
    assert isinstance(identity["worktree_bytes"], int)
    assert identity["worktree_bytes"] >= 0
    worktree_sha256 = identity["worktree_sha256"]
    assert isinstance(worktree_sha256, str)
    assert len(worktree_sha256) == 64
    assert all(character in "0123456789abcdef" for character in worktree_sha256)


def _tag(element: ET.Element) -> str:
    return element.tag.rsplit("}", 1)[-1]


def _independent_junit_counts(
    payload: bytes,
    expected_test_files: tuple[str, str, str],
) -> dict[str, int]:
    document = ET.fromstring(payload)
    assert _tag(document) in {"testsuite", "testsuites"}
    cases = [element for element in document.iter() if _tag(element) == "testcase"]
    expected_modules = {
        str(PurePosixPath(path).with_suffix("")).replace("/", ".")
        for path in expected_test_files
    }
    identities: set[tuple[str, str]] = set()
    counts = {
        "testcase_records": len(cases),
        "completed_body_records": 0,
        "passed": 0,
        "failed": 0,
        "errors": 0,
        "skipped": 0,
        "xfailed": 0,
    }
    for case in cases:
        classname = case.attrib.get("classname", "")
        name = case.attrib.get("name", "")
        assert classname and name
        identity = (classname, name)
        assert identity not in identities, f"duplicate JUnit testcase: {identity!r}"
        identities.add(identity)
        assert any(
            classname == module or classname.startswith(f"{module}.")
            for module in expected_modules
        ), f"JUnit testcase outside declared modules: {identity!r}"
        children = list(case)
        errors = [child for child in children if _tag(child) == "error"]
        failures = [child for child in children if _tag(child) == "failure"]
        skips = [child for child in children if _tag(child) == "skipped"]
        if errors:
            counts["errors"] += 1
        elif failures:
            counts["failed"] += 1
            counts["completed_body_records"] += 1
        elif skips:
            types = {child.attrib.get("type", "").casefold() for child in skips}
            if "pytest.xfail" in types:
                counts["xfailed"] += 1
                counts["completed_body_records"] += 1
            else:
                counts["skipped"] += 1
        else:
            counts["passed"] += 1
            counts["completed_body_records"] += 1
    return counts


def _independent_session_stats(payload: bytes) -> dict[str, int]:
    document = json.loads(payload)
    assert set(document) == {"schema", "testscollected", "exitstatus", "role"}
    assert document["schema"] == "omega.windows-python-campaign.pytest-session.v1"
    assert document["role"] == "pytest-controller"
    for field in ("testscollected", "exitstatus"):
        assert isinstance(document[field], int) and not isinstance(
            document[field], bool
        )
        assert document[field] >= 0
    return {
        "testscollected": document["testscollected"],
        "exitstatus": document["exitstatus"],
    }


def _utc(value: object) -> datetime:
    assert isinstance(value, str)
    parsed = datetime.fromisoformat(value)
    assert parsed.utcoffset() == timedelta(0)
    return parsed


def _option_values(argv: list[str], option: str) -> list[str]:
    indexes = [index for index, value in enumerate(argv) if value == option]
    assert all(index + 1 < len(argv) for index in indexes)
    return [argv[index + 1] for index in indexes]


def test_declared_receipt_inventory_and_pinned_tree_are_exact() -> None:
    assert _git("cat-file", "-t", PINNED_SOURCE).strip() == b"commit"
    assert _git("rev-parse", f"{PINNED_SOURCE}^{{tree}}").decode().strip() == PINNED_TREE

    observed = {
        path.name
        for path in EVIDENCE_ROOT.glob("python_*_001")
        if path.is_dir()
    }
    assert observed == set(BATCHES)
    assert sum(batch.collected for batch in BATCHES.values()) == 467

    tree_paths = _git(
        "ls-tree", "-r", "--name-only", "-z", PINNED_SOURCE
    ).decode("utf-8").split("\0")[:-1]
    lockfiles = {
        path for path in tree_paths if PurePosixPath(path).name in LOCKFILE_NAMES
    }
    assert lockfiles == EXPECTED_LOCKFILES


@pytest.mark.parametrize(("batch_name", "expected"), BATCHES.items())
def test_bounded_python_receipt_replays_exact_evidence_and_git_objects(
    batch_name: str,
    expected: BatchExpectation,
) -> None:
    evidence = EVIDENCE_ROOT / batch_name
    assert evidence.is_dir() and not evidence.is_symlink()
    files = {path.name: path for path in evidence.iterdir()}
    assert set(files) == EXPECTED_FILES
    assert all(path.is_file() and not path.is_symlink() for path in files.values())

    receipt = json.loads(files["receipt.json"].read_bytes())
    assert receipt["schema"] == "omega.windows-python-campaign.batch.v1"
    assert receipt["authority_effect"] == "None"
    assert receipt["status"] == "PASS"
    assert receipt["failure_reasons"] == []
    assert receipt["source_commit"] == PINNED_SOURCE
    assert receipt["source_tree"] == PINNED_TREE
    assert receipt["source_clean_before"] is True
    assert receipt["tracked_dirty"] is False
    assert receipt["untracked_paths"] == []
    assert receipt["source_unchanged_after"] is True
    assert receipt["source_after"] == {
        "commit": PINNED_SOURCE,
        "tree": PINNED_TREE,
        "status_sha256": EMPTY_SHA256,
    }

    started = _utc(receipt["started_utc"])
    finished = _utc(receipt["finished_utc"])
    assert started <= finished
    assert receipt["host"]["system"] == "Windows"
    assert receipt["python"]["implementation"] == "CPython"
    assert set(receipt["dependencies"]) == {
        "pytest",
        "xdist",
        "pydantic",
        "PyYAML",
    }
    assert all(receipt["dependencies"].values())
    assert receipt["process_environment"] == {
        "MKL_NUM_THREADS": "1",
        "OMP_NUM_THREADS": "1",
        "OPENBLAS_NUM_THREADS": "1",
        "PYTHONDONTWRITEBYTECODE": "1",
    }
    assert {
        "native or Rust verification",
        "broad Python-suite coverage",
        "live provider behavior",
        "Linux portability",
        "campaign completion",
    } <= set(receipt["nonclaims"])

    assert set(receipt["artifacts"]) == {"pytest.junit.xml", "pytest.session.json"}
    for artifact_name, recorded in receipt["artifacts"].items():
        payload = files[artifact_name].read_bytes()
        assert recorded == {"bytes": len(payload), "sha256": _sha256(payload)}

    commands = receipt["commands"]
    assert len(commands) == 1
    command = commands[0]
    assert command["name"] == "pytest-batch"
    assert command["exit_code"] == 0
    assert command["failure"] is None
    assert command["stdin_sha256"] is None
    command_started = _utc(command["started_utc"])
    command_finished = _utc(command["finished_utc"])
    assert started <= command_started <= command_finished <= finished
    for stream in ("stdout", "stderr"):
        payload = files[f"pytest-batch.{stream}.log"].read_bytes()
        assert command[f"{stream}_sha256"] == _sha256(payload)

    argv = command["argv"]
    assert argv[0] == receipt["python"]["executable"]
    assert argv[1:4] == ["-m", "pytest", "-q"]
    assert _option_values(argv, "-p") == [
        "no:cacheprovider",
        "anomalon.omega_engine.operations.use_cases.verification."
        "windows_python_campaign_batch",
    ]
    assert _option_values(argv, "-n") == ["8"]
    assert "--import-mode=importlib" in argv
    assert _option_values(argv, "-o") == ["xfail_strict=true"]
    assert PureWindowsPath(_option_values(argv, "--junitxml")[0]).name == (
        "pytest.junit.xml"
    )
    assert PureWindowsPath(
        _option_values(argv, "--omega-campaign-session-json")[0]
    ).name == "pytest.session.json"
    assert _option_values(argv, "--basetemp") == [receipt["pytest"]["basetemp"]]
    assert tuple(argv[-len(expected.test_files) :]) == expected.test_files

    scope = receipt["scope"]
    assert scope["maximum_test_files"] == 3
    assert scope["selected_count"] == len(expected.test_files)
    assert 1 <= scope["selected_count"] <= 3
    selected = scope["selected_test_files"]
    assert tuple(row["path"] for row in selected) == expected.test_files
    assert len(set(expected.test_files)) == len(expected.test_files)
    assert all(PurePosixPath(path).suffix == ".py" for path in expected.test_files)
    for identity, expected_path in zip(selected, expected.test_files, strict=True):
        _assert_blob_identity(identity, expected_path)
    _assert_blob_identity(receipt["runner"], RUNNER_PATH)

    assert receipt["lockfile_scope"] == (
        "all tracked files with recognized lockfile basenames"
    )
    assert set(receipt["lockfiles"]) == EXPECTED_LOCKFILES
    for lockfile, identity in receipt["lockfiles"].items():
        _assert_blob_identity(identity, lockfile)

    junit_counts = _independent_junit_counts(
        files["pytest.junit.xml"].read_bytes(),
        expected.test_files,
    )
    session_stats = _independent_session_stats(
        files["pytest.session.json"].read_bytes()
    )
    counts = {
        "collected": session_stats["testscollected"],
        "executed": junit_counts["completed_body_records"],
        "passed": junit_counts["passed"],
        "failed": junit_counts["failed"],
        "errors": junit_counts["errors"],
        "skipped": junit_counts["skipped"],
        "xfailed": junit_counts["xfailed"],
        "junit_testcase_records": junit_counts["testcase_records"],
    }
    assert receipt["pytest"]["junit_counts"] == junit_counts
    assert receipt["pytest"]["session_stats"] == session_stats
    assert receipt["pytest"]["counts"] == counts
    assert receipt["pytest"]["exit_code"] == command["exit_code"]
    assert session_stats["exitstatus"] == command["exit_code"] == 0
    assert counts["collected"] == expected.collected
    assert counts["junit_testcase_records"] == expected.collected
    assert counts["executed"] == expected.collected
    assert counts["passed"] == expected.collected
    assert counts["failed"] == 0
    assert counts["errors"] == 0
    assert counts["skipped"] == 0
    assert counts["xfailed"] == 0
