"""Pure validation and JUnit tests for the bounded Windows Python runner."""

from __future__ import annotations

from pathlib import Path
from types import SimpleNamespace

import pytest

from anomalon.omega_engine.operations.use_cases.verification.windows_campaign_preflight import (
    PreflightError,
)
from anomalon.omega_engine.operations.use_cases.verification.windows_python_campaign_batch import (
    PROCESS_ENVIRONMENT,
    classify_batch,
    combine_counts,
    parse_junit,
    parse_session_stats,
    pytest_sessionfinish,
    require_clean_status,
    validate_external_new,
    validate_test_files,
)


def _suite(*cases: str) -> bytes:
    return (
        '<testsuites><testsuite name="campaign">'
        + "".join(cases)
        + "</testsuite></testsuites>"
    ).encode("utf-8")


def _case(outcome: str = "") -> str:
    return f'<testcase classname="bounded" name="case">{outcome}</testcase>'


def _verdict(payload: bytes, *, exit_code: int | None = 0) -> dict:
    junit_counts = parse_junit(payload)
    session_stats = parse_session_stats(
        (
            '{"schema":"omega.windows-python-campaign.pytest-session.v1",'
            f'"testscollected":{junit_counts["testcase_records"]},'
            '"exitstatus":0,"role":"pytest-controller"}'
        ).encode("utf-8")
    )
    counts = combine_counts(junit_counts, session_stats)
    return classify_batch(
        counts,
        exit_code=exit_code,
        producer_failure=None,
        evidence_failures=(),
    )


def test_explicit_tracked_python_files_are_bounded_and_canonical(tmp_path: Path) -> None:
    root = tmp_path / "repo"
    tests = root / "tests"
    tests.mkdir(parents=True)
    for name in ("test_one.py", "test_two.py", "campaign_case.py"):
        (tests / name).write_text("def test_case(): pass\n", encoding="utf-8")
    tracked = {
        f"tests/{name}"
        for name in ("test_one.py", "test_two.py", "campaign_case.py")
    }

    assert validate_test_files(
        root,
        ["tests\\test_one.py", "tests/test_two.py", "tests/campaign_case.py"],
        tracked,
    ) == ["tests/test_one.py", "tests/test_two.py", "tests/campaign_case.py"]

    invalid = root / "tests" / "test_untracked.py"
    invalid.write_text("def test_case(): pass\n", encoding="utf-8")
    for requested, refusal in (
        ([], "TEST_FILE_COUNT_INVALID"),
        (["tests/test_one.py"] * 4, "TEST_FILE_COUNT_INVALID"),
        (["tests/*.py"], "TEST_FILE_NOT_EXPLICIT_RELATIVE_PATH"),
        (["../test_one.py"], "TEST_FILE_NOT_EXPLICIT_RELATIVE_PATH"),
        ([str((tests / "test_one.py").resolve())], "TEST_FILE_NOT_EXPLICIT_RELATIVE_PATH"),
        (["tests/not_python.txt"], "TEST_FILE_NOT_PYTHON_FILE"),
        (["tests/test_missing.py"], "TEST_FILE_MISSING"),
        (["tests/test_untracked.py"], "TEST_FILE_UNTRACKED"),
        (["tests/test_one.py", "tests\\test_one.py"], "TEST_FILE_DUPLICATE"),
    ):
        with pytest.raises(PreflightError, match=refusal):
            validate_test_files(root, requested, tracked)


def test_clean_inputs_and_new_external_paths_fail_closed(tmp_path: Path) -> None:
    require_clean_status(b"")
    for dirty in (b" M tracked.py\0", b"?? untracked.py\0"):
        with pytest.raises(PreflightError, match="CLEAN_WORKTREE_REQUIRED"):
            require_clean_status(dirty)

    root = tmp_path / "repo"
    root.mkdir()
    external = tmp_path / "evidence-new"
    assert validate_external_new(root, external, "REPORT_DIRECTORY") == external.resolve()
    with pytest.raises(PreflightError, match="MUST_BE_EXTERNAL"):
        validate_external_new(root, root / "new", "REPORT_DIRECTORY")
    external.mkdir()
    with pytest.raises(PreflightError, match="MUST_BE_NEW"):
        validate_external_new(root, external, "REPORT_DIRECTORY")


def test_junit_positive_population_reports_exact_counts() -> None:
    payload = _suite(_case(), _case('<failure message="assertion"/>'))
    counts = parse_junit(payload)
    assert counts == {
        "testcase_records": 2,
        "completed_body_records": 2,
        "passed": 1,
        "failed": 1,
        "errors": 0,
        "skipped": 0,
        "xfailed": 0,
    }
    assert _verdict(_suite(_case())) == {"status": "PASS", "reasons": []}
    assert "FAILED_TESTS:1" in _verdict(payload)["reasons"]


@pytest.mark.parametrize(
    "payload, expected_counts, expected_reasons",
    [
        (
            _suite(),
            {"testcase_records": 0, "completed_body_records": 0},
            {"NO_COLLECTED_TESTS", "NO_EXECUTED_TESTS"},
        ),
        (
            _suite(_case('<skipped type="pytest.skip" message="not available"/>')),
            {"testcase_records": 1, "completed_body_records": 0, "skipped": 1},
            {"NO_EXECUTED_TESTS", "SKIPPED_TESTS:1"},
        ),
        (
            _suite(_case('<skipped type="pytest.xfail" message="known gap"/>')),
            {"testcase_records": 1, "completed_body_records": 1, "xfailed": 1},
            {"XFAILED_TESTS:1"},
        ),
        (
            _suite(_case('<error message="fixture setup failed"/>')),
            {"testcase_records": 1, "completed_body_records": 0, "errors": 1},
            {"NO_EXECUTED_TESTS", "TEST_OR_SETUP_ERRORS:1"},
        ),
    ],
)
def test_zero_skip_xfail_and_setup_error_are_not_passing_evidence(
    payload: bytes,
    expected_counts: dict[str, int],
    expected_reasons: set[str],
) -> None:
    counts = parse_junit(payload)
    for field, expected in expected_counts.items():
        assert counts[field] == expected
    combined = combine_counts(
        counts,
        {"testscollected": counts["testcase_records"], "exitstatus": 0},
    )
    verdict = classify_batch(
        combined,
        exit_code=0,
        producer_failure=None,
        evidence_failures=(),
    )
    assert verdict["status"] == "FAILED"
    assert expected_reasons <= set(verdict["reasons"])


def test_missing_xml_and_failed_producer_remain_failed() -> None:
    missing = classify_batch(
        None,
        exit_code=0,
        producer_failure=None,
        evidence_failures=("JUNIT_XML_MISSING_OR_UNSAFE",),
    )
    assert missing == {
        "status": "FAILED",
        "reasons": ["JUNIT_XML_MISSING_OR_UNSAFE", "TEST_COUNTS_MISSING"],
    }

    junit_counts = parse_junit(_suite(_case()))
    passing_counts = combine_counts(
        junit_counts,
        {"testscollected": 1, "exitstatus": 2},
    )
    producer_failed = classify_batch(
        passing_counts,
        exit_code=2,
        producer_failure="pytest-batch: 2",
        evidence_failures=(),
    )
    assert producer_failed["status"] == "FAILED"
    assert producer_failed["reasons"][:2] == [
        "PYTEST_PRODUCER_FAILURE",
        "PYTEST_EXIT_NONZERO:2",
    ]


def test_invalid_junit_is_a_setup_failure_not_a_test_count() -> None:
    with pytest.raises(PreflightError, match="JUNIT_XML_INVALID"):
        parse_junit(b"<testsuite>")
    with pytest.raises(PreflightError, match="JUNIT_XML_ROOT_INVALID"):
        parse_junit(b"<not-tests />")


def test_session_count_is_authoritative_and_mismatch_fails_closed() -> None:
    stats = parse_session_stats(
        b'{"schema":"omega.windows-python-campaign.pytest-session.v1",'
        b'"testscollected":2,"exitstatus":0,"role":"pytest-controller"}'
    )
    junit_counts = parse_junit(_suite(_case()))
    combined = combine_counts(junit_counts, stats)
    assert combined["collected"] == 2
    assert combined["junit_testcase_records"] == 1
    verdict = classify_batch(
        combined,
        exit_code=0,
        producer_failure=None,
        evidence_failures=(),
    )
    assert verdict["status"] == "FAILED"
    assert "JUNIT_SESSION_COUNT_MISMATCH:1!=2" in verdict["reasons"]


def test_missing_counts_and_invalid_session_metadata_fail_closed() -> None:
    assert classify_batch(
        None,
        exit_code=0,
        producer_failure=None,
        evidence_failures=(),
    ) == {"status": "FAILED", "reasons": ["TEST_COUNTS_MISSING"]}
    for payload in (
        b"not-json",
        b'{}',
        b'{"schema":"omega.windows-python-campaign.pytest-session.v1",'
        b'"testscollected":true,"exitstatus":0,"role":"pytest-controller"}',
    ):
        with pytest.raises(PreflightError, match="PYTEST_SESSION_JSON"):
            parse_session_stats(payload)


def test_child_process_thread_limits_are_explicit_and_local() -> None:
    assert PROCESS_ENVIRONMENT == {
        "PYTHONDONTWRITEBYTECODE": "1",
        "OPENBLAS_NUM_THREADS": "1",
        "OMP_NUM_THREADS": "1",
        "MKL_NUM_THREADS": "1",
    }


def test_session_hook_writes_only_controller_collection_metadata(
    tmp_path: Path,
) -> None:
    destination = tmp_path / "controller.json"

    class Config:
        @staticmethod
        def getoption(name: str, default: object = None) -> str:
            assert name == "omega_campaign_session_json"
            return str(destination)

    pytest_sessionfinish(
        SimpleNamespace(config=Config(), testscollected=3),
        0,
    )
    assert parse_session_stats(destination.read_bytes()) == {
        "testscollected": 3,
        "exitstatus": 0,
    }

    worker_destination = tmp_path / "worker.json"

    class WorkerConfig(Config):
        workerinput = {}

        @staticmethod
        def getoption(name: str, default: object = None) -> str:
            assert name == "omega_campaign_session_json"
            return str(worker_destination)

    pytest_sessionfinish(
        SimpleNamespace(config=WorkerConfig(), testscollected=3),
        0,
    )
    assert not worker_destination.exists()
