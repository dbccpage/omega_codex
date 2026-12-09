"""Behavioral tests for the K0-A strict pytest witness plugin."""

from __future__ import annotations

import pytest

from anomalon.omega_engine.operations.tests.k0_a_pytest_plugin import summarize_strict_witness

pytest_plugins = ("pytester",)

_PLUGIN = "anomalon.omega_engine.operations.tests.k0_a_pytest_plugin"


def _run(
    pytester: pytest.Pytester, source: str, *, conftest: str | None = None
) -> pytest.RunResult:
    pytester.makepyfile(test_witness=source)
    if conftest is not None:
        pytester.makeconftest(conftest)
    return pytester.runpytest("-q", "-p", _PLUGIN)


def test_plugin_leaves_clean_session_successful(pytester: pytest.Pytester) -> None:
    result = _run(pytester, "def test_clean():\n    assert True\n")
    assert result.ret == pytest.ExitCode.OK
    result.assert_outcomes(passed=1)


def test_plugin_fails_session_with_skip(pytester: pytest.Pytester) -> None:
    result = _run(
        pytester, "import pytest\n\ndef test_skip():\n    pytest.skip('no')\n"
    )
    assert result.ret == pytest.ExitCode.TESTS_FAILED
    result.assert_outcomes(skipped=1)
    result.stdout.fnmatch_lines(["*SKIP: *test_skip*"])


def test_plugin_fails_session_with_xfail(pytester: pytest.Pytester) -> None:
    result = _run(
        pytester,
        "import pytest\n\n@pytest.mark.xfail(reason='known')\ndef test_xfail():\n    assert False\n",
    )
    assert result.ret == pytest.ExitCode.TESTS_FAILED
    result.assert_outcomes(xfailed=1)
    result.stdout.fnmatch_lines(["*XFAIL: *test_xfail*"])


def test_plugin_fails_session_with_xpass(pytester: pytest.Pytester) -> None:
    result = _run(
        pytester,
        "import pytest\n\n@pytest.mark.xfail(reason='known')\ndef test_xpass():\n    assert True\n",
    )
    assert result.ret == pytest.ExitCode.TESTS_FAILED
    result.assert_outcomes(xpassed=1)
    result.stdout.fnmatch_lines(["*XPASS: *test_xpass*"])


def test_plugin_outer_wrapper_refuses_later_trylast_exit_reset(
    pytester: pytest.Pytester,
) -> None:
    result = _run(
        pytester,
        "import pytest\n\ndef test_skip():\n    pytest.skip('no')\n",
        conftest=(
            "import pytest\n\n"
            "@pytest.hookimpl(trylast=True)\n"
            "def pytest_sessionfinish(session, exitstatus):\n"
            "    del exitstatus\n"
            "    session.exitstatus = pytest.ExitCode.OK\n"
        ),
    )
    assert result.ret == pytest.ExitCode.TESTS_FAILED
    result.assert_outcomes(skipped=1)


def test_plugin_summary_is_pure_deduplicated_and_authority_null() -> None:
    source = ["SKIP: test_one", "SKIP: test_one", "XFAIL: test_two"]
    summary = summarize_strict_witness(source)
    assert summary.violations == ("SKIP: test_one", "XFAIL: test_two")
    assert summary.refused is True
    assert summary.authority_effect is None
    assert summary.creates_execution_authority is False
    assert source == ["SKIP: test_one", "SKIP: test_one", "XFAIL: test_two"]
