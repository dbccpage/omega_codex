"""K0-A pytest witness plugin: skips and expected failures are fatal.

AuthorityEffect: None.  This plugin changes only pytest's diagnostic exit
status; it grants no execution, repository, policy, or landing authority.  Its
outer hookwrapper closes ordinary hook-order resetters.  It cannot establish
cryptographic terminality or isolate a malicious same-process plugin before S1.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any, Literal

import pytest

AUTHORITY_EFFECT = None
CREATES_EXECUTION_AUTHORITY = False

_VIOLATIONS: pytest.StashKey[list[str]] = pytest.StashKey()


@dataclass(frozen=True, slots=True)
class K0AStrictWitnessSummary:
    """Pure authority-null summary for a later isolated outer host."""

    violations: tuple[str, ...]
    authority_effect: None = None
    creates_execution_authority: Literal[False] = False

    @property
    def refused(self) -> bool:
        return bool(self.violations)


def summarize_strict_witness(
    violations: Sequence[str],
) -> K0AStrictWitnessSummary:
    """Return an immutable, de-duplicated summary without mutating pytest."""

    return K0AStrictWitnessSummary(tuple(dict.fromkeys(violations)))


def pytest_configure(config: pytest.Config) -> None:
    """Initialize session-local violation storage."""

    config.stash[_VIOLATIONS] = []


def _record(config: pytest.Config, value: str) -> None:
    violations = config.stash.setdefault(_VIOLATIONS, [])
    if value not in violations:
        violations.append(value)


@pytest.hookimpl(hookwrapper=True)
def pytest_make_collect_report(collector: pytest.Collector) -> Any:
    """Treat a collection-time skip as a witness failure."""

    outcome = yield
    report: pytest.CollectReport = outcome.get_result()
    if report.skipped:
        _record(collector.config, f"SKIP during collection: {report.nodeid}")


@pytest.hookimpl(hookwrapper=True)
def pytest_runtest_makereport(item: pytest.Item, call: pytest.CallInfo[Any]) -> Any:
    """Record every skip, xfail, or xpass at any test phase."""

    del call
    outcome = yield
    report: pytest.TestReport = outcome.get_result()
    was_xfail: Any = getattr(report, "wasxfail", None)
    if was_xfail is not None:
        result = "XPASS" if report.passed else "XFAIL"
        _record(item.config, f"{result}: {report.nodeid}")
    elif report.skipped:
        _record(item.config, f"SKIP: {report.nodeid}")


@pytest.hookimpl(hookwrapper=True, tryfirst=True)
def pytest_sessionfinish(
    session: pytest.Session, exitstatus: int | pytest.ExitCode
) -> Any:
    """Refuse after all ordinary inner session-finish hooks have returned."""

    del exitstatus
    yield
    summary = summarize_strict_witness(session.config.stash.get(_VIOLATIONS, []))
    if summary.refused:
        session.exitstatus = pytest.ExitCode.TESTS_FAILED


def pytest_terminal_summary(
    terminalreporter: Any, exitstatus: int, config: pytest.Config
) -> None:
    """Render a short, explicit account of the fatal witness states."""

    del exitstatus
    summary = summarize_strict_witness(config.stash.get(_VIOLATIONS, []))
    if summary.refused:
        terminalreporter.write_sep(
            "=", "K0-A strict witness refusals (AuthorityEffect: None)"
        )
        for violation in summary.violations:
            terminalreporter.write_line(violation)
