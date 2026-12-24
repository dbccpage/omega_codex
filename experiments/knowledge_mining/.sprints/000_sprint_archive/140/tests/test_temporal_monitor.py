"""Tests for Tier 2 — Temporal Monitor (LTL-lite automata)."""
from __future__ import annotations

import pytest

from anomalon_kernel.domain.invariants.temporal_monitor import (
    SpecKind,
    TemporalMonitor,
    TemporalSpec,
)


@pytest.fixture()
def monitor_with_are() -> TemporalMonitor:
    """Monitor with the ARE bounded-liveness spec."""
    m = TemporalMonitor()
    m.register(
        TemporalSpec(
            kind=SpecKind.RESPONSE,
            name="ARE_bounded_liveness",
            trigger="ARE",
            responses=frozenset({"Commit", "Abort"}),
            bound=2,
        )
    )
    return m


@pytest.fixture()
def monitor_with_monkey_jester() -> TemporalMonitor:
    """Monitor with the Monkey→Jester sequencing spec."""
    m = TemporalMonitor()
    m.register(
        TemporalSpec(
            kind=SpecKind.RESPONSE,
            name="Monkey_Jester_sequence",
            trigger="MONKEY",
            responses=frozenset({"JESTER"}),
            bound=1,
        )
    )
    return m


class TestResponseSpec:
    """Always( P ⇒ Eventually≤k (Q1 | Q2) )."""

    def test_are_commit_within_bound(
        self, monitor_with_are: TemporalMonitor
    ) -> None:
        verdict = monitor_with_are.check(("ARE", "Commit"))
        assert verdict.all_passed

    def test_are_abort_within_bound(
        self, monitor_with_are: TemporalMonitor
    ) -> None:
        verdict = monitor_with_are.check(("ARE", "X", "Abort"))
        assert verdict.all_passed

    def test_are_exceeded_bound(
        self, monitor_with_are: TemporalMonitor
    ) -> None:
        verdict = monitor_with_are.check(("ARE", "X", "Y", "Z"))
        assert not verdict.all_passed
        failures = verdict.failures
        assert len(failures) == 1
        assert failures[0].spec_name == "ARE_bounded_liveness"

    def test_are_at_exact_bound(
        self, monitor_with_are: TemporalMonitor
    ) -> None:
        """Within bound=2 means window is positions i+1, i+2."""
        verdict = monitor_with_are.check(("ARE", "X", "Commit"))
        assert verdict.all_passed

    def test_no_trigger_vacuously_true(
        self, monitor_with_are: TemporalMonitor
    ) -> None:
        verdict = monitor_with_are.check(("MONKEY", "JESTER", "SENTINEL"))
        assert verdict.all_passed
        # But entered=False for the ARE spec
        v = verdict.verdicts[0]
        assert not v.entered

    def test_multiple_triggers(
        self, monitor_with_are: TemporalMonitor
    ) -> None:
        """Both ARE occurrences must be satisfied."""
        # First ARE resolved by Commit, second by Abort
        verdict = monitor_with_are.check(
            ("ARE", "Commit", "ARE", "Abort")
        )
        assert verdict.all_passed

    def test_multiple_triggers_second_fails(
        self, monitor_with_are: TemporalMonitor
    ) -> None:
        verdict = monitor_with_are.check(
            ("ARE", "Commit", "ARE", "X", "Y", "Z")
        )
        assert not verdict.all_passed

    def test_monkey_then_jester(
        self, monitor_with_monkey_jester: TemporalMonitor
    ) -> None:
        verdict = monitor_with_monkey_jester.check(("MONKEY", "JESTER"))
        assert verdict.all_passed

    def test_monkey_without_jester(
        self, monitor_with_monkey_jester: TemporalMonitor
    ) -> None:
        verdict = monitor_with_monkey_jester.check(
            ("MONKEY", "SENTINEL")
        )
        assert not verdict.all_passed

    def test_empty_trace(
        self, monitor_with_are: TemporalMonitor
    ) -> None:
        verdict = monitor_with_are.check(())
        assert verdict.all_passed  # Vacuously true


class TestMonotonicSpec:
    """Always( fuel[t+1] < fuel[t] )."""

    def test_strictly_decreasing(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.MONOTONIC,
                name="fuel_monotonic",
                field_name="fuel",
            )
        )
        verdict = m.check((), fuel_values=[10, 9, 8, 7])
        assert verdict.all_passed

    def test_non_decreasing_fails(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.MONOTONIC,
                name="fuel_monotonic",
                field_name="fuel",
            )
        )
        verdict = m.check((), fuel_values=[10, 9, 10, 8])
        assert not verdict.all_passed

    def test_equal_values_fail(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.MONOTONIC,
                name="fuel_monotonic",
                field_name="fuel",
            )
        )
        verdict = m.check((), fuel_values=[10, 10, 9])
        assert not verdict.all_passed

    def test_single_value_passes(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.MONOTONIC,
                name="fuel_monotonic",
                field_name="fuel",
            )
        )
        verdict = m.check((), fuel_values=[10])
        assert verdict.all_passed


class TestRequireEntry:
    """Anti-vacuity: RequireEntry(P)."""

    def test_entry_present(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.REQUIRE_ENTRY,
                name="require_ARE",
                trigger="ARE",
            )
        )
        verdict = m.check(("MONKEY", "ARE", "Commit"))
        assert verdict.all_passed

    def test_entry_absent_fails(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.REQUIRE_ENTRY,
                name="require_ARE",
                trigger="ARE",
            )
        )
        verdict = m.check(("MONKEY", "JESTER", "SENTINEL"))
        assert not verdict.all_passed
        assert "never appeared" in verdict.failures[0].message


class TestMonitorComposite:
    """Multiple specs in one monitor."""

    def test_all_pass(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.RESPONSE,
                name="ARE_BL",
                trigger="ARE",
                responses=frozenset({"Commit"}),
                bound=2,
            )
        )
        m.register(
            TemporalSpec(
                kind=SpecKind.REQUIRE_ENTRY,
                name="require_ARE",
                trigger="ARE",
            )
        )
        verdict = m.check(("ARE", "Commit"))
        assert verdict.all_passed

    def test_one_fails(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.RESPONSE,
                name="ARE_BL",
                trigger="ARE",
                responses=frozenset({"Commit"}),
                bound=2,
            )
        )
        m.register(
            TemporalSpec(
                kind=SpecKind.REQUIRE_ENTRY,
                name="require_MONKEY",
                trigger="MONKEY",
            )
        )
        # ARE passes, but MONKEY never entered
        verdict = m.check(("ARE", "Commit"))
        assert not verdict.all_passed
        assert len(verdict.failures) == 1
        assert verdict.failures[0].spec_name == "require_MONKEY"

    def test_to_errors(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.REQUIRE_ENTRY,
                name="req_X",
                trigger="X",
            )
        )
        trace = ("A", "B")
        verdict = m.check(trace)
        errors = m.to_errors(verdict, trace=trace)
        assert len(errors) == 1
        assert errors[0].code == "TEMPORAL_VIOLATION"
        assert errors[0].trace == trace, "trace must propagate for forensics"
