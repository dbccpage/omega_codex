"""
Tier 2 — Temporal Monitor: LTL-lite automata over execution traces.

Supports:
    Always( P ⇒ Eventually≤k ( Q₁ | Q₂ | … ) )
    Always( MONOTONIC( field ) )
    RequireEntry( P )   — anti-vacuity clause (R9 defense)

The monitor is *post-hoc*: it receives the full trace after routing
and checks whether every temporal contract held.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum, auto
from typing import FrozenSet, List, Optional, Sequence, Tuple

from anomalon_kernel.domain.invariants.errors import TemporalViolation

# ---------------------------------------------------------------------------
# Temporal Spec — a single LTL-lite contract
# ---------------------------------------------------------------------------

class SpecKind(Enum):
    """The kind of temporal specification."""
    RESPONSE = auto()      # Always( P ⇒ Eventually≤k (Q1 | Q2) )
    MONOTONIC = auto()     # Always( field[t+1] < field[t] )
    REQUIRE_ENTRY = auto() # RequireEntry( P )


@dataclass(frozen=True)
class TemporalSpec:
    """A single temporal contract.

    For RESPONSE:
        trigger   = the event that opens the obligation
        responses = the set of events that discharge it
        bound     = max steps allowed before discharge

    For MONOTONIC:
        field_name = the field that must strictly decrease

    For REQUIRE_ENTRY:
        trigger = the event that must appear at least once
    """

    kind: SpecKind
    name: str
    trigger: str = ""
    responses: FrozenSet[str] = field(default_factory=frozenset)
    bound: int = 0
    field_name: str = ""
    require_entry: bool = False


# ---------------------------------------------------------------------------
# Temporal Verdict — result of checking one spec against a trace
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SpecVerdict:
    """Verdict for a single temporal spec."""

    spec_name: str
    passed: bool
    entered: bool = True
    message: str = ""
    violation_index: Optional[int] = None


@dataclass(frozen=True)
class TemporalVerdict:
    """Aggregate verdict across all specs."""

    all_passed: bool
    verdicts: Tuple[SpecVerdict, ...]

    @property
    def failures(self) -> Tuple[SpecVerdict, ...]:
        return tuple(v for v in self.verdicts if not v.passed)


# ---------------------------------------------------------------------------
# Temporal Monitor — the checker
# ---------------------------------------------------------------------------

class TemporalMonitor:
    """Checks execution traces against registered temporal specs.

    Usage::

        monitor = TemporalMonitor()
        monitor.register(TemporalSpec(
            kind=SpecKind.RESPONSE,
            name="ARE_bounded_liveness",
            trigger="ARE",
            responses=frozenset({"Commit", "Abort"}),
            bound=2,
        ))
        verdict = monitor.check(("ARE", "X", "Commit"))
        assert verdict.all_passed
    """

    def __init__(self) -> None:
        self._specs: List[TemporalSpec] = []

    def register(self, spec: TemporalSpec) -> None:
        """Register a temporal contract."""
        self._specs.append(spec)

    # -- main check -----------------------------------------------------

    def check(
        self,
        trace: Sequence[str],
        fuel_values: Optional[Sequence[int]] = None,
    ) -> TemporalVerdict:
        """Check *trace* against all registered specs.

        Parameters
        ----------
        trace : sequence of step names
        fuel_values : optional parallel sequence of fuel readings
                      (required for MONOTONIC specs)
        """
        verdicts: List[SpecVerdict] = []
        for spec in self._specs:
            if spec.kind == SpecKind.RESPONSE:
                verdicts.append(self._check_response(spec, trace))
            elif spec.kind == SpecKind.MONOTONIC:
                verdicts.append(
                    self._check_monotonic(spec, fuel_values or ())
                )
            elif spec.kind == SpecKind.REQUIRE_ENTRY:
                verdicts.append(self._check_require_entry(spec, trace))

        all_ok = all(v.passed for v in verdicts)
        return TemporalVerdict(
            all_passed=all_ok, verdicts=tuple(verdicts)
        )

    # -- RESPONSE -------------------------------------------------------

    def _check_response(
        self, spec: TemporalSpec, trace: Sequence[str]
    ) -> SpecVerdict:
        """Always( trigger ⇒ Eventually≤bound (responses) ).

        For each occurrence of *trigger* in the trace, there must
        be a *response* within *bound* subsequent steps.  If the
        trigger never appears, the check is vacuously true **unless**
        a companion REQUIRE_ENTRY spec exists.
        """
        entered = False
        for i, step in enumerate(trace):
            if step == spec.trigger:
                entered = True
                # Look ahead up to `bound` steps
                window = trace[i + 1 : i + 1 + spec.bound]
                if not any(s in spec.responses for s in window):
                    return SpecVerdict(
                        spec_name=spec.name,
                        passed=False,
                        entered=True,
                        message=(
                            f"Trigger '{spec.trigger}' at index {i} "
                            f"not followed by {set(spec.responses)} "
                            f"within {spec.bound} steps"
                        ),
                        violation_index=i,
                    )

        return SpecVerdict(
            spec_name=spec.name, passed=True, entered=entered
        )

    # -- MONOTONIC ------------------------------------------------------

    def _check_monotonic(
        self, spec: TemporalSpec, values: Sequence[int]
    ) -> SpecVerdict:
        """Always( values[t+1] < values[t] )."""
        for i in range(1, len(values)):
            if values[i] >= values[i - 1]:
                return SpecVerdict(
                    spec_name=spec.name,
                    passed=False,
                    entered=True,
                    message=(
                        f"{spec.field_name}[{i}]={values[i]} >= "
                        f"{spec.field_name}[{i-1}]={values[i-1]}"
                    ),
                    violation_index=i,
                )
        return SpecVerdict(
            spec_name=spec.name,
            passed=True,
            entered=len(values) > 1,
        )

    # -- REQUIRE_ENTRY --------------------------------------------------

    def _check_require_entry(
        self, spec: TemporalSpec, trace: Sequence[str]
    ) -> SpecVerdict:
        """Anti-vacuity: *trigger* must appear at least once."""
        entered = spec.trigger in trace
        return SpecVerdict(
            spec_name=spec.name,
            passed=entered,
            entered=entered,
            message="" if entered else (
                f"RequireEntry({spec.trigger}) violated — "
                f"'{spec.trigger}' never appeared in trace"
            ),
        )

    # -- conversion to errors -------------------------------------------

    def check_or_raise(
        self,
        trace: Sequence[str],
        fuel_values: Optional[Sequence[int]] = None,
    ) -> TemporalVerdict:
        """Check and return verdict; caller inspects failures."""
        return self.check(trace, fuel_values)

    def to_errors(
        self,
        verdict: TemporalVerdict,
        trace: Sequence[str] = (),
    ) -> Tuple[TemporalViolation, ...]:
        """Convert failed verdicts to TemporalViolation errors.

        Parameters
        ----------
        verdict : the aggregate verdict to convert
        trace   : the execution trace that was checked (attached to each error
                  for debugging/forensics)
        """
        trace_tuple = tuple(trace)
        return tuple(
            TemporalViolation(
                code="TEMPORAL_VIOLATION",
                message=v.message,
                contract=v.spec_name,
                trace=trace_tuple,
            )
            for v in verdict.failures
        )

    # -- introspection --------------------------------------------------

    @property
    def spec_count(self) -> int:
        return len(self._specs)

    @property
    def spec_names(self) -> Tuple[str, ...]:
        return tuple(s.name for s in self._specs)
