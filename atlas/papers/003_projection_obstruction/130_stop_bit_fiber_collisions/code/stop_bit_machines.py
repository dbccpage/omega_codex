"""Deterministic write-only machine simulator for stop-bit fiber collisions.

Provides executable fixtures for the four operational dispositions
(Completed, Refused, Cyclic, Productive) from the pinned tree 13f5b5b248095eb2c63ad176ac8c1c916311d074:experiments/projection_obstruction
sources PO-022, PO-023, and `computation/paper.md`, together with the
1-state silent-cycle variant (`b_silent`, q -> q, no writes), bounded replay,
finite cycle detection, stopping observation h, disposition mapping,
collision checks, and state-trace comparison.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from enum import Enum

HALT_ACCEPT = "HALT-ACCEPT"
HALT_REJECT = "HALT-REJECT"
HALTING_STATES: frozenset[str] = frozenset({HALT_ACCEPT, HALT_REJECT})
DEFAULT_DEPTH = 64


class Disposition(str, Enum):
    """Four operational dispositions realized by the fixture machines."""

    COMPLETED = "Completed"
    REFUSED = "Refused"
    CYCLIC = "Cyclic"
    PRODUCTIVE = "Productive"


@dataclass(frozen=True)
class TransitionRule:
    """Single deterministic transition from a non-halting control state."""

    next_state: str
    write_symbol: str = ""

    def __post_init__(self) -> None:
        if len(self.write_symbol) > 1:
            raise ValueError(
                f"write_symbol must have length <= 1, got {len(self.write_symbol)}"
            )


@dataclass(frozen=True)
class Configuration:
    """Instantaneous configuration: control state and stage-relative finite tape."""

    state: str
    tape: str = ""


@dataclass(frozen=True)
class WriteOnlyMachine:
    """Deterministic finite-state write-only machine with absorbing halting states."""

    name: str
    initial_state: str
    transitions: Mapping[str, TransitionRule]
    disposition: Disposition

    def __post_init__(self) -> None:
        if (
            self.initial_state not in self.transitions
            and self.initial_state not in HALTING_STATES
        ):
            raise ValueError(
                f"initial_state {self.initial_state!r} missing from transitions"
            )
        for state in HALTING_STATES:
            if state in self.transitions:
                raise ValueError(
                    f"halting state {state!r} must be absorbing and cannot have transitions"
                )

    def step(self, config: Configuration) -> Configuration:
        """Advance one step; halting states are absorbing."""
        if config.state in HALTING_STATES:
            return config
        if config.state not in self.transitions:
            raise KeyError(f"no transition defined for state {config.state!r}")
        rule = self.transitions[config.state]
        return Configuration(
            state=rule.next_state,
            tape=config.tape + rule.write_symbol,
        )


@dataclass(frozen=True)
class MachineRun:
    """Bounded deterministic execution trace up to `depth` steps."""

    machine_name: str
    depth: int
    configurations: tuple[Configuration, ...]
    halted: bool
    halting_step: int | None
    final_configuration: Configuration
    stop_bit: int
    state_trace: tuple[str, ...]


@dataclass(frozen=True)
class CycleWitness:
    """Finite configuration-repeat witness for a non-halting cyclic machine."""

    machine_name: str
    period_start_step: int
    repeat_step: int
    period: int
    reachable_configurations: int
    repeated_configuration: Configuration


@dataclass(frozen=True)
class CollisionWitness:
    """Witness pair sharing a stop bit while occupying distinct dispositions."""

    left_machine: str
    right_machine: str
    shared_stop_bit: int
    left_disposition: Disposition
    right_disposition: Disposition
    is_collision: bool


B_C = WriteOnlyMachine(
    name="b_c",
    initial_state="q0",
    transitions={"q0": TransitionRule(next_state=HALT_ACCEPT, write_symbol="7")},
    disposition=Disposition.COMPLETED,
)

B_R = WriteOnlyMachine(
    name="b_r",
    initial_state="q0",
    transitions={"q0": TransitionRule(next_state=HALT_REJECT, write_symbol="")},
    disposition=Disposition.REFUSED,
)

B_Z = WriteOnlyMachine(
    name="b_z",
    initial_state="q0",
    transitions={
        "q0": TransitionRule(next_state="q1", write_symbol=""),
        "q1": TransitionRule(next_state="q0", write_symbol=""),
    },
    disposition=Disposition.CYCLIC,
)

B_P = WriteOnlyMachine(
    name="b_p",
    initial_state="q",
    transitions={"q": TransitionRule(next_state="q", write_symbol="1")},
    disposition=Disposition.PRODUCTIVE,
)

B_SILENT = WriteOnlyMachine(
    name="b_silent",
    initial_state="q",
    transitions={"q": TransitionRule(next_state="q", write_symbol="")},
    disposition=Disposition.CYCLIC,
)

PRIMARY_MACHINES: tuple[WriteOnlyMachine, ...] = (B_C, B_R, B_Z, B_P)
ALL_MACHINES: dict[str, WriteOnlyMachine] = {
    "b_c": B_C,
    "b_r": B_R,
    "b_z": B_Z,
    "b_p": B_P,
    "b_silent": B_SILENT,
}


def run_machine(
    machine: WriteOnlyMachine, depth: int = DEFAULT_DEPTH
) -> MachineRun:
    """Execute `machine` deterministically from step 0 through step `depth`."""
    if depth < 0:
        raise ValueError(f"depth must be non-negative, got {depth}")
    current = Configuration(state=machine.initial_state, tape="")
    configs: list[Configuration] = [current]
    halting_step: int | None = 0 if current.state in HALTING_STATES else None
    for step_idx in range(1, depth + 1):
        current = machine.step(current)
        if len(current.tape) > step_idx:
            raise RuntimeError(
                f"tape length {len(current.tape)} exceeded step {step_idx}"
            )
        configs.append(current)
        if halting_step is None and current.state in HALTING_STATES:
            halting_step = step_idx
    halted = halting_step is not None
    return MachineRun(
        machine_name=machine.name,
        depth=depth,
        configurations=tuple(configs),
        halted=halted,
        halting_step=halting_step,
        final_configuration=current,
        stop_bit=1 if halted else 0,
        state_trace=tuple(c.state for c in configs),
    )


def detect_cycle(
    machine: WriteOnlyMachine, max_steps: int = DEFAULT_DEPTH
) -> CycleWitness | None:
    """Detect the first non-halting configuration repeat within `max_steps`.

    Returns `None` if a halting state is entered or no repeat occurs up to
    `max_steps`.
    """
    if max_steps < 1:
        raise ValueError(f"max_steps must be >= 1, got {max_steps}")
    current = Configuration(state=machine.initial_state, tape="")
    if current.state in HALTING_STATES:
        return None
    seen: dict[Configuration, int] = {current: 0}
    for step_idx in range(1, max_steps + 1):
        current = machine.step(current)
        if current.state in HALTING_STATES:
            return None
        if current in seen:
            start_step = seen[current]
            return CycleWitness(
                machine_name=machine.name,
                period_start_step=start_step,
                repeat_step=step_idx,
                period=step_idx - start_step,
                reachable_configurations=len(seen),
                repeated_configuration=current,
            )
        seen[current] = step_idx
    return None


def stopping_observation(
    run_or_machine: MachineRun | WriteOnlyMachine,
    depth: int = DEFAULT_DEPTH,
) -> int:
    """Stopping observation h: 1 if a halting state is reached, else 0."""
    if isinstance(run_or_machine, MachineRun):
        return run_or_machine.stop_bit
    return run_machine(run_or_machine, depth=depth).stop_bit


def disposition_of(machine: WriteOnlyMachine) -> Disposition:
    """Return the declared operational disposition of `machine`."""
    return machine.disposition


def state_trace(
    machine: WriteOnlyMachine, depth: int = DEFAULT_DEPTH
) -> tuple[str, ...]:
    """Return the control-state sequence over steps 0..depth."""
    return run_machine(machine, depth=depth).state_trace


def check_collision(
    left: WriteOnlyMachine,
    right: WriteOnlyMachine,
    depth: int = DEFAULT_DEPTH,
) -> CollisionWitness:
    """Check whether `left` and `right` share a stop bit with distinct dispositions."""
    h_left = stopping_observation(left, depth=depth)
    h_right = stopping_observation(right, depth=depth)
    d_left = disposition_of(left)
    d_right = disposition_of(right)
    return CollisionWitness(
        left_machine=left.name,
        right_machine=right.name,
        shared_stop_bit=h_left if h_left == h_right else -1,
        left_disposition=d_left,
        right_disposition=d_right,
        is_collision=(h_left == h_right and d_left != d_right),
    )


def verify_stopped_collision(depth: int = DEFAULT_DEPTH) -> CollisionWitness:
    """Check the stopped-side collision pair (b_c, b_r) at h = 1."""
    if depth < 1:
        raise ValueError(
            f"verify_stopped_collision requires depth >= 1 so halting runs reach h = 1, got {depth}"
        )
    witness = check_collision(B_C, B_R, depth=depth)
    if witness.shared_stop_bit != 1:
        raise RuntimeError(
            f"expected shared_stop_bit == 1 for stopped collision, got {witness.shared_stop_bit}"
        )
    return witness


def verify_non_stopping_collision(depth: int = DEFAULT_DEPTH) -> CollisionWitness:
    """Check the non-stopping-side collision pair (b_z, b_p) at h = 0."""
    if depth < 0:
        raise ValueError(
            f"verify_non_stopping_collision requires depth >= 0, got {depth}"
        )
    witness = check_collision(B_Z, B_P, depth=depth)
    if witness.shared_stop_bit != 0:
        raise RuntimeError(
            f"expected shared_stop_bit == 0 for non-stopping collision, got {witness.shared_stop_bit}"
        )
    return witness


def verify_all_collisions(
    depth: int = DEFAULT_DEPTH,
) -> tuple[CollisionWitness, CollisionWitness]:
    """Return both (b_c, b_r) and (b_z, b_p) collision witnesses."""
    return (
        verify_stopped_collision(depth=depth),
        verify_non_stopping_collision(depth=depth),
    )


def verify_state_trace_indistinguishable(
    first: WriteOnlyMachine = B_P,
    second: WriteOnlyMachine = B_SILENT,
    depth: int = DEFAULT_DEPTH,
) -> bool:
    """Return True when two machines share identical state traces yet differ in disposition."""
    return (
        state_trace(first, depth=depth) == state_trace(second, depth=depth)
        and disposition_of(first) != disposition_of(second)
    )


def is_sufficient_report(
    report_map: Mapping[str, object],
    machines: Sequence[WriteOnlyMachine] = PRIMARY_MACHINES,
) -> bool:
    """Return True iff disposition is constant on every realized fiber of `report_map`."""
    fibers: dict[object, Disposition] = {}
    for machine in machines:
        if machine.name not in report_map:
            raise KeyError(f"missing report value for machine {machine.name!r}")
        report_val = report_map[machine.name]
        disp = disposition_of(machine)
        if report_val in fibers and fibers[report_val] != disp:
            return False
        fibers[report_val] = disp
    return True
