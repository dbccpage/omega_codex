"""Permanent verification tests for `stop_bit_machines.py` (PO-130).

Verifies bounded depth-64 replay, stage-relative tape invariants, cycle witness
costs, stopped and non-stopping fiber collisions, the four-value lower bound
across all <= 3-valued report maps, and state-trace indistinguishability.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib.util
import itertools
import sys
from pathlib import Path
from types import ModuleType

import pytest


def _load_stop_bit_module() -> ModuleType:
    module_name = "band003_po130_stop_bit_machines"
    if module_name in sys.modules:
        return sys.modules[module_name]
    module_path = Path(__file__).resolve().with_name("stop_bit_machines.py")
    spec = importlib.util.spec_from_file_location(module_name, module_path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module
    spec.loader.exec_module(module)
    return module


SBM = _load_stop_bit_module()


def test_primary_and_all_machine_catalogs() -> None:
    assert [m.name for m in SBM.PRIMARY_MACHINES] == ["b_c", "b_r", "b_z", "b_p"]
    assert {m.disposition for m in SBM.PRIMARY_MACHINES} == {
        SBM.Disposition.COMPLETED,
        SBM.Disposition.REFUSED,
        SBM.Disposition.CYCLIC,
        SBM.Disposition.PRODUCTIVE,
    }
    assert set(SBM.ALL_MACHINES) == {"b_c", "b_r", "b_z", "b_p", "b_silent"}
    assert SBM.DEFAULT_DEPTH == 64


def test_validation_rejects_malformed_machines_and_bounds() -> None:
    with pytest.raises(ValueError, match="write_symbol"):
        SBM.TransitionRule(next_state="q0", write_symbol="11")

    with pytest.raises(ValueError, match="initial_state"):
        SBM.WriteOnlyMachine(
            name="bad_init",
            initial_state="missing",
            transitions={"q0": SBM.TransitionRule(next_state=SBM.HALT_ACCEPT)},
            disposition=SBM.Disposition.COMPLETED,
        )

    with pytest.raises(ValueError, match="absorbing"):
        SBM.WriteOnlyMachine(
            name="bad_halt",
            initial_state="q0",
            transitions={
                "q0": SBM.TransitionRule(next_state=SBM.HALT_ACCEPT),
                SBM.HALT_ACCEPT: SBM.TransitionRule(next_state="q0"),
            },
            disposition=SBM.Disposition.COMPLETED,
        )

    with pytest.raises(ValueError, match="depth"):
        SBM.run_machine(SBM.B_C, depth=-1)

    with pytest.raises(ValueError, match="max_steps"):
        SBM.detect_cycle(SBM.B_Z, max_steps=0)

    with pytest.raises(KeyError):
        SBM.is_sufficient_report({"b_c": 0, "b_r": 1, "b_z": 2})


def test_depth_64_replay_and_stage_relative_tape_invariants() -> None:
    run_c = SBM.run_machine(SBM.B_C, depth=64)
    assert run_c.halted is True
    assert run_c.halting_step == 1
    assert run_c.stop_bit == 1
    assert run_c.final_configuration == SBM.Configuration(state=SBM.HALT_ACCEPT, tape="7")
    assert all(cfg == SBM.Configuration(SBM.HALT_ACCEPT, "7") for cfg in run_c.configurations[1:])

    run_r = SBM.run_machine(SBM.B_R, depth=64)
    assert run_r.halted is True
    assert run_r.halting_step == 1
    assert run_r.stop_bit == 1
    assert run_r.final_configuration == SBM.Configuration(state=SBM.HALT_REJECT, tape="")
    assert all(cfg == SBM.Configuration(SBM.HALT_REJECT, "") for cfg in run_r.configurations[1:])

    run_z = SBM.run_machine(SBM.B_Z, depth=64)
    assert run_z.halted is False
    assert run_z.halting_step is None
    assert run_z.stop_bit == 0
    for step_idx, cfg in enumerate(run_z.configurations):
        expected_state = "q0" if step_idx % 2 == 0 else "q1"
        assert cfg == SBM.Configuration(state=expected_state, tape="")

    run_p = SBM.run_machine(SBM.B_P, depth=64)
    assert run_p.halted is False
    assert run_p.halting_step is None
    assert run_p.stop_bit == 0
    for step_idx, cfg in enumerate(run_p.configurations):
        assert cfg == SBM.Configuration(state="q", tape="1" * step_idx)

    run_silent = SBM.run_machine(SBM.B_SILENT, depth=64)
    assert run_silent.halted is False
    assert run_silent.halting_step is None
    assert run_silent.stop_bit == 0
    for cfg in run_silent.configurations:
        assert cfg == SBM.Configuration(state="q", tape="")

    # Stage-relative write-only tape invariant across all five machines.
    for run in (run_c, run_r, run_z, run_p, run_silent):
        assert len(run.configurations) == 65
        for step_idx, cfg in enumerate(run.configurations):
            assert len(cfg.tape) <= step_idx
            if step_idx > 0:
                prev_tape = run.configurations[step_idx - 1].tape
                assert cfg.tape.startswith(prev_tape)


def test_cycle_detection_and_witness_costs() -> None:
    assert SBM.detect_cycle(SBM.B_C, max_steps=64) is None
    assert SBM.detect_cycle(SBM.B_R, max_steps=64) is None
    assert SBM.detect_cycle(SBM.B_P, max_steps=64) is None
    assert SBM.detect_cycle(SBM.B_Z, max_steps=1) is None

    w_z = SBM.detect_cycle(SBM.B_Z, max_steps=64)
    assert w_z == SBM.CycleWitness(
        machine_name="b_z",
        period_start_step=0,
        repeat_step=2,
        period=2,
        reachable_configurations=2,
        repeated_configuration=SBM.Configuration(state="q0", tape=""),
    )

    w_silent = SBM.detect_cycle(SBM.B_SILENT, max_steps=64)
    assert w_silent == SBM.CycleWitness(
        machine_name="b_silent",
        period_start_step=0,
        repeat_step=1,
        period=1,
        reachable_configurations=1,
        repeated_configuration=SBM.Configuration(state="q", tape=""),
    )


def test_stopped_and_non_stopping_collisions_and_negative_controls() -> None:
    stopped = SBM.verify_stopped_collision(depth=64)
    assert stopped == SBM.CollisionWitness(
        left_machine="b_c",
        right_machine="b_r",
        shared_stop_bit=1,
        left_disposition=SBM.Disposition.COMPLETED,
        right_disposition=SBM.Disposition.REFUSED,
        is_collision=True,
    )

    non_stopping = SBM.verify_non_stopping_collision(depth=64)
    assert non_stopping == SBM.CollisionWitness(
        left_machine="b_z",
        right_machine="b_p",
        shared_stop_bit=0,
        left_disposition=SBM.Disposition.CYCLIC,
        right_disposition=SBM.Disposition.PRODUCTIVE,
        is_collision=True,
    )

    assert SBM.verify_all_collisions(depth=64) == (stopped, non_stopping)

    # Negative controls: mismatched stop bit or identical disposition is not a collision.
    diff_stop = SBM.check_collision(SBM.B_C, SBM.B_Z, depth=64)
    assert diff_stop.is_collision is False
    assert diff_stop.shared_stop_bit == -1

    same_disp = SBM.check_collision(SBM.B_Z, SBM.B_SILENT, depth=64)
    assert same_disp.is_collision is False
    assert same_disp.shared_stop_bit == 0


def test_collision_depth_bounds_and_stopped_minimum_horizon() -> None:
    with pytest.raises(ValueError, match="depth >= 1"):
        SBM.verify_stopped_collision(depth=0)

    stopped_min = SBM.verify_stopped_collision(depth=1)
    assert stopped_min.shared_stop_bit == 1
    assert stopped_min.is_collision is True

    with pytest.raises(ValueError, match="depth >= 0"):
        SBM.verify_non_stopping_collision(depth=-1)

    non_stopping_zero = SBM.verify_non_stopping_collision(depth=0)
    assert non_stopping_zero.shared_stop_bit == 0
    assert non_stopping_zero.is_collision is True


def test_four_value_lower_bound_and_coarsest_sufficient_reports() -> None:
    stop_bit_report = {
        m.name: SBM.stopping_observation(m, depth=64) for m in SBM.PRIMARY_MACHINES
    }
    assert stop_bit_report == {"b_c": 1, "b_r": 1, "b_z": 0, "b_p": 0}
    assert SBM.is_sufficient_report(stop_bit_report) is False

    # Exhaustive check over all k^4 functions for k in {1, 2, 3}: none can suffice.
    names = [m.name for m in SBM.PRIMARY_MACHINES]
    checked_maps = 0
    for k in (1, 2, 3):
        for values in itertools.product(range(k), repeat=len(names)):
            checked_maps += 1
            candidate = dict(zip(names, values))
            assert SBM.is_sufficient_report(candidate) is False
    assert checked_maps == 1 + 16 + 81

    # Four-valued disposition tag and injective/identity reports are sufficient.
    disposition_report = {m.name: SBM.disposition_of(m) for m in SBM.PRIMARY_MACHINES}
    assert SBM.is_sufficient_report(disposition_report) is True

    identity_report = {m.name: m.name for m in SBM.PRIMARY_MACHINES}
    assert SBM.is_sufficient_report(identity_report) is True


def test_state_trace_indistinguishability_defeats_state_trace_reader() -> None:
    trace_z = SBM.state_trace(SBM.B_Z, depth=64)
    trace_p = SBM.state_trace(SBM.B_P, depth=64)
    trace_silent = SBM.state_trace(SBM.B_SILENT, depth=64)

    assert trace_z != trace_p
    assert trace_p == ("q",) * 65
    assert trace_silent == ("q",) * 65
    assert trace_p == trace_silent

    assert SBM.verify_state_trace_indistinguishable(SBM.B_P, SBM.B_SILENT, depth=64) is True
    assert SBM.verify_state_trace_indistinguishable(SBM.B_Z, SBM.B_P, depth=64) is False

    state_trace_report_p_vs_silent = {
        "b_p": trace_p,
        "b_silent": trace_silent,
    }
    assert (
        SBM.is_sufficient_report(
            state_trace_report_p_vs_silent,
            machines=(SBM.B_P, SBM.B_SILENT),
        )
        is False
    )


def test_cross_paper_reports_horizon_and_overrefinement() -> None:
    stop_bits = SBM.stop_bit_report(depth=64)
    assert stop_bits == {"b_c": 1, "b_r": 1, "b_z": 0, "b_p": 0}
    assert SBM.is_sufficient_report(stop_bits) is False
    assert SBM.report_kernel_equals_demand(stop_bits) is False

    two_bit = SBM.two_bit_disposition_report()
    assert two_bit == {
        "b_c": (0, 0),
        "b_r": (0, 1),
        "b_z": (1, 0),
        "b_p": (1, 1),
    }
    assert SBM.report_image_size(two_bit) == 4
    assert SBM.is_sufficient_report(two_bit) is True
    assert SBM.report_kernel_equals_demand(two_bit) is True

    names = SBM.identity_report()
    assert SBM.is_sufficient_report(names) is True
    assert SBM.report_kernel_equals_demand(names) is True

    wider = SBM.identity_report(SBM.overrefined_machines())
    assert set(wider) == {"b_c", "b_r", "b_z", "b_p", "b_silent"}
    assert SBM.is_sufficient_report(wider, machines=SBM.overrefined_machines()) is True
    assert SBM.report_kernel_equals_demand(wider, machines=SBM.overrefined_machines()) is False
    assert SBM.sufficient_need_not_match_answer_kernel() is True

    assert SBM.B_DELAYED.name not in SBM.ALL_MACHINES
    assert SBM.horizon_stop_bit(SBM.B_DELAYED, 2) == 0
    assert SBM.horizon_stop_bit(SBM.B_DELAYED, 4) == 1
    delayed_run = SBM.run_machine(SBM.B_DELAYED, depth=4)
    assert delayed_run.halting_step == 4
    assert delayed_run.configurations[2] == SBM.Configuration(state="q2", tape="")
    assert delayed_run.configurations[4] == SBM.Configuration(state=SBM.HALT_ACCEPT, tape="")
    with pytest.raises(ValueError, match="horizon"):
        SBM.horizon_stop_bit(SBM.B_DELAYED, -1)

    assert SBM.state_trace_report_fails(SBM.B_P, SBM.B_SILENT, depth=64) is True
    assert SBM.state_trace_report_fails(SBM.B_Z, SBM.B_P, depth=64) is False
