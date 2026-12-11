"""The default action cap is sized from the plan, not fixed at 48 (review F4)."""

import pytest

from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run
from omega_engine_woland.tests.teamwork_support import (
    fixture_acceptance,
    fixture_host_observation,
    submit_role,
)
from omega_engine_woland.use_cases.teamwork import next_action, observe
from omega_engine_woland.use_cases.teamwork.allowance import planned_action_allowance

V3, V4 = "omega.woland.teamwork.v3", "omega.woland.teamwork.v4"


def test_the_allowance_grows_by_a_full_review_lap_per_repair():
    assert planned_action_allowance(max_repairs=0, workflow_version=V3) == 30
    assert planned_action_allowance(max_repairs=1, workflow_version=V3) == 47
    # fastapi_13920 (v4, one repair) took about 50 engine actions; the old cap was 48.
    assert planned_action_allowance(max_repairs=1, workflow_version=V4) == 55
    with pytest.raises(ValueError, match="REPAIR_ALLOWANCE_INVALID"):
        planned_action_allowance(max_repairs=-1, workflow_version=V4)


def _drive(run, flag_laps):
    """Run every seat; reviewers flag on the first ``flag_laps`` review laps."""
    lap, count = 0, 0
    while (action := next_action(run)) is not None:
        count += 1
        if action.communication == "host":
            run = observe(run, fixture_host_observation(action))
        elif action.kind == "review":
            flag = lap < flag_laps and action.role_id != "bezdomny"
            run = submit_role(run, findings=(f"{action.role_id} finds a defect",) if flag else ())
        elif action.kind in ("build", "repair"):
            lap += action.kind == "repair"
            run = submit_role(run, content=f"candidate {count}",
                              artifacts={"pure-fixture": f"{count:064x}"})
        else:
            run = submit_role(run)
    return run, count


@pytest.mark.parametrize("max_repairs", [0, 1, 2, 3])
@pytest.mark.parametrize("flag_laps", [0, 1, 99])
def test_the_default_cap_never_cuts_a_planned_run_short(max_repairs, flag_laps):
    # A v4 run needs the native binary, so the formula is driven on the v3 fixture
    # engine here; the v4 terms (native gates around each check) are not exercised.
    allowance = planned_action_allowance(max_repairs=max_repairs, workflow_version=V3)
    run = create_teamwork_run("Size the cap", historical_v3=True, max_repairs=max_repairs,
                              acceptance_check=fixture_acceptance(), max_actions=allowance)
    run, count = _drive(run, flag_laps)
    assert count <= run.max_actions
    assert "ACTION_ALLOWANCE_EXHAUSTED" not in str(run.continuation_status)
    assert run.work_status in ("completed", "partial")


def test_historical_v3_keeps_its_recorded_allowance_because_action_ids_hash_it():
    run = create_teamwork_run("Keep history", historical_v3=True, acceptance_check=fixture_acceptance())
    assert run.max_actions == 48


def test_an_explicit_cap_still_wins():
    run = create_teamwork_run("Keep the operator's cap", historical_v3=True, max_actions=40,
                              acceptance_check=fixture_acceptance())
    assert run.max_actions == 40


def test_the_direct_v4_start_gets_the_same_planned_cap_as_the_factory():
    # Second review of #1628: start_teamwork is a public entry, not only the factory.
    from omega_engine_woland.use_cases.teamwork import NativeGateCheck, start_teamwork

    plan = create_teamwork_run("Borrow a bound plan", historical_v3=True, max_actions=48,
                               acceptance_check=fixture_acceptance()).retinue_plan

    def start(objective, **kwargs):
        return start_teamwork(objective, retinue_plan=plan, acceptance_check=fixture_acceptance(),
                              **kwargs)

    for repairs in (0, 1, 3):
        direct = start("Size the cap from the plan", max_repairs=repairs,
                       native_gate_check=NativeGateCheck())
        assert direct.schema_version == "omega.woland.teamwork.v4"
        assert direct.max_actions == planned_action_allowance(
            max_repairs=repairs, workflow_version="omega.woland.teamwork.v4")
    assert start("One repair", native_gate_check=NativeGateCheck()).max_actions == 55
    assert start("Historical shape").max_actions == 48
    assert start("Explicit", native_gate_check=NativeGateCheck(), max_actions=7).max_actions == 7
