"""The host checker alone decides a teamwork verdict (Jeremy, 2026-11-12).

Seat findings, approval and narrative never change it. Only the last recheck the
run itself asked for counts, replayed from the run's own history (review of #1628).
AuthorityEffect: None.
"""

import pytest

from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run
from omega_engine_woland.tests.teamwork_support import (
    fixture_acceptance,
    fixture_host_observation,
    role_observation,
    submit_role,
)
from omega_engine_woland.use_cases import teamwork
from omega_engine_woland.use_cases.teamwork import next_action, observe
from omega_engine_woland.use_cases.teamwork.verdict import check_binding_mismatch
from omega_engine_woland.use_cases.teamwork_reports import SEAT_CREDIT_LABELS, seat_credit


def _new_run(*, max_repairs=1, acceptance=None):
    return create_teamwork_run("Decide by the checker", historical_v3=True, max_repairs=max_repairs,
                               acceptance_check=acceptance or fixture_acceptance(), max_actions=200)


def _drive(run, *, stop_before=None, **kwargs):
    fails = kwargs.pop("check_fails", 0)
    state = {"fails": fails}
    while (action := next_action(run)) is not None:
        if stop_before and stop_before(action, run):
            return run
        if action.communication == "host":
            failing = action.kind == "recheck" and state["fails"] > 0
            state["fails"] -= failing
            run = observe(run, fixture_host_observation(
                action, findings=("the check failed",) if failing else ()))
        elif action.kind in ("build", "repair"):
            count = len(run.observations)
            run = submit_role(run, content=f"candidate {count}",
                              artifacts={"pure-fixture": f"{count:064x}"})
        elif action.kind == "review" and kwargs.get("seat_findings", {}).get(action.role_id):
            run = submit_role(run, findings=(kwargs["seat_findings"].pop(action.role_id),))
        else:
            run = submit_role(run)
    return run


def _before_first_recheck(action, _run):
    return action.kind == "recheck"


def test_a_clean_run_is_check_passed_with_its_bindings():
    run = _drive(_new_run())
    record = run.verdict_record
    assert record["verdict"] == "CHECK_PASSED" and record["decided_by"] == "host_check"
    assert record["check_stage"] == "recheck" and record["blocked"] is False
    assert record["source_id"] == fixture_acceptance().source_id
    assert record["initial_task_id"] and record["output_sha256"] == "c" * 64
    assert record["artifacts_sha256"] == record["producer_artifacts_sha256"]
    assert record["authority_effect"] == "None"


def test_a_failing_check_is_check_failed_even_if_every_seat_approved():
    run = _drive(_new_run(max_repairs=0), check_fails=1)
    assert run.verdict_record["verdict"] == "CHECK_FAILED"


def test_seat_findings_cannot_downgrade_a_passed_check():
    run = _drive(_new_run(), seat_findings={"koroviev": "I distrust this"})
    assert run.verdict_record["verdict"] == "CHECK_PASSED"


def test_no_recheck_yet_is_open():
    run = _drive(_new_run(), stop_before=_before_first_recheck)
    assert run.verdict_record["reason"] == "NO_HOST_CHECK_ON_RECORD"


def test_a_blocked_recheck_carrying_a_passing_check_is_not_check_passed():
    # Review finding 1(a): blocked means the host action did not complete.
    run = _drive(_new_run(), stop_before=_before_first_recheck)
    action = next_action(run)
    lookalike = fixture_host_observation(action).model_copy(update={"blocked": True,
        "metadata": {"role_id": action.role_id, "execution_kind": "host",
                     "failure_code": "HOST_CHECK_INTERRUPTED"}})
    run = observe(run, lookalike)
    record = run.verdict_record
    assert record["verdict"] == "OPEN_RESIDUAL" and record["reason"] == "LAST_RECHECK_BLOCKED"


def test_a_non_recheck_observation_carrying_a_passing_check_does_not_count():
    # Review finding 1(b): a later host step carrying a passing check must not win.
    run = _drive(_new_run(max_repairs=0), check_fails=1,
                 stop_before=lambda action, _run: action.kind == "ddc_store")
    assert run.verdict_record["verdict"] == "CHECK_FAILED"
    real = next(item for item in reversed(run.observations) if item.check is not None)
    action = next_action(run)
    carrier = fixture_host_observation(action).model_copy(update={
        "check": real.check.model_copy(update={"exit_status": 0})})
    # The engine admits this DDC-store row with its check; the old selector picked it.
    run = observe(run, carrier)
    assert run.verdict_record["verdict"] == "CHECK_FAILED"
    # A row the run never asked for cannot even be replayed.
    stray = real.model_copy(update={"action_id": "stray-host-row",
        "check": real.check.model_copy(update={"exit_status": 0})})
    with pytest.raises(ValueError):
        run.model_copy(update={"observations": (*run.observations, stray)}).verdict_record


def test_a_check_for_another_source_or_command_never_passes():
    # The replay refuses it first; verdict.py names the field if one ever got through.
    run = _drive(_new_run(), stop_before=_before_first_recheck)
    action = next_action(run)
    honest = fixture_host_observation(action)
    for update, field in (({"source_id": "b" * 64}, "SOURCE"),
                          ({"command": ("something-else",)}, "COMMAND")):
        forged = honest.model_copy(update={"check": honest.check.model_copy(update=update)})
        with pytest.raises(ValueError, match="CHECK_BINDING_MISMATCH"):
            observe(run, forged)
        assert check_binding_mismatch(action, forged.check) == field
    assert check_binding_mismatch(action, honest.check) is None


def test_a_valid_acceptance_successor_is_the_source_compared():
    # Review finding 2: same checker, new source after a continuation of stopped work.
    original = teamwork.HostAcceptanceRequirement(source_id="a" * 64, checker_id="finite.v1",
        operation=("python", "original.py"), check_source_paths={"original.py": "b" * 64})
    run = _drive(_new_run(max_repairs=0, acceptance=original), check_fails=1)
    assert run.verdict_record["verdict"] == "CHECK_FAILED"
    successor = original.model_copy(update={"source_id": "c" * 64,
        "operation": ("python", "continued.py"),
        "check_source_paths": {**original.check_source_paths, "parent.json": "d" * 64}})
    point = teamwork.TeamworkContinuation(after_observations=len(run.observations),
        reason="new explicit wrapper", parent_state_path="parent.json",
        parent_state_sha256="d" * 64, additional_repairs=1, additional_actions=60,
        acceptance_successor=successor)
    run = _drive(run.model_copy(update={"continuations": (point,)}))
    record = run.verdict_record
    assert record["verdict"] == "CHECK_PASSED" and record["source_id"] == "c" * 64
    assert record["command"] == ["python", "continued.py"]


def test_seat_credit_is_an_association_and_never_confirms_a_finding():
    # Review finding 3: a whole-task pass after a repair does not prove a finding real.
    run = _drive(_new_run(), seat_findings={"koroviev": "An invented defect B"})
    credit = seat_credit(run)
    assert credit["claims_finding_confirmed"] is False
    assert "CONFIRMED_BY_CHECK" not in str(credit)
    koroviev = next(e for e in credit["entries"] if e["role_id"] == "koroviev")
    assert koroviev["association"] == "PASS_WITH_REPAIR"


def test_a_check_that_failed_then_passed_after_its_repair_is_only_associated():
    run = _drive(_new_run(), check_fails=1)
    assert run.verdict_record["verdict"] == "CHECK_PASSED"
    labels = [e["association"] for e in seat_credit(run)["entries"]]
    assert labels == ["FAIL_THEN_PASS_WITH_REPAIR"]
    assert set(labels) <= set(SEAT_CREDIT_LABELS)


def test_seat_credit_ignores_blocked_and_foreign_source_checks():
    run = _drive(_new_run(), stop_before=_before_first_recheck)
    action = next_action(run)
    honest = fixture_host_observation(action)
    foreign = honest.model_copy(update={"check": honest.check.model_copy(
        update={"source_id": "b" * 64, "exit_status": 1})})
    blocked = honest.model_copy(update={"blocked": True})
    from omega_engine_woland.use_cases.teamwork_reports import _admitted_check_outcomes

    for row in (foreign, blocked):
        appended = run.model_copy(update={"observations": (*run.observations, row)})
        assert _admitted_check_outcomes(appended) == []


def test_a_recheck_after_a_learn_step_changed_a_file_checks_the_final_bytes():
    # Second review, P1: an admitted host-applied learn may change a built file. The
    # recheck of the changed bytes is a check of the final candidate.
    run = _drive(_new_run(), stop_before=lambda action, _run: action.kind == "learn")
    built = dict(run.observations[-1].artifacts) or {"pure-fixture": "0" * 64}
    learned = {path: "e" * 64 for path in built}
    action = next_action(run)
    run = observe(run, role_observation(action, artifacts={**action.artifacts, **learned},
        metadata={"changed_paths": sorted(learned), "no_change_reason": ""}))
    run = _drive(run)
    record = run.verdict_record
    assert record["verdict"] == "CHECK_PASSED", record
    assert record["artifacts_sha256"] == record["final_artifacts_sha256"]
    assert record["artifacts_sha256"] != record["producer_artifacts_sha256"]


def _successor_of(original):
    return original.model_copy(update={"source_id": "c" * 64,
        "operation": ("python", "continued.py"),
        "check_source_paths": {**original.check_source_paths, "parent.json": "d" * 64}})


def _continue(run, successor):
    point = teamwork.TeamworkContinuation(after_observations=len(run.observations),
        reason="new explicit wrapper", parent_state_path="parent.json",
        parent_state_sha256="d" * 64, additional_repairs=1, additional_actions=60,
        acceptance_successor=successor)
    return run.model_copy(update={"continuations": (point,)})


def test_an_old_check_does_not_speak_for_a_successor_that_is_not_yet_checked():
    # Second review, P1: between the continuation and B's first recheck, A's result
    # is history, not the verdict.
    original = teamwork.HostAcceptanceRequirement(source_id="a" * 64, checker_id="finite.v1",
        operation=("python", "original.py"), check_source_paths={"original.py": "b" * 64})
    run = _drive(_new_run(max_repairs=0, acceptance=original), check_fails=1)
    assert run.verdict_record["verdict"] == "CHECK_FAILED"
    run = _continue(run, _successor_of(original))
    record = run.verdict_record
    assert record["verdict"] == "OPEN_RESIDUAL"
    assert record["reason"] == "CURRENT_ACCEPTANCE_UNCHECKED" and record["source_id"] == "a" * 64
    assert _drive(run).verdict_record["verdict"] == "CHECK_PASSED"


def test_a_passed_check_then_a_blocked_finish_then_a_successor_is_not_green():
    original = teamwork.HostAcceptanceRequirement(source_id="a" * 64, checker_id="finite.v1",
        operation=("python", "original.py"), check_source_paths={"original.py": "b" * 64})
    run = _drive(_new_run(max_repairs=0, acceptance=original),
                 stop_before=lambda action, _run: action.kind == "ddc_store")
    assert run.verdict_record["verdict"] == "CHECK_PASSED"
    run = observe(run, fixture_host_observation(next_action(run), blocked=True))
    assert run.work_status != "completed"
    run = _continue(run, _successor_of(original))
    record = run.verdict_record
    assert record["verdict"] == "OPEN_RESIDUAL" and record["reason"] == "CURRENT_ACCEPTANCE_UNCHECKED"


def test_seat_credit_does_not_compare_failures_across_acceptance_successors():
    original = teamwork.HostAcceptanceRequirement(source_id="a" * 64, checker_id="finite.v1",
        operation=("python", "original.py"), check_source_paths={"original.py": "b" * 64})
    run = _drive(_new_run(max_repairs=0, acceptance=original), check_fails=1)
    run = _drive(_continue(run, _successor_of(original)))
    assert run.verdict_record["verdict"] == "CHECK_PASSED"
    # Passing a different acceptance command does not show that the old check improved.
    labels = [entry["association"] for entry in seat_credit(run)["entries"]]
    assert labels == ["PASS_WITH_REPAIR"]
