"""Declared Retinue schedules: skips are deterministic, reported and bounded (EPIC-OE-WOLAND-005).

Fixture replies exercise the coordinator's sequencing; they are not model trials.
"""

import pytest

from omega_engine_woland.infrastructure.teamwork_retinue import (
    load_retinue_plan,
    load_retinue_schedule,
)
from omega_engine_woland.tests.test_teamwork import reply, start_teamwork
from omega_engine_woland.use_cases.teamwork import (
    RETINUE_ROLE_ORDER,
    RetinuePlan,
    TeamworkRun,
    drive_teamwork,
    next_action,
)
from omega_engine_woland.use_cases.teamwork_schedule import (
    REQUIRED_SEATS,
    RetinueSchedule,
    compile_schedule,
    seat_decision,
)

ROSTER = set(RETINUE_ROLE_ORDER)


def scheduled(name):
    plan = load_retinue_plan()
    return plan.model_copy(update={"schedule": load_retinue_schedule(name, plan)})


def role_sequence(run):
    return [item.metadata["role_id"] for item in run.observations if item.metadata.get("role_id") in ROSTER]


def test_no_schedule_keeps_the_original_plan_bytes_and_coverage_keys():
    plan = load_retinue_plan()
    assert "schedule" not in plan.model_dump(mode="json")
    run = drive_teamwork(start_teamwork("Write hello", run_id="full", retinue_plan=plan), reply)
    assert set(run.retinue_coverage) == {
        "status", "required", "observed", "missing", "complete", "plan_sha256",
        "declared", "scheduled", "contributed", "failures_reproduced", "false_alarms",
        "model_contributions", "distinct_workers", "distinct_models",
        "undeclared_model_contributions",
    }


def test_quorum_skips_clean_reviewers_and_reports_each_skip():
    run = drive_teamwork(start_teamwork("Write hello", run_id="quorum", retinue_plan=scheduled("quorum3")), reply)
    assert run.work_status == "completed"
    reviewers = role_sequence(run)[6:10]
    assert reviewers == ["koroviev", "annushka", "polina", "woland"]
    coverage = run.retinue_coverage
    skipped = ["bengalsky", "stravinsky", "liudmila", "levy_matvei", "aphranius", "pontius_pilate",
               "mark_ratslayer", "yeshua", "margarita", "abadonna", "master"]
    assert coverage["skipped_by_schedule"] == skipped
    assert coverage["missing"] == [] and coverage["complete"] is True and coverage["schedule"] == "quorum3"
    assert {item["reason"] for item in coverage["schedule_skips"]} == {"QUORUM_REACHED"}
    assert len(run.observations) == 28 - len(skipped)


def test_a_finding_resets_the_quorum_and_the_repair_cohort_keeps_only_core_and_finders():
    def host(action):
        if action.kind == "build":
            return reply(action, content="v1")
        if action.kind == "repair":
            return reply(action, content="v2")
        flagged = action.role_id == "polina" and action.phase == "review" and action.candidate == "v1"
        return reply(action, findings=("Greeting is misspelled",) if flagged else ())

    run = drive_teamwork(start_teamwork("Write hello", run_id="reset", max_actions=64,
        retinue_plan=scheduled("quorum3")), host)
    assert run.work_status == "completed"
    sequence = role_sequence(run)
    first = sequence[6:sequence.index("woland") + 1]
    assert first == ["koroviev", "annushka", "polina", "bengalsky", "stravinsky", "liudmila", "woland"]
    after_repair = sequence[sequence.index("woland") + 1:]
    assert after_repair[:4] == ["margarita", "koroviev", "polina", "woland"]
    reasons = {item["role_id"]: item["reason"] for item in run.retinue_coverage["schedule_skips"]
               if item["cohort"] == 2}
    assert reasons["annushka"] == "REPAIR_COHORT_SCOPE"


def test_blind_reviewer_sees_only_intake_and_the_candidate_producer():
    seen = {}

    def host(action):
        if action.phase == "review":
            seen[action.role_id] = action
        return reply(action)

    drive_teamwork(start_teamwork("Write hello", run_id="blind", max_actions=64,
        retinue_plan=scheduled("quorum3_blind")), host)
    early = set(RETINUE_ROLE_ORDER[:6])
    annushka = seen["annushka"]
    assert annushka.findings == ()
    assert {item["role_id"] for item in annushka.role_contributions} <= early
    assert "withheld" in annushka.instructions
    woland = seen["woland"]  # Required seats keep the chain view.
    assert "koroviev" in {item["role_id"] for item in woland.role_contributions}


def test_replayed_state_reproduces_the_same_skips():
    run = drive_teamwork(start_teamwork("Write hello", run_id="replay", retinue_plan=scheduled("core")), reply)
    restored = TeamworkRun.model_validate_json(run.model_dump_json())
    assert restored.retinue_coverage == run.retinue_coverage
    assert next_action(restored) is None
    assert role_sequence(run)[:7] == ["hella", "azazello", "jeremy", "koroviev", "woland", "bezdomny", "koroviev"]


def test_schedules_cannot_switch_off_or_blind_required_seats():
    order, intake = RETINUE_ROLE_ORDER, RETINUE_ROLE_ORDER[:5]
    for seat in REQUIRED_SEATS:
        with pytest.raises(ValueError, match="SCHEDULE_REQUIRED_SEAT"):
            compile_schedule("bad", {"seats": {seat: "off"}}, order, intake)
    with pytest.raises(ValueError, match="SCHEDULE_REQUIRED_SEAT"):
        compile_schedule("bad", {"seats": {"woland": {"view": "blind"}}}, order, intake)
    with pytest.raises(ValueError, match="SCHEDULE_SEAT_UNKNOWN"):
        compile_schedule("bad", {"seats": {"faust": "off"}}, order, intake)
    with pytest.raises(ValueError, match="SCHEDULE_SPEC_INVALID"):
        compile_schedule("bad", {"loops": 3}, order, intake)


def test_a_schedule_must_name_the_closed_roster_in_order():
    plan = load_retinue_plan()
    schedule = load_retinue_schedule("quorum3", plan)
    reordered = RetinueSchedule(name="x", seats=tuple(reversed(schedule.seats)))
    with pytest.raises(ValueError, match="SCHEDULE_ROSTER_MISMATCH"):
        RetinuePlan.model_validate({**plan.model_dump(mode="python"), "schedule": reordered.model_dump()})


@pytest.mark.parametrize("activation,streak,findings,expected", [
    ("until_quorum", 2, False, None), ("until_quorum", 3, False, "QUORUM_REACHED"),
    ("on_findings", 0, False, "NO_COHORT_FINDINGS"), ("on_findings", 0, True, None),
    ("off", 0, True, "SCHEDULE_OFF"), ("always", 9, False, None),
    ("once", 9, False, None), ("once", 0, True, None)])
def test_seat_decision_table(activation, streak, findings, expected):
    plan = load_retinue_plan()
    schedule = compile_schedule("t", {"seats": {"annushka": activation}, "quorum_clean_reviews": 3},
        tuple(step.role_id for step in plan.steps), RETINUE_ROLE_ORDER[:5])
    assert seat_decision(schedule, "annushka", clean_streak=streak, cohort_has_findings=findings,
        repair_cohort=False, prior_finders=frozenset()) == expected


def test_a_repair_after_a_failed_host_check_reruns_the_whole_scheduled_cohort():
    """No reviewer raised the failure, so narrowing to finders would leave only Koroviev and Woland."""
    def host(action):
        if action.kind == "build":
            return reply(action, content="v1")
        if action.kind == "repair":
            return reply(action, content="v2")
        failing = action.kind == "recheck" and action.candidate == "v1"
        return reply(action, findings=("Independent check failed",) if failing else ())

    run = drive_teamwork(start_teamwork("Write hello", run_id="hostfail", max_actions=64,
        retinue_plan=scheduled("quorum3")), host)
    assert run.work_status == "completed"
    sequence = role_sequence(run)
    after_repair = sequence[sequence.index("margarita"):]
    assert after_repair[:5] == ["margarita", "koroviev", "annushka", "polina", "woland"]
    assert not any(item["reason"] == "REPAIR_COHORT_SCOPE" for item in run.retinue_coverage["schedule_skips"])


def test_all_once_blind_runs_every_reviewer_once_and_skips_none_for_position():
    run = drive_teamwork(start_teamwork("Write hello", run_id="once", max_actions=64,
        retinue_plan=scheduled("all_once_blind")), reply)
    assert run.work_status == "completed"
    # Positions 6-20 are the review line (Koroviev through Woland); Koroviev's second
    # turn after Bezdomny is the learning review, not a repeat.
    assert role_sequence(run)[6:21] == list(RETINUE_ROLE_ORDER[6:21]), "each reviewer once, none skipped"
    assert run.retinue_coverage["skipped_by_schedule"] == []
    assert run.retinue_coverage["schedule"] == "all_once_blind"


def test_all_once_blind_reruns_only_the_finders_after_a_repair_they_asked_for():
    def host(action):
        if action.kind == "build":
            return reply(action, content="v1")
        if action.kind == "repair":
            return reply(action, content="v2")
        flagged = action.role_id == "yeshua" and action.phase == "review" and action.candidate == "v1"
        return reply(action, findings=("Cyclic aliases loop forever",) if flagged else ())

    run = drive_teamwork(start_teamwork("Write hello", run_id="once-repair", max_actions=96,
        retinue_plan=scheduled("all_once_blind")), host)
    assert run.work_status == "completed"
    sequence = role_sequence(run)
    first_woland = sequence.index("woland")
    assert "yeshua" in sequence[6:first_woland] and "master" in sequence[6:first_woland]
    after_repair = sequence[first_woland + 1:]
    reviewed_again = {role for role in after_repair if role not in REQUIRED_SEATS}
    assert "yeshua" in reviewed_again
    assert not reviewed_again & {"annushka", "polina", "bengalsky", "mark_ratslayer"}
    scoped = {item["role_id"] for item in run.retinue_coverage["schedule_skips"]
              if item["reason"] == "REPAIR_COHORT_SCOPE"}
    assert {"annushka", "mark_ratslayer"} <= scoped and "yeshua" not in scoped


def _two_file_host(*, repair_touches):
    """Build v1 over a.py and b.py; each repair changes the files ``repair_touches`` names.

    Yeshua flags lines of a.py on v1 only. Annushka flags b.py until b.py changes.
    """
    import hashlib

    files = {"v1": {"a.py": "a1", "b.py": "b1"}}
    for step, (version, changed) in enumerate(repair_touches.items(), start=1):
        previous = files[f"v{step}"]
        files[version] = {path: (text + "'" if path in changed else text) for path, text in previous.items()}

    def digest(text):
        return hashlib.sha256(text.encode()).hexdigest()

    repairs = iter(repair_touches)

    def host(action):
        if action.kind in ("build", "repair"):
            version = "v1" if action.kind == "build" else next(repairs)
            result = reply(action, content=version)
            if result.blocked:
                return result
            return result.model_copy(update={"artifacts": {
                path: digest(text) for path, text in files[version].items()}})
        current = files.get(action.candidate, {})
        findings = ()
        if action.phase == "review" and action.role_id == "yeshua" and action.candidate == "v1":
            findings = ({"claim": "Cyclic aliases loop forever",
                         "scope": {"kind": "lines", "path": "a.py", "start": 10, "end": 12}},)
        if action.phase == "review" and action.role_id == "annushka" and current.get("b.py") == "b1":
            findings = ({"claim": "b.py leaks a file handle",
                         "scope": {"kind": "file", "path": "b.py"}},)
        return reply(action, findings=findings)

    return host


def _review_cohorts(run):
    """Reviewer roles per candidate, in order, from the replayed observations."""
    from omega_engine_woland.use_cases.teamwork import next_action as pending_for

    cohorts: list[tuple[str, list[str]]] = []
    for index, item in enumerate(run.observations):
        action = pending_for(run.model_copy(update={"observations": run.observations[:index],
            "continuations": ()}))
        if action is not None and action.kind == "review" and action.phase == "review":
            if not cohorts or cohorts[-1][0] != action.candidate:
                cohorts.append((action.candidate, []))
            cohorts[-1][1].append(action.role_id)
    return cohorts


def test_a_scoped_repair_reruns_only_the_seats_whose_findings_it_touches():
    # On main every finder reran after a repair, whatever the repair changed.
    run = drive_teamwork(start_teamwork("Write hello", run_id="scoped-repair", max_actions=128,
        max_repairs=2, retinue_plan=scheduled("all_once_blind")),
        _two_file_host(repair_touches={"v2": {"a.py"}, "v3": {"b.py"}}))
    assert run.work_status == "completed", run.continuation_status
    cohorts = dict(_review_cohorts(run))
    assert {"yeshua", "annushka"} <= set(cohorts["v1"])
    # v2 changed only a.py: Yeshua (a.py) reviews again; Annushka (b.py) does not.
    assert "yeshua" in cohorts["v2"] and "annushka" not in cohorts["v2"]
    # Annushka's finding stayed open, so the second repair carried it; Annushka then reviewed v3.
    assert "annushka" in cohorts["v3"] and "yeshua" not in cohorts["v3"]
    skips = {(item["role_id"], item["cohort"]) for item in run.retinue_coverage["schedule_skips"]
             if item["reason"] == "REPAIR_COHORT_SCOPE"}
    assert ("annushka", 2) in skips and ("yeshua", 3) in skips


def test_a_repair_that_leaves_a_finding_untouched_carries_it_to_the_next_repair():
    # Guards the carry: once Annushka is not rerun, the untouched b.py finding must stay
    # open. (On main Annushka reran and re-raised it, so this also passes there.)
    from omega_engine_woland.use_cases.teamwork import next_action as pending_for

    run = drive_teamwork(start_teamwork("Write hello", run_id="carried", max_actions=128,
        max_repairs=2, retinue_plan=scheduled("all_once_blind")),
        _two_file_host(repair_touches={"v2": {"a.py"}, "v3": {"b.py"}}))
    repair_findings = []
    for index in range(len(run.observations)):
        action = pending_for(run.model_copy(update={"observations": run.observations[:index],
            "continuations": ()}))
        if action is not None and action.kind == "repair":
            repair_findings.append(action.findings)
    assert repair_findings[0] == ("Cyclic aliases loop forever", "b.py leaks a file handle")
    assert repair_findings[1] == ("b.py leaks a file handle",)


def test_a_repair_that_changes_no_file_reruns_every_finder():
    # Unknown repair scope is never read as "untouched" (main behaves the same way).
    run = drive_teamwork(start_teamwork("Write hello", run_id="unscoped-repair", max_actions=128,
        max_repairs=2, retinue_plan=scheduled("all_once_blind")),
        _two_file_host(repair_touches={"v2": set(), "v3": {"a.py", "b.py"}}))
    cohorts = dict(_review_cohorts(run))
    assert {"yeshua", "annushka"} <= set(cohorts["v2"])


def _flag_once_host(b_reviewer):
    """v1 over a.py and b.py; the one repair changes only a.py.

    Yeshua flags lines of a.py on v1; ``b_reviewer`` flags b.py on v1 and finds v2 clean.
    """
    import hashlib

    files = {"v1": {"a.py": "a1", "b.py": "b1"}, "v2": {"a.py": "a2", "b.py": "b1"}}

    def host(action):
        if action.kind in ("build", "repair"):
            version = "v1" if action.kind == "build" else "v2"
            result = reply(action, content=version)
            if result.blocked:
                return result
            return result.model_copy(update={"artifacts": {
                path: hashlib.sha256(text.encode()).hexdigest() for path, text in files[version].items()}})
        findings = ()
        if action.phase == "review" and action.candidate == "v1" and action.role_id == "yeshua":
            findings = ({"claim": "Cyclic aliases loop forever",
                         "scope": {"kind": "lines", "path": "a.py", "start": 10, "end": 12}},)
        if action.phase == "review" and action.candidate == "v1" and action.role_id == b_reviewer:
            findings = ({"claim": "b.py leaks a file handle", "scope": {"kind": "file", "path": "b.py"}},)
        return reply(action, findings=findings)

    return host


@pytest.mark.parametrize("plan,b_reviewer", [
    (None, "annushka"),                # no schedule: an optional seat reruns anyway
    ("all_once_blind", "koroviev"),    # a required seat always reruns
], ids=["full-optional-annushka", "once-blind-required-koroviev"])
def test_a_seat_that_reviews_again_and_finds_nothing_clears_its_carried_finding(plan, b_reviewer):
    # Review of #1641 at e92490a, P2: the b.py finding was carried although its seat
    # reviewed v2 and found it clean, so the run stopped REPAIR_ALLOWANCE_EXHAUSTED.
    retinue = scheduled(plan) if plan else load_retinue_plan()
    run = drive_teamwork(start_teamwork("Write hello", run_id="carry-cleared", max_actions=128,
        max_repairs=1, retinue_plan=retinue), _flag_once_host(b_reviewer))
    assert b_reviewer in dict(_review_cohorts(run))["v2"], "the seat reviewed the repair"
    assert run.work_status == "completed", run.continuation_status


def test_a_run_saved_by_the_merge_base_still_replays():
    # Review of #1641 at e92490a, P1. The fixture is a completed 37-observation v3 run
    # written by 063b897e (the merge base): all_once_blind, two file-scoped findings,
    # repairs changing a.py then b.py (the _two_file_host case). An unversioned history
    # keeps the scheduling rule it was recorded under.
    from pathlib import Path

    raw = (Path(__file__).parent / "fixtures" / "teamwork"
           / "saved_scoped_history_063b897e.json").read_text(encoding="utf-8")
    run = TeamworkRun.model_validate_json(raw)
    assert len(run.observations) == 37 and run.work_status == "completed"
    assert "repair_scope_policy" not in run.model_dump(mode="json")
    assert run.model_dump_json() == raw.strip()


def test_new_runs_bind_the_scoped_repair_policy_and_history_cannot_gain_it():
    run = start_teamwork("Write hello", run_id="bound", retinue_plan=scheduled("all_once_blind"))
    assert run.repair_scope_policy == "finding_scope_v1"
    assert run.model_dump(mode="json")["repair_scope_policy"] == "finding_scope_v1"
    with pytest.raises(ValueError, match="REPAIR_SCOPE_POLICY_WORKFLOW_MISMATCH"):
        TeamworkRun(run_id="old", objective="Write hello", repair_scope_policy="finding_scope_v1")
