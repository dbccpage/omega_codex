"""Tests for Milestone 4: Woland Adaptive Retinue (EPIC-OE-WOLAND-005).

Covers:
- Feature A4: Generalized Bounded Critic-Target Loops and Yardstick defect reduction.
- Feature F2: FalsificationQueue and FalsificationTicket with fail-closed STALE_CANDIDATE_DIGEST rejection and FIFO lifecycle.
- Feature A6: Parallel blind cohort dispatch with pre-cohort observation binding and deterministic closed-roster merge.
- Feature F4: Retinue Presets (all-anthropic, cross-family, cheap-falsifiers) and CLI argument wiring.
- Features A5, F1, F5: Multi-model tier metadata, evaluate_cross_family_metrics, canonical bundle digest, and zero-provider offline replay.
"""

from __future__ import annotations

import hashlib
import json
import threading
import time
from typing import Any

import pytest

from omega_engine_woland.infrastructure.teamwork_retinue import (
    load_retinue_plan,
    load_retinue_schedule,
)
from omega_engine_woland.tests.teamwork_support import fixture_acceptance
from omega_engine_woland.tests.test_teamwork import reply
from omega_engine_woland.use_cases.bounded_loop import BoundedCriticTargetLoop
from omega_engine_woland.use_cases.teamwork import (
    RETINUE_ROLE_ORDER,
    FalsificationQueue,
    FalsificationTicket,
    RetinuePlan,
    TeamworkAction,
    TeamworkObservation,
    TeamworkRun,
    apply_preset_to_run,
    load_retinue_preset,
    next_action,
    observe,
    pack_run_bundle,
    parallel_blind_cohort_dispatch,
    ref_parallel_blind_cohort_dispatch,
    replay_run_bundle,
    start_teamwork,
    verify_run_bundle,
)
from omega_engine_woland.use_cases.yardstick import (
    Trial,
    compute_bundle_digest,
    evaluate_cross_family_metrics,
    measure_loop_defect_reduction,
)

# ---------------------------------------------------------------------------
# Feature A4: Bounded Critic-Target Loop
# ---------------------------------------------------------------------------


def test_bounded_loop_validation():
    with pytest.raises(ValueError, match="MAX_ROUNDS_MUST_BE_POSITIVE"):
        BoundedCriticTargetLoop("critic", "target", max_rounds=0)
    with pytest.raises(ValueError, match="MAX_ROUNDS_MUST_BE_POSITIVE"):
        BoundedCriticTargetLoop("critic", "target", max_rounds=-5)
    with pytest.raises(ValueError, match="CRITIC_ROLE_REQUIRED"):
        BoundedCriticTargetLoop("", "target", max_rounds=5)
    with pytest.raises(ValueError, match="TARGET_ROLE_REQUIRED"):
        BoundedCriticTargetLoop("critic", "", max_rounds=5)


def test_bounded_loop_immediate_clean_pass():
    loop = BoundedCriticTargetLoop(critic_role="koroviev", target_role="begemot", max_rounds=5)
    res = loop.run(
        initial_artifact="Clean code",
        critic_fn=lambda art: [],
        target_fn=lambda art, findings: art,
    )
    assert res["status"] == "IMMEDIATE_CLEAN_PASS"
    assert res["rounds_executed"] == 0
    assert res["initial_defects"] == 0
    assert res["final_defects"] == 0
    assert res["defect_reduction"] == 0
    assert res["history"] == []
    assert res["artifact"] == "Clean code"


def test_bounded_loop_clean_pass_after_repairs():
    loop = BoundedCriticTargetLoop(critic_role="koroviev", target_role="begemot", max_rounds=5)

    def critic(art: str) -> list[str]:
        findings = []
        if "TODO1" in art:
            findings.append("Missing feature 1")
        if "TODO2" in art:
            findings.append("Missing feature 2")
        return findings

    def target(art: str, findings: list[str]) -> str:
        if "TODO1" in art:
            return art.replace("TODO1", "DONE1")
        if "TODO2" in art:
            return art.replace("TODO2", "DONE2")
        return art

    res = loop.run(
        initial_artifact="Code with TODO1 and TODO2",
        critic_fn=critic,
        target_fn=target,
    )
    assert res["status"] == "CLEAN_PASS"
    assert res["rounds_executed"] == 2
    assert res["initial_defects"] == 2
    assert res["final_defects"] == 0
    assert res["defect_reduction"] == 2
    assert len(res["history"]) == 2
    assert res["history"][0]["defects_resolved"] == 1
    assert res["history"][1]["defects_resolved"] == 1
    assert "DONE1" in res["artifact"] and "DONE2" in res["artifact"]


def test_bounded_loop_round_limit_reached():
    loop = BoundedCriticTargetLoop(critic_role="koroviev", target_role="begemot", max_rounds=2)

    def persistent_critic(art: str) -> list[str]:
        return ["defect_A", "defect_B", "defect_C"]

    def dummy_target(art: str, findings: list[str]) -> str:
        return art + " [attempted repair]"

    res = loop.run(
        initial_artifact="Buggy",
        critic_fn=persistent_critic,
        target_fn=dummy_target,
    )
    assert res["status"] == "ROUND_LIMIT_REACHED"
    assert res["rounds_executed"] == 2
    assert res["initial_defects"] == 3
    assert res["final_defects"] == 3
    assert res["defect_reduction"] == 0
    assert len(res["history"]) == 2


def test_yardstick_bounded_loop_measurement():
    from decimal import Decimal

    loop_result = {
        "status": "CLEAN_PASS",
        "rounds_executed": 3,
        "initial_defects": 4,
        "final_defects": 0,
        "defect_reduction": 4,
    }
    metrics = measure_loop_defect_reduction(loop_result)
    assert metrics["initial_defects"] == 4
    assert metrics["final_defects"] == 0
    assert metrics["defect_reduction"] == 4
    assert metrics["rounds_executed"] == 3
    assert metrics["loop_status"] == "CLEAN_PASS"

    trial = Trial(
        arm="adaptive_retinue",
        task="t_loop",
        success=True,
        cost_usd=Decimal("0.05"),
        wall_seconds=12,
        tokens=100,
        initial_defects=4,
        final_defects=0,
        defect_reduction=4,
        rounds_executed=3,
        loop_status="CLEAN_PASS",
        bundle_digest="a" * 64,
    )
    dumped = trial.to_dict()
    reloaded = Trial.from_dict(dumped)
    assert reloaded.defect_reduction == 4
    assert reloaded.rounds_executed == 3
    assert reloaded.loop_status == "CLEAN_PASS"


# ---------------------------------------------------------------------------
# Feature F2: FalsificationQueue and FalsificationTicket
# ---------------------------------------------------------------------------


def test_falsification_ticket_and_queue_admission():
    active_digest = "c0ffee" * 10 + "1234"
    queue = FalsificationQueue(active_candidate_digest=active_digest)

    ticket1 = FalsificationTicket(
        ticket_id="ticket_001",
        candidate_digest=active_digest,
        creator_role="koroviev",
        defect_description="Syntax error in line 42",
    )
    queue.enqueue(ticket1)
    assert queue.size() == 1
    assert queue.pending_tickets() == ["ticket_001"]

    stale_ticket = FalsificationTicket(
        ticket_id="ticket_002",
        candidate_digest="deadbeef" * 8,
        creator_role="annushka",
        defect_description="Outdated defect",
    )
    with pytest.raises(ValueError, match="STALE_CANDIDATE_DIGEST"):
        queue.enqueue(stale_ticket)


def test_falsification_queue_fifo_lifecycle():
    digest = "feedface" * 8
    queue = FalsificationQueue(active_candidate_digest=digest)

    t1 = FalsificationTicket(ticket_id="t1", candidate_digest=digest, creator_role="r1", defect_description="d1")
    t2 = FalsificationTicket(ticket_id="t2", candidate_digest=digest, creator_role="r2", defect_description="d2")
    t3 = FalsificationTicket(ticket_id="t3", candidate_digest=digest, creator_role="r3", defect_description="d3")

    queue.enqueue(t1)
    queue.enqueue(t2)
    queue.enqueue(t3)

    assert queue.size() == 3
    popped1 = queue.pop_for_falsifier()
    assert popped1 is not None and popped1.ticket_id == "t1"
    popped2 = queue.pop_for_falsifier()
    assert popped2 is not None and popped2.ticket_id == "t2"
    popped3 = queue.pop_for_falsifier()
    assert popped3 is not None and popped3.ticket_id == "t3"
    assert queue.pop_for_falsifier() is None
    assert queue.size() == 0


def test_falsification_queue_candidate_advance_purges_stale():
    digest_v1 = "1111" * 16
    digest_v2 = "2222" * 16
    queue = FalsificationQueue(active_candidate_digest=digest_v1)

    t1 = FalsificationTicket(ticket_id="t1", candidate_digest=digest_v1, creator_role="r1", defect_description="d1")
    queue.enqueue(t1)
    assert queue.size() == 1

    purged = queue.advance_candidate(digest_v2)
    assert len(purged) == 1
    assert purged[0].ticket_id == "t1"
    assert queue.size() == 0
    assert queue.active_candidate_digest == digest_v2


def test_stale_candidate_digest_fail_closed_in_observe():
    plan = load_retinue_plan()
    run = start_teamwork("Write candidate", run_id="stale_test", retinue_plan=plan, acceptance_check=fixture_acceptance())

    # Complete intake until build produces a candidate
    while True:
        action = next_action(run)
        if action is None or action.kind == "review":
            break
        if action.kind == "build":
            obs = reply(action, content="The real candidate version 1")
        else:
            obs = reply(action)
        run = observe(run, obs)

    review_action = next_action(run)
    assert review_action is not None and review_action.kind == "review"

    # Valid candidate digest observation succeeds
    real_digest = hashlib.sha256("The real candidate version 1".encode("utf-8")).hexdigest()
    valid_obs = reply(review_action, findings=["Defect found"])
    valid_obs.metadata["candidate_digest"] = real_digest
    valid_obs.metadata["role_id"] = review_action.role_id

    # Observation with stale digest fails closed
    stale_obs = reply(review_action, findings=["Defect found"])
    stale_obs.metadata["candidate_digest"] = "stale_fake_digest_0000000000000000000000000000000000000000"
    stale_obs.metadata["role_id"] = review_action.role_id

    with pytest.raises(ValueError, match="STALE_CANDIDATE_DIGEST"):
        observe(run, stale_obs)


# ---------------------------------------------------------------------------
# Feature A6: Parallel Blind Cohorts
# ---------------------------------------------------------------------------


def _drive_to_first_blind_seat(plan: RetinuePlan, run_id: str) -> TeamworkRun:
    """Advance a TeamworkRun through intake, build, and chain review to the first blind seat."""
    run = start_teamwork(
        "Build candidate and run blind reviews",
        run_id=run_id,
        retinue_plan=plan,
        acceptance_check=fixture_acceptance(),
    )
    while True:
        act = next_action(run)
        if act is None:
            break
        policy = plan.schedule.policy(act.role_id)
        if act.kind == "review" and policy.view == "blind":
            break
        obs = reply(act, content="def cand(): return 42" if act.kind == "build" else "")
        run = observe(run, obs)
    return run


def test_parallel_blind_cohort_dispatch_full_blind():
    """Verify parallel_blind_cohort_dispatch on a real TeamworkRun under full_blind schedule.

    Invariants:
    1. All 13 blind review actions are returned and executed concurrently without PFP_RAW_REPLY_REQUIRED.
    2. Merged observations strictly follow RETINUE_ROLE_ORDER even with out-of-order completion.
    3. Merged observations can be observed into run sequentially without ACTION_MISMATCH.
    4. Post-cohort execution advances cleanly to Woland and completes with 22/22 roster accounting.
    """
    raw_plan = load_retinue_plan()
    schedule = load_retinue_schedule("full_blind", raw_plan)
    plan = raw_plan.model_copy(update={"schedule": schedule})
    run = _drive_to_first_blind_seat(plan, "test_full_blind_cohort")

    pending_first = next_action(run)
    assert pending_first is not None
    assert pending_first.role_id == "annushka"
    assert pending_first.kind == "review"
    assert plan.schedule.policy("annushka").view == "blind"

    expected_blind_roles = [
        "annushka", "polina", "bengalsky", "stravinsky", "liudmila",
        "levy_matvei", "aphranius", "pontius_pilate", "mark_ratslayer",
        "yeshua", "margarita", "abadonna", "master",
    ]

    lock = threading.Lock()
    barrier = threading.Barrier(len(expected_blind_roles), timeout=10.0)
    threads_used: set[int] = set()
    dispatched_roles: list[str] = []
    completion_order: list[str] = []

    def concurrent_delayed_executor(action: TeamworkAction) -> TeamworkObservation:
        with lock:
            threads_used.add(threading.get_ident())
            dispatched_roles.append(action.role_id)

        assert action.candidate == "def cand(): return 42"
        assert action.findings == ()

        # Pre-compute reply before barrier synchronization to eliminate GIL contention during wake-up
        obs = reply(action, findings=())

        try:
            # Synchronize all 13 worker threads before sleeping to eliminate thread creation latency
            barrier.wait()
        except BaseException:
            barrier.abort()
            raise

        # Invert completion order: later roles sleep less and complete earlier
        role_idx = RETINUE_ROLE_ORDER.index(action.role_id)
        time.sleep((22 - role_idx) * 0.015)

        with lock:
            completion_order.append(action.role_id)
        return obs

    post_run = parallel_blind_cohort_dispatch(run, concurrent_delayed_executor, max_workers=13)

    # Invariant 1: Concurrency and authentication
    assert len(threads_used) > 1, "Must execute concurrently across multiple worker threads"
    assert sorted(dispatched_roles) == sorted(expected_blind_roles)
    assert len(dispatched_roles) == 13

    # Invariant 2: Deterministic roster order merge despite inverted completion order
    assert completion_order[0] != "annushka", "Completion order should be inverted"
    assert completion_order[0] == "master", "Master should complete first in inverted cohort"
    assert completion_order.index("master") < completion_order.index("annushka"), (
        "Master must complete before Annushka in inverted cohort"
    )
    cohort_observations = post_run.observations[7:20]
    observed_roles = [obs.metadata["role_id"] for obs in cohort_observations]
    assert observed_roles == expected_blind_roles, "Merged observations must strictly follow RETINUE_ROLE_ORDER"
    assert all("pfp" in obs.metadata for obs in cohort_observations), "Must contain valid PFP metadata"

    # Invariant 3: Sequential observe without ACTION_MISMATCH & post-cohort transition
    next_act = next_action(post_run)
    assert next_act is not None
    assert next_act.role_id == "woland"
    assert next_act.kind == "review"

    # Drive to completion to verify closed-roster totality
    finishing_run = post_run
    while (act := next_action(finishing_run)) is not None:
        finishing_run = observe(finishing_run, reply(act))

    cov = finishing_run.retinue_coverage
    assert cov["status"] == "OBSERVED"
    assert cov["complete"] is True
    assert cov["missing"] == []
    assert len(cov["observed"]) == 22


def test_parallel_blind_cohort_dispatch_quorum3_blind():
    """Verify parallel_blind_cohort_dispatch under quorum3_blind with clean reviews and findings.

    Invariants:
    1. Under clean reviews, quorum clean reviews (3) triggers after Koroviev, Annushka, Polina.
    2. Bengalsky through Master are skipped with reason QUORUM_REACHED.
    3. Merged observations observe without ACTION_MISMATCH despite skipped seats.
    4. Findings from Annushka reset clean streak, observing through Stravinsky before quorum.
    """
    raw_plan = load_retinue_plan()
    schedule = load_retinue_schedule("quorum3_blind", raw_plan)
    plan = raw_plan.model_copy(update={"schedule": schedule})

    # Case A: Clean reviews reach quorum after Polina
    run_clean = _drive_to_first_blind_seat(plan, "test_q3_blind_clean")
    post_run_clean = parallel_blind_cohort_dispatch(run_clean, lambda act: reply(act, findings=()))

    blind_observed_clean = [o.metadata["role_id"] for o in post_run_clean.observations[7:]]
    assert blind_observed_clean == ["annushka", "polina"]

    skips_clean = {s["role_id"]: s["reason"] for s in post_run_clean.retinue_coverage["schedule_skips"]}
    assert skips_clean["bengalsky"] == "QUORUM_REACHED"
    assert skips_clean["master"] == "QUORUM_REACHED"
    assert next_action(post_run_clean).role_id == "woland"

    # Case B: Review findings reset clean streak
    run_findings = _drive_to_first_blind_seat(plan, "test_q3_blind_findings")

    def finding_executor(act: TeamworkAction) -> TeamworkObservation:
        findings = ("annushka detected an anomaly",) if act.role_id == "annushka" else ()
        return reply(act, findings=findings)

    post_run_findings = parallel_blind_cohort_dispatch(run_findings, finding_executor)

    blind_observed_findings = [o.metadata["role_id"] for o in post_run_findings.observations[7:]]
    assert blind_observed_findings == ["annushka", "polina", "bengalsky", "stravinsky"]

    skips_findings = {s["role_id"]: s["reason"] for s in post_run_findings.retinue_coverage["schedule_skips"]}
    assert skips_findings["liudmila"] == "QUORUM_REACHED"
    assert skips_findings["master"] == "QUORUM_REACHED"
    assert next_action(post_run_findings).role_id == "woland"


def test_ref_parallel_blind_cohort_dispatch():
    pre_state = {
        "candidate": "def solve(): return 42",
        "observations": [{"role": "begemot", "summary": "built solver"}],
    }
    cohort_roles = ["koroviev", "annushka", "polina"]

    def koroviev_fn(state: dict[str, Any]) -> list[str]:
        # Verifies no peer findings exist in state
        assert "cohort_findings" not in state
        return ["missing docstring"]

    def annushka_fn(state: dict[str, Any]) -> list[str]:
        assert "cohort_findings" not in state
        return ["missing type annotation"]

    def polina_fn(state: dict[str, Any]) -> list[str]:
        assert "cohort_findings" not in state
        return []

    functions = {
        "koroviev": koroviev_fn,
        "annushka": annushka_fn,
        "polina": polina_fn,
    }

    closed_roster = ("annushka", "koroviev", "polina", "woland")
    post_state, observations = ref_parallel_blind_cohort_dispatch(
        pre_cohort_state=pre_state,
        cohort_roles=cohort_roles,
        reviewer_functions=functions,
        closed_roster=closed_roster,
    )

    # Invariant 1: Merged in closed roster order (annushka, koroviev, polina)
    observed_roles = [obs["role_id"] for obs in observations]
    assert observed_roles == ["annushka", "koroviev", "polina"]

    # Invariant 2: Bind digest reflects pre_state
    expected_digest = hashlib.sha256(
        json.dumps(pre_state, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    ).hexdigest()
    assert all(obs["bound_state_digest"] == expected_digest for obs in observations)

    # Invariant 3: Combined findings in post_state
    assert post_state["cohort_findings"] == ["missing type annotation", "missing docstring"]
    assert post_state["cohort_clean"] is False


# ---------------------------------------------------------------------------
# Feature F4: Retinue Presets & CLI Parsing
# ---------------------------------------------------------------------------


def test_retinue_presets_loading_and_tiers():
    p1 = load_retinue_preset("all-anthropic")
    assert p1["tier_frontier"] == "anthropic/claude-3.7-sonnet"
    assert p1["tier_fast"] == "anthropic/claude-3.5-haiku"

    p2 = load_retinue_preset("cross-family")
    assert "anthropic" in p2["tier_frontier"]
    assert "openai" in p2["tier_reasoning"]
    assert "google" in p2["tier_fast"]

    p3 = load_retinue_preset("cheap-falsifiers")
    assert "deepseek" in p3["tier_reasoning"]
    assert "google" in p3["tier_fast"]

    with pytest.raises(ValueError, match="PRESET_UNKNOWN"):
        load_retinue_preset("nonexistent-preset")


def test_retinue_preset_applied_to_run_and_actions():
    plan = load_retinue_plan()
    run = start_teamwork("Task with preset", run_id="preset_run", retinue_plan=plan, acceptance_check=fixture_acceptance())
    run = apply_preset_to_run(run, "cross-family")
    assert run.retinue_plan.preset == "cross-family"
    assert run.retinue_coverage.get("preset") == "cross-family"

    # Step 0 is hella: deterministic no_llm
    action = next_action(run)
    assert action is not None
    assert action.role_id == "hella"
    assert action.model_tier == "no_llm"
    assert action.assigned_family == "deterministic"

    # Advance hella to next seat (koroviev / intake)
    obs = reply(action)
    run = observe(run, obs)
    next_act = next_action(run)
    assert next_act is not None
    assert next_act.model_tier != ""
    assert next_act.assigned_model != ""
    assert next_act.assigned_family != ""

    # When observed, observation metadata inherits tier, model, model_family
    obs2 = reply(next_act)
    run = observe(run, obs2)
    last_obs = run.observations[-1]
    assert last_obs.metadata.get("tier") == next_act.model_tier
    assert last_obs.metadata.get("model") == next_act.assigned_model
    assert last_obs.metadata.get("model_family") == next_act.assigned_family


# ---------------------------------------------------------------------------
# Features A5, F1, F5: Multi-Model Tiers, Bundle Digest & Replay
# ---------------------------------------------------------------------------


def test_evaluate_cross_family_metrics():
    evaluations = [
        {"origin_model_family": "anthropic", "falsifier_model_family": "anthropic", "reproduced_by_host": True},
        {"origin_model_family": "anthropic", "falsifier_model_family": "openai", "reproduced_by_host": True},
        {"origin_model_family": "anthropic", "falsifier_model_family": "openai", "reproduced_by_host": False},
        {"origin_model_family": "openai", "falsifier_model_family": "openai", "reproduced_by_host": False},
    ]
    metrics = evaluate_cross_family_metrics(evaluations)
    assert metrics["within_family_claims"] == 2
    assert metrics["within_family_reproduced"] == 1
    assert metrics["within_family_rate"] == "0.5"
    assert metrics["cross_family_claims"] == 2
    assert metrics["cross_family_reproduced"] == 1
    assert metrics["cross_family_rate"] == "0.5"
    assert metrics["cross_family_divergence"] == "0"


def test_compute_bundle_digest_determinism_and_drift_sensitivity():
    preset = "cross-family"
    versions = {"begemot": "v1.2", "koroviev": "v2.0", "annushka": "v1.0"}
    checkers = ["syntax_gate", "test_runner"]

    digest1 = compute_bundle_digest(preset, versions, checkers)
    digest2 = compute_bundle_digest(preset, versions, checkers)
    assert digest1 == digest2
    assert len(digest1) == 64

    # Drift sensitivity: changing a version changes the digest
    versions_drifted = dict(versions, koroviev="v2.1")
    digest_drift = compute_bundle_digest(preset, versions_drifted, checkers)
    assert digest_drift != digest1

    # Drift sensitivity: changing checkers changes the digest
    digest_checkers = compute_bundle_digest(preset, versions, ["syntax_gate"])
    assert digest_checkers != digest1


def test_pack_verify_and_offline_replay_run_bundle():
    plan = load_retinue_plan()
    run = start_teamwork("Task for bundle test", run_id="bundle_run", retinue_plan=plan, acceptance_check=fixture_acceptance())
    run = apply_preset_to_run(run, "cross-family")

    recorded_turns = []
    # Execute 3 actions and record turns
    for _ in range(3):
        act = next_action(run)
        if act is None:
            break
        obs = reply(act)
        recorded_turns.append({
            "action_id": act.action_id,
            "role_id": act.role_id,
            "action": act.model_dump(mode="json"),
            "observation": obs.model_dump(mode="json"),
        })
        run = observe(run, obs)

    bundle = pack_run_bundle(
        run=run,
        preset_name="cross-family",
        prompt_family_versions={"begemot": "1.0", "koroviev": "1.0"},
        checker_ids=["fixture_checker"],
        turns=recorded_turns,
    )

    assert bundle["schema_version"] == "omega.woland.run-bundle.v1"
    assert verify_run_bundle(bundle) is True

    # Replay offline from clean initial run
    initial_clean_run = start_teamwork(
        "Task for bundle test",
        run_id="bundle_run",
        retinue_plan=load_retinue_plan(),
        acceptance_check=fixture_acceptance(),
    )
    initial_clean_run = apply_preset_to_run(initial_clean_run, "cross-family")

    replayed_run = replay_run_bundle(bundle, initial_run=initial_clean_run)
    assert len(replayed_run.observations) == 3
    assert [o.action_id for o in replayed_run.observations] == [t["action_id"] for t in recorded_turns]

    # Tampered bundle fails verification and replay
    tampered_bundle = dict(bundle, bundle_digest="0" * 64)
    assert verify_run_bundle(tampered_bundle) is False
    with pytest.raises(ValueError, match="BUNDLE_DIGEST_MISMATCH"):
        replay_run_bundle(tampered_bundle, initial_run=initial_clean_run)


def test_cli_preset_parsing(tmp_path):
    from omega_engine_woland.entrypoints.teamwork_cli import main

    state_path = tmp_path / "test_preset_state.json"
    res = main([
        "start",
        "--objective", "CLI Preset Task",
        "--preset", "cross-family",
        "--state", str(state_path),
        "--checker-id", "test_checker",
        "--check-command", "true",
    ])
    assert res == 0
    assert state_path.exists()
    loaded_state = json.loads(state_path.read_text(encoding="utf-8"))
    assert loaded_state.get("retinue_plan", {}).get("preset") == "cross-family"
