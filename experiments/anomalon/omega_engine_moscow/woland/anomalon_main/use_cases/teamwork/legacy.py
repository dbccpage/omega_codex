"""Origin claim: one small workflow for IDE host steps and Python callbacks. AuthorityEffect: None.

Observations are reports from the bound executor, not checker certificates.
There is no provider discovery, tool execution, scheduler or background worker here.
"""

from __future__ import annotations

import hashlib
import json
import uuid
from collections.abc import Callable
from dataclasses import dataclass
from functools import lru_cache
from typing import Any, Literal

from pydantic import (
    BaseModel,
    ConfigDict,
    Field,
    field_validator,
    model_serializer,
    model_validator,
)

from omega_engine_woland.domain.checked_reuse import BoundReuseFile, CheckedReuseResult
from omega_engine_woland.domain.ddc_program import DdcProgramBinding
from omega_engine_woland.domain.native_gate_check import (
    NativeGateCheck,
    decode_native_json,
    native_gate_summary,
    validate_native_gate_receipt,
)
from omega_engine_woland.use_cases.teamwork_schedule import RetinueSchedule, seat_decision


from .brief import (CURRENT_TEAMWORK_VERSIONS, RETINUE_ROLE_ORDER, PRESET_CONFIGURATIONS, load_retinue_preset, FalsificationTicket, FalsificationQueue, RetinueStep, RetinuePlan, _role_ids, _seat_ids, _require_retinue_order, _retinue_stage, _operation_lookup, _validate_bound_operation, _validate_operation_binding, _validate_retinue_communication, _validate_retinue_step, _retinue_role_id, _retinue_members, _compiled_step, _compiled_steps, build_retinue_plan, TeamworkObservation, TeamworkHostObservation, TeamworkDdcProgram, IntelligenceRead, TaskCheck, HostAcceptanceRequirement, TeamworkContinuation, AttachedOperad, TeamworkBrief, OptionalToolRoute, TeamworkAction, POST_RUN_LEARNING_INSTRUCTIONS, _INSTRUCTIONS, _pop_blank_fields, _pop_named, _pop_absent_binding, _pop_historical_action_fields, _reuse_selected, _any_present, _any_missing, _reuse_binding_broken, _validate_checked_reuse, _non_string_key, _closed_artifact_schema, _validate_closed_schema, _clarification_unbound, _validate_clarification_policy, _validate_clarification_acceptance, _validate_feedback_policy_version, _validate_v2_acceptance, _validate_current_allowance, _validate_v4_workflow, _validate_retinue_workflow, _reject_legacy_native_gate, _required_role_ids, _observed_role_ids, _schedule_skips, _skipped_role_ids, _missing_role_ids, _roles_in, _APPROVAL_WORDS, _reviewer_finding_set, _host_observations, _host_finding_set, _host_check_failed, _observation_faults, _trace_fault_pair, _coverage_base, _attach_schedule_coverage, _measured_retinue_coverage, _task_identity, _open_findings, _gap_sources, _coverage_gap_names, _finish_pending, _attach_current_continuation, _continuation_record, _course, intelligence_sources, _optional_route, _f0_list, _f0_two_args, _f0_from_args, _f0_kwargs_findings, _f0_kwargs_verdict, _f0_from_kwargs, _f0_require_active, _f0_dict_faults, _f0_host_faults, _f0_text, _f0_approval, _f0_reproduced, _f0_row, _f0_split_findings, _f0_flagged, _f0_result, evaluate_f0_submission, effective_acceptance, ddc_task_premises)

def _indexed_points(run: TeamworkRun) -> dict:
    return {point.after_observations: point for point in run.continuations}


def _continuation_past_end(run: TeamworkRun, points: dict) -> bool:
    for index in points:
        if index > len(run.observations):
            return True
    return False


def _require_continuation_positions(run: TeamworkRun, points: dict) -> None:
    if len(points) != len(run.continuations) or _continuation_past_end(run, points):
        raise ValueError("CONTINUATION_POSITION_INVALID")


def _intake_frontier(run: TeamworkRun) -> tuple:
    if run.intelligence:
        return tuple(sorted(set(run.intelligence.findings)))
    return ()


class _Legacy:
    def __init__(self, run: TeamworkRun) -> None:
        self.repair_limit = run.max_repairs
        self.action_limit = run.max_actions
        self.stage = "build"
        self.repairs = 0
        self.learning_applied = False
        self.producer = None
        self.reason = ""
        self.resume_stage = None
        self.frontier = _intake_frontier(run)
        self.artifacts: dict[str, str] = {}
        self.repair_frontier = ()
        self.repair_before: dict = {}
        self.points = _indexed_points(run)


def _legacy_cap(state: _Legacy, index: int) -> None:
    if state.stage in _INSTRUCTIONS and index >= state.action_limit:
        state.stage, state.resume_stage, state.reason = "partial", state.stage, "ACTION_ALLOWANCE_EXHAUSTED"
    if state.stage == "repair" and state.repairs >= state.repair_limit:
        state.stage, state.resume_stage, state.reason = "partial", "repair", "REPAIR_ALLOWANCE_EXHAUSTED"


def _legacy_resume(state: _Legacy, index: int) -> None:
    if index not in state.points:
        return
    point = state.points[index]
    if state.stage not in ("blocked", "partial") or state.resume_stage is None:
        raise ValueError("CONTINUATION_POSITION_INVALID: only stopped work can resume")
    state.repair_limit += point.additional_repairs
    state.action_limit += point.additional_actions
    state.stage, state.reason = state.resume_stage, ""


def _legacy_block(state: _Legacy, result: TeamworkObservation, attempted: str) -> None:
    stripped = []
    for finding in result.findings:
        stripped.append(finding.strip())
    state.frontier = tuple(sorted({*state.frontier, *stripped}))
    state.stage, state.resume_stage = "blocked", attempted
    state.reason = str(result.metadata.get("failure_code", "REQUIRED_ACTION_UNAVAILABLE"))


def _legacy_findings(state: _Legacy, result: TeamworkObservation) -> None:
    stripped = {finding.strip() for finding in result.findings}
    state.frontier = tuple(sorted(stripped))
    state.resume_stage = "repair"
    if state.repair_frontier == state.frontier and state.artifacts == state.repair_before:
        state.stage, state.reason = "partial", "NO_PROGRESS"
        return
    if state.repairs >= state.repair_limit:
        state.stage, state.reason = "partial", "REPAIR_ALLOWANCE_EXHAUSTED"
        return
    state.stage = "repair"


def _legacy_review_stage(run: TeamworkRun) -> str:
    if run.intelligence:
        return "recheck"
    if run.learn_after_run:
        return "learn"
    return "completed"


def _legacy_digest_stage(run: TeamworkRun, state: _Legacy) -> str:
    if run.learn_after_run and not state.learning_applied:
        return "learn"
    return "completed"


def _legacy_learn_changed(result: TeamworkObservation, previous: dict) -> bool:
    if result.metadata.get("changed_paths"):
        return True
    return bool(result.artifacts) and result.artifacts != previous


def _legacy_clear_stage(run: TeamworkRun, state: _Legacy, result: TeamworkObservation, previous: dict) -> None:
    if state.stage == "review":
        state.stage = _legacy_review_stage(run)
        return
    if state.stage == "recheck":
        state.stage, state.frontier = "digest", ()
        return
    if state.stage == "digest":
        state.stage, state.frontier = _legacy_digest_stage(run, state), ()
        return
    changed = _legacy_learn_changed(result, previous)
    state.learning_applied = bool(run.intelligence and changed)
    state.stage, state.frontier = ("recheck" if state.learning_applied else "completed"), ()


def _legacy_checked(run: TeamworkRun, state: _Legacy, result: TeamworkObservation, previous: dict) -> None:
    if result.findings:
        _legacy_findings(state, result)
        return
    _legacy_clear_stage(run, state, result, previous)


def _legacy_apply(run: TeamworkRun, state: _Legacy, index: int) -> None:
    result = run.observations[index]
    attempted = state.stage
    previous = dict(state.artifacts)
    if state.stage == "repair":
        state.repairs += 1  # A failed/unavailable attempt also spends allowance.
        state.repair_frontier, state.repair_before = state.frontier, dict(state.artifacts)
    state.artifacts.update(result.artifacts)
    if result.blocked:
        _legacy_block(state, result, attempted)
        return
    if state.stage in ("review", "recheck", "digest", "learn"):
        _legacy_checked(run, state, result, previous)
        return
    state.learning_applied = False  # A new build/repair needs its own learning review.
    state.producer = result
    state.stage = "review"


def _legacy_step(run: TeamworkRun, state: _Legacy, index: int) -> bool:
    _legacy_cap(state, index)
    _legacy_resume(state, index)
    _legacy_cap(state, index)
    if index == len(run.observations):
        return True
    if state.stage not in _INSTRUCTIONS:
        raise ValueError("TERMINAL_RUN: observations after completion")
    _legacy_apply(run, state, index)
    return False


def _legacy_intake_block(run: TeamworkRun, state: _Legacy):
    if not run.intelligence or not run.intelligence.coverage_gaps:
        return None
    return ("blocked", None, 0, (state.repair_limit, state.action_limit), "INTAKE_COVERAGE_OPEN", "build",
            tuple(run.intelligence.findings))


def _trace_legacy(run: TeamworkRun) -> tuple:
    """Replay sequential observations and explicit resumption points, never reset."""
    state = _Legacy(run)
    blocked = _legacy_intake_block(run, state)
    if blocked is not None:
        return blocked
    _require_continuation_positions(run, state.points)
    for index in range(len(run.observations) + 1):
        if _legacy_step(run, state, index):
            break
    return (state.stage, state.producer, state.repairs, (state.repair_limit, state.action_limit),
            state.reason, state.resume_stage, state.frontier)


def _observation_prefix(run: TeamworkRun, index: int) -> TeamworkRun:
    kept = []
    for point in run.continuations:
        if point.after_observations <= index:
            kept.append(point)
    return run.model_copy(update={"observations": run.observations[:index], "continuations": tuple(kept)})


class _Retinue:
    def __init__(self, run: TeamworkRun, plan: RetinuePlan) -> None:
        self.plan = plan
        self.repair_limit = run.max_repairs
        self.action_limit = run.max_actions
        self.mode = "plan"
        self.cursor = 0
        self.repairs = 0
        self.producer = None
        self.reason = ""
        self.stopped = False
        self.resume_stage = None
        self.frontier = _intake_frontier(run)
        self.initial_findings = self.frontier
        self.artifacts: dict[str, str] = {}
        self.repair_frontier = ()
        self.repair_before: dict = {}
        self.repair_candidate = ""
        self.learning_applied = False
        self.points = _indexed_points(run)
        self.stage = ""
        self.descriptor = ("", "", "host")

    def pending(self):
        if self.mode in ("plan", "review_repair"):
            step = self.plan.steps[self.cursor]
            return step.kind, (step.role_id, step.phase, step.communication)
        if self.mode == "repair":
            return "repair", ("margarita", "repair", "pfp")
        if self.mode in ("recheck", "digest"):
            role = "host_digestion"
            if self.mode == "recheck":
                role = "host_acceptance"
            return self.mode, (role, self.mode, "host")
        return self.mode, ("", "", "host")


def _retinue_cap(state: _Retinue, index: int) -> None:
    if state.stopped or state.stage not in _INSTRUCTIONS:
        return
    if index >= state.action_limit:
        state.stage, state.reason, state.stopped = "partial", "ACTION_ALLOWANCE_EXHAUSTED", True
    elif state.stage == "repair" and state.repairs >= state.repair_limit:
        state.stage, state.reason, state.stopped = "partial", "REPAIR_ALLOWANCE_EXHAUSTED", True
    if state.stopped:
        state.resume_stage = state.pending()[0]


def _retinue_resume_reason(state: _Retinue, index: int) -> str:
    if index >= state.action_limit:
        return "ACTION_ALLOWANCE_EXHAUSTED"
    return "REPAIR_ALLOWANCE_EXHAUSTED"


def _retinue_resume(state: _Retinue, index: int) -> None:
    if index not in state.points:
        return
    point = state.points[index]
    if not state.stopped or state.resume_stage is None:
        raise ValueError("CONTINUATION_POSITION_INVALID: only stopped work can resume")
    state.repair_limit += point.additional_repairs
    state.action_limit += point.additional_actions
    state.stage, state.descriptor = state.pending()
    state.reason, state.stopped = "", False
    repair_capped = state.stage == "repair" and state.repairs >= state.repair_limit
    if index >= state.action_limit or repair_capped:
        state.stage, state.stopped = "partial", True
        state.reason = _retinue_resume_reason(state, index)


def _retinue_bind(run: TeamworkRun, state: _Retinue, index: int):
    prefix = _observation_prefix(run, index)
    action = _make_action(prefix, state.stage, state.producer, state.frontier, state.descriptor)
    result = run.observations[index]
    _validate_retinue_observation(action, result)
    _validate_action_result(run, action, result)
    return result, dict(state.artifacts)


def _retinue_block(state: _Retinue, result: TeamworkObservation) -> None:
    state.frontier = tuple(sorted({*state.frontier, *result.findings}))
    state.resume_stage = state.stage
    state.stage, state.stopped = "blocked", True
    state.reason = str(result.metadata.get("failure_code", "REQUIRED_ACTION_UNAVAILABLE"))


def _retinue_produced(state: _Retinue, result: TeamworkObservation) -> None:
    state.producer = result
    state.learning_applied = False
    # Intake/source findings are build requirements, not evidence that
    # the resulting artifact still fails. Every reviewer receives those
    # retained contributions and reports any unresolved defect afresh.
    state.frontier = ()
    state.mode, state.cursor = ("review_repair", 6)
    if state.stage == "build":
        state.mode, state.cursor = ("plan", 6)


def _retinue_reviewed(state: _Retinue, result: TeamworkObservation) -> bool:
    state.frontier = tuple(sorted({*state.frontier, *result.findings}))
    state.cursor += 1
    return state.cursor < 21


def _retinue_clear_recheck(run: TeamworkRun, state: _Retinue) -> None:
    state.cursor = 21
    if run.intelligence:
        state.mode = "digest"
        return
    state.mode = "plan"
    if state.learning_applied:
        state.mode = "completed"


def _retinue_clear_learn(run: TeamworkRun, state: _Retinue, result: TeamworkObservation, previous: dict) -> None:
    changed = _legacy_learn_changed(result, previous)
    state.learning_applied = bool((run.intelligence or run.acceptance_check) and changed)
    state.mode = "completed"
    if state.learning_applied:
        state.mode = "recheck"


def _retinue_clear_checked(run: TeamworkRun, state: _Retinue, result: TeamworkObservation, previous: dict) -> None:
    if state.stage == "recheck":
        _retinue_clear_recheck(run, state)
        return
    if state.stage == "digest":
        state.mode, state.cursor = ("plan", 21)
        if state.learning_applied:
            state.mode, state.cursor = ("completed", 21)
        return
    _retinue_clear_learn(run, state, result, previous)


def _retinue_checked(run: TeamworkRun, state: _Retinue, result: TeamworkObservation, previous: dict) -> bool:
    state.frontier = tuple(sorted(set(result.findings)))
    if state.frontier:
        return False
    _retinue_clear_checked(run, state, result, previous)
    return True


def _retinue_progress(run: TeamworkRun, state: _Retinue, result: TeamworkObservation, previous: dict) -> bool:
    if state.stage in ("build", "repair"):
        _retinue_produced(state, result)
        return True
    if state.stage == "review":
        return _retinue_reviewed(state, result)
    if state.stage in ("recheck", "digest", "learn"):
        return _retinue_checked(run, state, result, previous)
    return False


def _retinue_same_repair(state: _Retinue) -> bool:
    if state.repair_frontier != state.frontier or state.artifacts != state.repair_before:
        return False
    current = ""
    if state.producer:
        current = state.producer.content
    return current == state.repair_candidate


def _retinue_frontier_gate(run: TeamworkRun, state: _Retinue) -> None:
    if not state.frontier:
        state.mode, state.cursor = ("plan", 21)
        if run.intelligence or run.acceptance_check:
            state.mode, state.cursor = ("recheck", 21)
        return
    state.mode = "repair"
    state.resume_stage = "repair"
    if _retinue_same_repair(state):
        state.stage, state.reason, state.stopped = "partial", "NO_PROGRESS", True
        return
    if state.repairs >= state.repair_limit:
        state.stage, state.reason, state.stopped = "partial", "REPAIR_ALLOWANCE_EXHAUSTED", True


def _retinue_apply(run: TeamworkRun, state: _Retinue, index: int) -> None:
    result, previous = _retinue_bind(run, state, index)
    if state.stage == "repair":
        state.repairs += 1
        state.repair_frontier, state.repair_before = state.frontier, dict(state.artifacts)
        state.repair_candidate = ""
        if state.producer:
            state.repair_candidate = state.producer.content
    state.artifacts.update(result.artifacts)
    if result.blocked:
        _retinue_block(state, result)
        return
    if _retinue_progress(run, state, result, previous):
        return
    _retinue_frontier_gate(run, state)


def _retinue_step(run: TeamworkRun, state: _Retinue, index: int) -> bool:
    if not state.stopped:
        state.stage, state.descriptor = state.pending()
    _retinue_cap(state, index)
    _retinue_resume(state, index)
    if index == len(run.observations):
        return True
    if state.stopped or state.stage not in _INSTRUCTIONS:
        raise ValueError("TERMINAL_RUN: observations after stopped or completed work")
    _retinue_apply(run, state, index)
    return False


def _retinue_result(state: _Retinue) -> tuple:
    return (state.stage, state.producer, state.repairs, (state.repair_limit, state.action_limit),
            state.reason, state.resume_stage, state.frontier, state.descriptor)


def _retinue_intake_block(run: TeamworkRun, state: _Retinue):
    if not run.intelligence or not run.intelligence.coverage_gaps:
        return None
    return ("blocked", None, 0, (state.repair_limit, state.action_limit), "INTAKE_COVERAGE_OPEN",
            "review", state.initial_findings, ("hella", "intake", "deterministic"))


def _trace_retinue(run: TeamworkRun) -> tuple:
    """Replay the governed plan, every raw role reply, and additive resumptions."""
    plan = run.retinue_plan
    if plan is None:
        raise ValueError("RETINUE_PLAN_REQUIRED")
    plan.validate_totality()
    state = _Retinue(run, plan)
    _require_continuation_positions(run, state.points)
    blocked = _retinue_intake_block(run, state)
    if blocked is not None:
        return blocked
    state.stage, state.descriptor = state.pending()
    for index in range(len(run.observations) + 1):
        if _retinue_step(run, state, index):
            break
    return _retinue_result(state)


from .trace_v3 import (_trace, _query_shape, _artifact_digest_matches, _decode_query_candidate, _query_candidate, _CAPTURE_KEYS, _query_host_check, _query_check_binding, _query_capture_meta, _query_capture_shape, _capture_byte, _capture_bytes, _capture_streams_match, _query_output_head, _query_output_binding, _query_output_matches, _query_disposition_record, _checked_query_body, _checked_query_disposition, _v3_final_diagnostics, _v3_semantic_finish, _pending_plan, _pending_repair, _pending_recheck, _pending_digest, _pending_learning_review, _pending_store, _pending_learn, _pending_complete, _V3_PENDING, _v3_pending, _v3_after_learning, _v3_stopped_mode, _V3, _V3_EVAL_MODES, _V3_LEARN_MODES, _v3_eval_finish_actions, _v3_allow_eval, _v3_learn_finish_actions, _v3_learn_action_stop, _v3_learn_eval_stop, _v3_allow_learn, _v3_allowance, _v3_resume_learning, _v3_resume_point, _v3_context, _v3_bind, _v3_spend, _v3_route, _v3_take_route, _v3_blocked_destination, _v3_on_blocked, _v3_produced, _v3_after_build, _v3_corrected_mode, _v3_learning_review, _v3_check_claim_digest, _cohort_clean_findings, _v3_note_clean, _v3_same_repair, _v3_cohort_done, _v3_after_cohort_review, _v3_after_review, _claim_overlaps, _matching_claims, _v3_account_host_failed, _v3_host_failed, _v3_account_recheck, _handoff_entry, _other_residual, _collect_handoff, _v3_finish_digest, _v3_merge_advisory, _v3_keep_digest_query, _v3_apply_checked, _v3_reject_unchecked_query, _v3_apply_query, _v3_store_or_review, _v3_enter_repair, _v3_native_recheck_mode, _v3_source_recheck_mode, _v3_after_recheck_mode, _v3_after_query, _v3_after_recheck_or_digest, _v3_store_mode, _v3_after_store, _v3_clear_handoff, _v3_learn_query, _v3_learn_follow, _v3_learn_next, _v3_after_learn, _v3_native_post, _v3_native_learn_post, _v3_native_plan, _v3_native_recheck, _v3_native_learn_recheck, _v3_native_finish, _V3_NATIVE, _v3_after_native, _v3_after_complete, _V3_STAGE, _v3_apply_stage, _v3_observe, _v3_step, _v3_result, _trace_v3)
from .actions import (_validate_retinue_observation, _validate_retained_role_bytes, next_action, _schedule_of, _seat_id_set, _blind_review, _strip_action_state, _producer_index, _intake_build_ids, _keep_intake_build, _trim_blind_observations, _action_wire, _read_sources, _merged_artifacts, _collect_materials, _role_step, _assigned_model, _assigned_family, _role_assignment, _INTAKE_TEXT, _ROLE_TAIL, _BLIND_REVIEW_TEXT, _OPEN_REVIEW_TEXT, _HELLA_TEXT, _ABADONNA_TEXT, _MASTER_TEXT, _role_preamble, _review_suffix, _named_role_text, _role_text, _with_role, _LEARN_CONSUME, _LEARN_BINDING, _LEARN_HOST, _context_program, _learn_instructions, _latest_match, _is_bezdomny_learn, _is_host_digestion, _model_dump_or_none, _host_observation_dump, _semantic_learning_context, _LEARNING_REVIEW_TEXT, _LEARNING_CORRECTION_TEXT, _learning_phase_text, _clarification_from, _learning_bundle, _brief_operator, _visible_brief, _CLARIFICATION_PERMIT, _CLARIFICATION_CONTEXT, _with_brief, _pending_route, _with_route, _acceptance_chain, _contribution_visible, _role_contributions, _current_run_id, _candidate_text, _plan_sha, _acceptance_fields, _native_gate_batches, _HOST_CAPTURE_KEYS, _host_observation_row, _host_capture_present, _host_execution, _native_host_observations, _context_value, _assemble_action, _make_action, _require_pending_refusal, _require_tool_failure_text, _reject_illegal_alternative, _optional_tool_route, _tool_failure_metadata, tool_unavailable, _reject_legacy_observe, _require_matching_action, _stamp_assigned_field, _stamp_assignment, observe, _validate_review_digest, _route_context_changed, _validate_optional_route_context, _native_should_stop, _validate_native_receipt, _validate_native_gate_action, _ddc_prompt_digest, _ddc_premises_digest, _ddc_binding_broken, _ddc_readback_broken, _run_intake_broken, _validate_stored_intake, _validate_ddc_readback, _stopped_artifact_changed, _stopped_candidate_changed, _learn_consumption_broken, _validate_learn_consumption, _validate_host_intelligence_intake, _validate_current_contracts, _learning_paths_apply, _artifacts_rebound, _require_retained_keys, _validate_digest_bindings, _validate_retinue_artifacts, _acceptance_identity_unbound, _acceptance_check_unbound, _validate_acceptance_recheck, _path_text_changed, _paths_changed, _reason_present, _require_learning_outcome, _stamp_learning_stage, _validate_learning_outcome, _stamp_learning_review, _bound_learning_applies, _missing_learning_output, _require_bound_application, _bound_source_id, _bound_recheck_identity, _bound_recheck_unbound, _validate_bound_recheck, _digestion_ancestry_broken, _validate_bound_digest, _validate_bound_intelligence, _validate_action_result)
from .run import (TeamworkRun, _require_acceptance_binding, _require_start_plan, _reject_unbound_explicit_checks, _require_checker_command, _teamwork_schema, _teamwork_run_id, _teamwork_objective, start_teamwork, _reject_legacy_resume, _reject_open_intake, _observation_coverage_open, _reject_open_sources, _reject_unstopped_resume, _require_continuation_allowance, resume_teamwork, _automatic_density_checkpoint, _density_checkpoint, _drive_executor_gate, _executor_failure, _drive_one, drive_teamwork, ref_parallel_blind_cohort_dispatch, _cohort_schedule, _cohort_first_action, _cohort_producer_match, _cohort_producer, _cohort_trace_producer, _cohort_step_closed, _collect_blind_actions, _run_cohort, _merge_cohort_seat, _merge_cohort, parallel_blind_cohort_dispatch, apply_preset_to_run, pack_run_bundle, verify_run_bundle, replay_run_bundle)
