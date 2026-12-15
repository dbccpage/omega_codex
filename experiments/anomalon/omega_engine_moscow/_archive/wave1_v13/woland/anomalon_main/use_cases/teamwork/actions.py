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
from .legacy import (_indexed_points, _continuation_past_end, _require_continuation_positions, _intake_frontier, _Legacy, _legacy_cap, _legacy_resume, _legacy_block, _legacy_findings, _legacy_review_stage, _legacy_digest_stage, _legacy_learn_changed, _legacy_clear_stage, _legacy_checked, _legacy_apply, _legacy_step, _legacy_intake_block, _trace_legacy, _observation_prefix, _Retinue, _retinue_cap, _retinue_resume_reason, _retinue_resume, _retinue_bind, _retinue_block, _retinue_produced, _retinue_reviewed, _retinue_clear_recheck, _retinue_clear_learn, _retinue_clear_checked, _retinue_checked, _retinue_progress, _retinue_same_repair, _retinue_frontier_gate, _retinue_apply, _retinue_step, _retinue_result, _retinue_intake_block, _trace_retinue)
from .trace_v3 import (_trace, _query_shape, _artifact_digest_matches, _decode_query_candidate, _query_candidate, _CAPTURE_KEYS, _query_host_check, _query_check_binding, _query_capture_meta, _query_capture_shape, _capture_byte, _capture_bytes, _capture_streams_match, _query_output_head, _query_output_binding, _query_output_matches, _query_disposition_record, _checked_query_body, _checked_query_disposition, _v3_final_diagnostics, _v3_semantic_finish, _pending_plan, _pending_repair, _pending_recheck, _pending_digest, _pending_learning_review, _pending_store, _pending_learn, _pending_complete, _V3_PENDING, _v3_pending, _v3_after_learning, _v3_stopped_mode, _V3, _V3_EVAL_MODES, _V3_LEARN_MODES, _v3_eval_finish_actions, _v3_allow_eval, _v3_learn_finish_actions, _v3_learn_action_stop, _v3_learn_eval_stop, _v3_allow_learn, _v3_allowance, _v3_resume_learning, _v3_resume_point, _v3_context, _v3_bind, _v3_spend, _v3_route, _v3_take_route, _v3_blocked_destination, _v3_on_blocked, _v3_produced, _v3_after_build, _v3_corrected_mode, _v3_learning_review, _v3_check_claim_digest, _cohort_clean_findings, _v3_note_clean, _v3_same_repair, _v3_cohort_done, _v3_after_cohort_review, _v3_after_review, _claim_overlaps, _matching_claims, _v3_account_host_failed, _v3_host_failed, _v3_account_recheck, _handoff_entry, _other_residual, _collect_handoff, _v3_finish_digest, _v3_merge_advisory, _v3_keep_digest_query, _v3_apply_checked, _v3_reject_unchecked_query, _v3_apply_query, _v3_store_or_review, _v3_enter_repair, _v3_native_recheck_mode, _v3_source_recheck_mode, _v3_after_recheck_mode, _v3_after_query, _v3_after_recheck_or_digest, _v3_store_mode, _v3_after_store, _v3_clear_handoff, _v3_learn_query, _v3_learn_follow, _v3_learn_next, _v3_after_learn, _v3_native_post, _v3_native_learn_post, _v3_native_plan, _v3_native_recheck, _v3_native_learn_recheck, _v3_native_finish, _V3_NATIVE, _v3_after_native, _v3_after_complete, _V3_STAGE, _v3_apply_stage, _v3_observe, _v3_step, _v3_result, _trace_v3)

def _validate_retinue_observation(action: TeamworkAction, result: TeamworkObservation) -> None:
    if result.action_id != action.action_id:
        raise ValueError("ACTION_MISMATCH: result does not bind the pending task and candidate")
    if result.metadata.get("role_id") != action.role_id:
        raise ValueError("RETINUE_ROLE_MISMATCH: bind the actual pending role")
    from omega_engine_woland.use_cases.teamwork_pfp import validate_teamwork_observation

    _validate_retained_role_bytes(
        json.dumps(action.model_dump(mode="json"), sort_keys=True, separators=(",", ":"), allow_nan=False),
        json.dumps(result.model_dump(mode="json"), sort_keys=True, separators=(",", ":"), allow_nan=False),
        validate_teamwork_observation)


@lru_cache(maxsize=128)
def _validate_retained_role_bytes(action_json: str, result_json: str, validator: Callable) -> None:
    """Memoize only a pure exact-byte check, never host readback or execution.

    Nested mutable metadata is serialized on every call, so changing any retained
    byte or action binding invokes the validator again. A replaced validator has
    a different key. The bounded cache makes repeated state replay practical.
    """
    validator(TeamworkAction.model_validate_json(action_json),
              TeamworkObservation.model_validate_json(result_json))



def next_action(run: TeamworkRun) -> TeamworkAction | None:
    trace = _trace_v3(run) if run.schema_version in CURRENT_TEAMWORK_VERSIONS else (
        _trace_retinue(run) if run.schema_version == "omega.woland.teamwork.v2" else _trace_legacy(run))
    stage, producer, _spent, _limits, _reason, _resume_stage, frontier = trace[:7]
    if stage not in _INSTRUCTIONS:
        return None
    descriptor = trace[7] if run.retinue_plan is not None else ("", "", "pfp")
    return _make_action(run, stage, producer, frontier, descriptor,
        v3_context={**trace[8], "stopped_reason": trace[4]} if len(trace) > 8 else None)



def replayed_actions(run: TeamworkRun) -> list[TeamworkAction | None]:
    """The action each observation answered: ``next_action`` of every prefix, in order.

    W-02 (Woland reference 2026-11-16): a current-workflow run is replayed once and every
    prefix's action is built from that pass; the verdict and the reports used to replay
    the history once per observation. Older workflows keep the per-prefix replay.
    """
    from .legacy import _observation_prefix

    if run.schema_version not in CURRENT_TEAMWORK_VERSIONS:
        return [next_action(_observation_prefix(run, index)) for index in range(len(run.observations))]
    prefixes: list = []
    try:
        _trace_v3(run, prefixes)
    except ValueError:
        # Observation len(prefixes) - 1 did not bind. Every prefix before it is exact (it is
        # read before that observation is bound); the prefixes after it are replayed one by
        # one below, exactly as before W-02, so they raise or answer as they always did.
        pass
    count = len(run.observations)
    actions: list[TeamworkAction | None] = []
    for index, trace in enumerate(prefixes[:count]):
        stage, producer, _spent, _limits, reason, _resume, frontier, descriptor, extra = trace
        actions.append(None if stage not in _INSTRUCTIONS else _make_action(
            _observation_prefix(run, index), stage, producer, frontier, descriptor,
            v3_context={**extra, "stopped_reason": reason}))
    actions.extend(next_action(_observation_prefix(run, index)) for index in range(len(actions), count))
    return actions


def _schedule_of(run: TeamworkRun):
    if run.retinue_plan is None:
        return None
    return run.retinue_plan.schedule


def _seat_id_set(schedule) -> set[str]:
    found = set()
    for seat in schedule.seats:
        found.add(seat.role_id)
    return found


def _blind_review(run: TeamworkRun, phase: str, role_id: str) -> bool:
    schedule = _schedule_of(run)
    if schedule is None or phase != "review":
        return False
    if role_id not in _seat_id_set(schedule):
        return False
    return schedule.policy(role_id).view == "blind"


def _strip_action_state(run: TeamworkRun, state: dict) -> None:
    # Provider custody is outside the semantic task; replay keeps the original action ID.
    state.pop("provider_binding")
    state.pop("episode_binding", None)
    if run.retinue_plan is None:
        state.pop("retinue_plan")  # Never backdate the new workflow into historical action IDs.
        state.pop("acceptance_check")
    if not run.learn_after_run:
        state.pop("learn_after_run")  # Preserve pending action IDs from legacy state files.


def _producer_index(run: TeamworkRun, producer_action_id) -> int:
    for idx, obs in enumerate(run.observations):
        if obs.action_id == producer_action_id:
            return idx
    return -1


def _intake_build_ids(run: TeamworkRun) -> set[str]:
    found = set()
    for step in run.retinue_plan.steps:
        if step.phase in ("intake", "build"):
            found.add(step.role_id)
    return found


def _keep_intake_build(run: TeamworkRun, state: dict) -> None:
    roles = _intake_build_ids(run)
    kept = []
    for obs in state["observations"]:
        if obs.get("metadata", {}).get("role_id") in roles:
            kept.append(obs)
    state["observations"] = kept


def _trim_blind_observations(run: TeamworkRun, state: dict, producer, role_id: str) -> None:
    state["_blind_role_id"] = role_id
    producer_action_id = None
    if producer:
        producer_action_id = producer.action_id
    producer_idx = _producer_index(run, producer_action_id)
    if producer_idx >= 0:
        state["observations"] = state["observations"][:producer_idx + 1]
        return
    if run.retinue_plan is not None:
        _keep_intake_build(run, state)


def _action_wire(run: TeamworkRun, producer, role_id: str, phase: str) -> tuple[str, bool]:
    from omega_engine_woland.infrastructure.prompt_geometry import discard_geometry_diagnostics

    state = run.model_dump(mode="json")
    discard_geometry_diagnostics(state)
    _strip_action_state(run, state)
    blind = _blind_review(run, phase, role_id)
    if blind and phase == "review":
        _trim_blind_observations(run, state, producer, role_id)
    wire = json.dumps(state, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return wire, blind


def _read_sources(run: TeamworkRun, source, source_reads: list, findings):
    artifacts: dict[str, str] = {}
    for item in run.observations:
        artifacts.update(item.artifacts)
        if item.intelligence:
            source = item.intelligence
            source_reads.append(source)
    if source and not run.observations:
        findings = source.findings
    return findings, source, source_reads, artifacts


def _merged_artifacts(run: TeamworkRun) -> dict[str, str]:
    artifacts: dict[str, str] = {}
    for item in run.observations:
        artifacts.update(item.artifacts)
    return artifacts


def _collect_materials(run: TeamworkRun, producer, frontier):
    findings = frontier
    source = run.intelligence
    source_reads = []
    if source:
        source_reads = [source]
    if source or (run.retinue_plan is not None and run.feedback_policy):
        return _read_sources(run, source, source_reads, findings)
    if run.retinue_plan is not None:
        return findings, source, source_reads, _merged_artifacts(run)
    artifacts: dict[str, str] = {}
    if producer:
        artifacts = producer.artifacts
    return findings, source, source_reads, artifacts


def _role_step(run: TeamworkRun, role_id: str):
    if run.retinue_plan is None:
        return None
    for item in run.retinue_plan.steps:
        if item.role_id == role_id:
            return item
    return None


def _assigned_model(run: TeamworkRun, step, model_tier: str) -> str:
    if step.model:
        return step.model
    if not run.retinue_plan.preset:
        return ""
    return load_retinue_preset(run.retinue_plan.preset).get(model_tier, "")


def _assigned_family(role_id: str, model_tier: str, assigned_model: str) -> str:
    if model_tier == "no_llm" or role_id == "hella":
        return "deterministic"
    if "/" in assigned_model:
        return assigned_model.split("/")[0]
    if assigned_model:
        return "native"
    return ""


def _role_assignment(run: TeamworkRun, step, role_id: str):
    operation = step.operation_binding
    if run.retinue_plan.schema_version.endswith(".v2") and operation is None:
        raise ValueError("RETINUE_OPERATION_BINDING_REQUIRED")
    if not run.retinue_plan.preset and not step.model:
        return operation, "", "", ""
    model_tier = step.default_tier
    assigned_model = _assigned_model(run, step, model_tier)
    assigned_family = _assigned_family(role_id, model_tier, assigned_model)
    return operation, model_tier, assigned_model, assigned_family


_INTAKE_TEXT = (
    "Inspect the original need, relevant existing owners and the declared constraints. "
    "Return a concise concrete contribution from this role's perspective and only "
    "actionable findings. Before a candidate exists, review the plan and prerequisites. "
    "Do not claim an artifact was built or a checker ran. "
)
_ROLE_TAIL = (
    " This is a mandatory role contribution, not proof of an independent agent. "
    "Use PFP for any model communication. Persona agreement cannot certify task correctness."
)
_BLIND_REVIEW_TEXT = (
    " Review the current candidate independently against the original need and intake. "
    "Other reviewers' contributions are withheld on purpose; report the defects you find yourself."
)
_OPEN_REVIEW_TEXT = (
    " Inspect prior role contributions, original intake findings and the current candidate; "
    "report unresolved defects after the build rather than repeating already repaired concerns."
)
_HELLA_TEXT = (
    "Hella: run the bound deterministic syntax/intake checker without any LLM. "
    "Return the actual command, exit status, output digest and checked artifact bindings. "
    "No tool availability or success may be inferred from the role name."
)
_ABADONNA_TEXT = " Review retention and stale outputs only; this role never authorizes deletion."
_MASTER_TEXT = (
    " Review existing mechanization evidence and a bounded formalization plan. "
    "Do not schedule new formal execution before a separately admitted PASS_TO_MASTER."
)


def _role_preamble(step, phase: str, instructions: str) -> str:
    return (
        f"{step.name}/{phase}: {step.role}. Cognitive perspective: {step.cognitive_operator}. "
        f"Governed acts: {', '.join(step.pipeline_acts)}. " + instructions + _ROLE_TAIL
    )


def _review_suffix(phase: str, blind: bool) -> str:
    if phase != "review":
        return ""
    if blind:
        return _BLIND_REVIEW_TEXT
    return _OPEN_REVIEW_TEXT


def _named_role_text(instructions: str, role_id: str) -> str:
    if role_id == "hella":
        return _HELLA_TEXT
    if role_id == "abadonna":
        return instructions + _ABADONNA_TEXT
    if role_id == "master":
        return instructions + _MASTER_TEXT
    return instructions


def _role_text(step, phase: str, stage: str, blind: bool, role_id: str, instructions: str) -> str:
    if stage in ("build", "review", "repair"):
        instructions = instructions.split(": ", 1)[-1]
    if phase == "intake":
        instructions = _INTAKE_TEXT
    return _named_role_text(_role_preamble(step, phase, instructions) + _review_suffix(phase, blind), role_id)


def _with_role(run: TeamworkRun, stage: str, role_id: str, phase: str, blind: bool, instructions: str):
    step = _role_step(run, role_id)
    if step is None:
        return None, "", "", "", instructions
    operation, tier, model, family = _role_assignment(run, step, role_id)
    return operation, tier, model, family, _role_text(step, phase, stage, blind, role_id, instructions)


_LEARN_CONSUME = (
    " Consume the host-read retained DDC program in this action. Bind its exact semantic root "
    "and canonical procedure digest in consumed_ddc_root and consumed_procedure_sha256. "
    "Retain the original candidate and all open findings. A partial run remains partial; "
    "the learning outcome never supplies acceptance of the original task."
)
_LEARN_BINDING = (
    " Copy consumed_ddc_root and consumed_procedure_sha256 exactly from "
    "ddc_program.learning_reply_binding in this action; these host-calculated values "
    "identify the readback. Do not substitute the roster plan digest or compute a new digest."
)
_LEARN_HOST = (
    " Use ddc_program.host_observation for captured accounting and stop facts through "
    "its observation_count only, before this learning reply. Task text and earlier role "
    "summaries are not observations of provider costs or dispatch status. KNOWN_COST "
    "does not support an unknown-cost halt; UNKNOWN_COST names captured provider "
    "attempts with unavailable costs. UNOBSERVED billing for IDE or native work is "
    "not provider UnknownCost and is not evidence of free usage. State an actual halt "
    "only from the observed stopped_status and stopped_reason; distinguish hypothetical "
    "policy advice. This context does not authorize dispatch, change an allowance, or "
    "settle future or missing provider costs."
)


def _context_program(v3_context):
    if not v3_context:
        return None
    return v3_context.get("ddc_program")


def _learn_instructions(run: TeamworkRun, stage: str, instructions: str, v3_context) -> str:
    if run.schema_version not in CURRENT_TEAMWORK_VERSIONS or stage != "learn":
        return instructions
    instructions += _LEARN_CONSUME
    program = _context_program(v3_context)
    if program is not None and program.learning_reply_binding is not None:
        instructions += _LEARN_BINDING
    if program is not None and program.host_observation is not None:
        instructions += _LEARN_HOST
    return instructions


def _latest_match(run: TeamworkRun, predicate):
    for item in reversed(run.observations):
        if predicate(item):
            return item
    return None


def _is_bezdomny_learn(item: TeamworkObservation) -> bool:
    if item.metadata.get("learning_stage") != "learn":
        return False
    if item.metadata.get("role_id") != "bezdomny":
        return False
    return not item.blocked


def _is_host_digestion(item: TeamworkObservation) -> bool:
    return item.metadata.get("role_id") == "host_digestion" and not item.blocked


def _model_dump_or_none(value):
    if value is None:
        return None
    return value.model_dump(mode="json")


def _host_observation_dump(program):
    if not program or not program.host_observation:
        return None
    return program.host_observation.model_dump(mode="json")


def _semantic_learning_context(run: TeamworkRun, v3_context, clarification_context) -> dict:
    learned = _latest_match(run, _is_bezdomny_learn)
    digested = _latest_match(run, _is_host_digestion)
    context = {
        "learning": _model_dump_or_none(learned),
        "digestion": _model_dump_or_none(digested),
        "host_observation": _host_observation_dump(_context_program(v3_context)),
    }
    if clarification_context is not None:
        context["clarification_context"] = clarification_context
    return context


_LEARNING_REVIEW_TEXT = (
    " Review the actual latest learned reply and digestion in learning_context, including "
    "lessons, observed stop/billing claims and their evidence. Distinguish current facts "
    "from hypothetical advice, old failures and future reuse requirements. Report concrete "
    "unsupported or contradictory claims even when the original artifact checker passed. "
    "Inspect every pending learning finding against this appended correction; return only "
    "remaining findings. A clean review is advisory evidence, not a semantic proof or "
    "authority to install guidance. Do not modify the original deliverable."
)
_LEARNING_CORRECTION_TEXT = (
    " Append a corrected learned reply addressing the pending learning-review findings. "
    "Preserve the original deliverable and prior raw reply; a prose error is not a request "
    "to rewrite the task artifact. Use the current native readback binding. State actual "
    "changed files only if a justified owning-file repair was applied; otherwise give a "
    "specific no_change_reason. Your reply will itself be reviewed before closure."
)


def _learning_phase_text(phase: str) -> str:
    if phase == "learning_review":
        return _LEARNING_REVIEW_TEXT
    return _LEARNING_CORRECTION_TEXT


def _clarification_from(v3_context):
    if not v3_context:
        return None
    return v3_context.get("clarification_context")


def _learning_bundle(run: TeamworkRun, phase: str, v3_context, instructions: str):
    clarification_context = _clarification_from(v3_context)
    if run.feedback_policy != "semantic_digestion_v2" or phase not in ("learning_review", "learning_correction"):
        return None, clarification_context, instructions
    context = _semantic_learning_context(run, v3_context, clarification_context)
    return context, clarification_context, instructions + _learning_phase_text(phase)


def _brief_operator(brief: TeamworkBrief, communication: str, stage: str) -> str:
    if communication != "pfp":
        return ""
    return {"build": brief.builder, "review": brief.reviewer, "repair": brief.repairer}.get(stage, "")


def _visible_brief(brief: TeamworkBrief) -> str:
    if brief.forge_preparation is not None:
        return brief.model_dump_json(exclude={"forge_preparation"})
    return brief.model_dump_json()


_CLARIFICATION_PERMIT = (
    " This task explicitly permits a strict QUERY_USER_MORE_INFO residual for genuinely missing "
    "declared inputs. Only the bound original checker can confirm it. Retain questions and "
    "advisory findings; do not invent premises or call a checked question mathematically solved."
)
_CLARIFICATION_CONTEXT = (
    " clarification_context is the checked current query disposition, still NOT_SOLVED. "
    "Missing external inputs are retained advisory obligations; learning review must report "
    "its real findings without asking mathematical repair to invent those inputs."
)


def _with_brief(run: TeamworkRun, instructions: str, communication: str, stage: str, clarification_context):
    if not run.brief:
        return instructions, ""
    operator = _brief_operator(run.brief, communication, stage)
    instructions += ("\nTask brief (guidance only; preferred workers do not replace the mandatory role, "
        "permissions or independent acceptance): " + _visible_brief(run.brief))
    if not run.brief.clarification_policy:
        return instructions, operator
    instructions += _CLARIFICATION_PERMIT
    if clarification_context is not None:
        instructions += _CLARIFICATION_CONTEXT
    return instructions, operator


def _pending_route(run: TeamworkRun, communication: str, stage: str, role_id: str):
    if communication != "pfp" or stage not in ("build", "review", "repair") or not run.observations:
        return None
    last = run.observations[-1]
    if last.metadata.get("role_id") != role_id:
        return None
    return _optional_route(last)


def _with_route(run: TeamworkRun, communication: str, stage: str, role_id: str, operator: str, instructions: str):
    route = _pending_route(run, communication, stage, role_id)
    if not route:
        return operator, None, instructions
    if route.operator:
        operator = route.operator
    instructions += ("\nOptional tool unavailable: " + route.tool + ". Use this declared alternative "
        "for the same required role: " + route.alternative + ". Retain all findings, permissions "
        "and required checks. Route guidance: " + route.model_dump_json())
    return operator, route, instructions


def _acceptance_chain(run: TeamworkRun):
    acceptance = effective_acceptance(run)
    predecessors = []
    previous = run.acceptance_check
    for point in run.continuations:
        if point.acceptance_successor is None or point.after_observations > len(run.observations):
            continue
        if previous is not None:
            predecessors.append(previous)
        previous = point.acceptance_successor
    return acceptance, predecessors


def _contribution_visible(item, producer, blind: bool, intake_ids: set[str]) -> bool:
    if not blind:
        return True
    if item is producer:
        return True
    return item.metadata["role_id"] in intake_ids


def _role_contributions(run: TeamworkRun, producer, blind: bool) -> tuple:
    intake_ids: set[str] = set()
    if blind:
        intake_ids = _intake_build_ids(run)
    rows = []
    for item in run.observations:
        if "role_id" not in item.metadata or item.blocked:
            continue
        if not _contribution_visible(item, producer, blind, intake_ids):
            continue
        rows.append({"role_id": item.metadata["role_id"], "worker": item.worker,
            "summary": item.summary, "findings": list(item.findings)})
    return tuple(rows)


def _current_run_id(run: TeamworkRun) -> str:
    if run.schema_version in CURRENT_TEAMWORK_VERSIONS:
        return run.run_id
    return ""


def _candidate_text(producer) -> str:
    if producer:
        return producer.content
    return ""


def _plan_sha(run: TeamworkRun) -> str:
    if run.retinue_plan:
        return run.retinue_plan.plan_sha256
    return ""


def _acceptance_fields(run: TeamworkRun, acceptance):
    if not acceptance:
        return run.checker_id, run.check_command, "", {}
    return acceptance.checker_id, acceptance.operation, acceptance.source_id, acceptance.check_source_paths


def _native_gate_batches(run: TeamworkRun) -> tuple:
    rows = []
    for item in run.observations:
        if "native_gate_receipt" in item.metadata:
            rows.append(item.metadata["native_gate_receipt"])
    return tuple(rows)


_HOST_CAPTURE_KEYS = ("process_observations", "process_capture", "checker_capture",
                      "kernel_observations", "kernel_capture", "resource_capture")


def _host_observation_row(item: TeamworkObservation) -> dict:
    row = {"check": item.check.model_dump(mode="json") if item.check else None,
           "stdout": item.metadata.get("stdout", ""), "stderr": item.metadata.get("stderr", "")}
    for name in _HOST_CAPTURE_KEYS:
        if name in item.metadata:
            row[name] = item.metadata[name]
    row["action_id"] = item.action_id
    return row


def _host_capture_present(item: TeamworkObservation) -> bool:
    if item.check is not None:
        return True
    for name in ("process_capture", "kernel_capture", "resource_capture"):
        if name in item.metadata:
            return True
    return False


def _host_execution(item: TeamworkObservation) -> bool:
    if not _host_capture_present(item):
        return False
    return item.metadata.get("execution_kind") == "host"


def _native_host_observations(run: TeamworkRun) -> tuple:
    rows = []
    for item in run.observations:
        if _host_execution(item):
            rows.append(_host_observation_row(item))
    return tuple(rows)


def _context_value(v3_context, name: str, default=None):
    if not v3_context:
        return default
    return v3_context.get(name, default)


def _assemble_action(run, stage, producer, wire, role_id, phase, communication, pack, v3_context,
                     acceptance, predecessors) -> TeamworkAction:
    checker_id, check_command, check_source_id, check_source_paths = _acceptance_fields(run, acceptance)
    return TeamworkAction(
        action_id=hashlib.sha256(wire.encode("utf-8")).hexdigest(), kind=stage,
        run_id=_current_run_id(run),
        objective=run.objective, instructions=pack["instructions"],
        operation_binding=pack["operation"],
        operation_required=pack["operation"] is not None,
        candidate=_candidate_text(producer), findings=pack["findings"],
        artifacts=pack["artifacts"], intelligence=pack["source"],
        initial_task_id=_task_identity(run),
        checker_id=checker_id, check_command=check_command,
        source_reads=tuple(pack["source_reads"]),
        role_id=role_id, phase=phase, communication=communication,
        workflow_version=run.schema_version, plan_sha256=_plan_sha(run),
        role_contributions=_role_contributions(run, producer, pack["blind"]),
        check_source_id=check_source_id, check_source_paths=check_source_paths,
        acceptance_predecessors=tuple(predecessors),
        ddc_program=_context_value(v3_context, "ddc_program"),
        stopped_reason=_context_value(v3_context, "stopped_reason", ""),
        stopped_status=_context_value(v3_context, "stopped_status", ""),
        evaluations_used=_context_value(v3_context, "evaluations_used", 0),
        evaluation_limit=run.max_evaluations,
        brief=run.brief, operator=pack["operator"], route=pack["route"],
        feedback_policy=run.feedback_policy, reply_retry_policy=run.reply_retry_policy,
        learning_context=pack["learning_context"], clarification_context=pack["clarification_context"],
        native_gate_check=run.native_gate_check,
        native_gate_batches=_native_gate_batches(run),
        native_host_observations=_native_host_observations(run),
        model_tier=pack["model_tier"], assigned_model=pack["assigned_model"],
        assigned_family=pack["assigned_family"],
    )


def _make_action(run: TeamworkRun, stage: str, producer: TeamworkObservation | None,
                 frontier: tuple[str, ...], descriptor: tuple[str, str, str],
                 *, v3_context: dict | None = None) -> TeamworkAction:
    role_id, phase, communication = descriptor
    wire, blind = _action_wire(run, producer, role_id, phase)
    findings, source, source_reads, artifacts = _collect_materials(run, producer, frontier)
    if blind:
        findings = ()  # A blind reviewer does not see the cohort's findings so far.
    instructions = _INSTRUCTIONS[stage]
    operation, model_tier, assigned_model, assigned_family, instructions = _with_role(
        run, stage, role_id, phase, blind, instructions)
    instructions = _learn_instructions(run, stage, instructions, v3_context)
    learning_context, clarification_context, instructions = _learning_bundle(
        run, phase, v3_context, instructions)
    instructions, operator = _with_brief(run, instructions, communication, stage, clarification_context)
    operator, route, instructions = _with_route(run, communication, stage, role_id, operator, instructions)
    acceptance, predecessors = _acceptance_chain(run)
    pack = {"instructions": instructions, "operation": operation, "model_tier": model_tier,
            "assigned_model": assigned_model, "assigned_family": assigned_family,
            "findings": findings, "source": source, "source_reads": source_reads,
            "artifacts": artifacts, "blind": blind, "operator": operator, "route": route,
            "learning_context": learning_context, "clarification_context": clarification_context}
    return _assemble_action(run, stage, producer, wire, role_id, phase, communication, pack,
                            v3_context, acceptance, predecessors)


def _require_pending_refusal(run: TeamworkRun) -> TeamworkAction:
    action = next_action(run)
    if action is None:
        raise ValueError("TERMINAL_RUN: required refusals cannot be routed around")
    return action


def _require_tool_failure_text(tool: str, reason: str) -> None:
    if not tool.strip() or not reason.strip():
        raise ValueError("TOOL_FAILURE_REQUIRED")


def _reject_illegal_alternative(action: TeamworkAction, optional: bool, alternative: str) -> None:
    if alternative and (not optional or action.communication != "pfp"
            or action.kind not in ("build", "review", "repair") or action.phase == "learning_review"):
        raise ValueError("OPTIONAL_ROUTE_REQUIRED: required checks and finish operations cannot be skipped")


def _optional_tool_route(tool: str, optional: bool, alternative: str, operator: str, scene: str,
                         skills: tuple[str, ...]):
    if optional and alternative:
        return OptionalToolRoute(tool=tool.strip(), alternative=alternative.strip(),
            operator=operator, scene=scene, skills=skills)
    return None


def _tool_failure_metadata(action: TeamworkAction, tool: str, optional: bool, route) -> dict:
    code = "REQUIRED_ACTION_UNAVAILABLE"
    if optional:
        code = "OPTIONAL_TOOL_UNAVAILABLE"
    metadata = {"failure_code": code, "role_id": action.role_id, "tool": tool,
        "host_tools_executed": False, "host_reported_tool_failure": True}
    if route:
        metadata["optional_route"] = route.model_dump(mode="json")
    return metadata


def tool_unavailable(
    run: TeamworkRun, *, tool: str, reason: str, optional: bool = False,
    alternative: str = "", operator: str = "", scene: str = "", skills: tuple[str, ...] = (),
    worker: str = "current IDE session",
) -> TeamworkRun:
    """Record an actual host tool failure; never substitute a required contribution."""
    action = _require_pending_refusal(run)
    _require_tool_failure_text(tool, reason)
    _reject_illegal_alternative(action, optional, alternative)
    route = _optional_tool_route(tool, optional, alternative, operator, scene, skills)
    metadata = _tool_failure_metadata(action, tool, optional, route)
    return observe(run, TeamworkObservation(action_id=action.action_id, worker=worker,
        summary=reason, blocked=True, metadata=metadata))


def _reject_legacy_observe(run: TeamworkRun) -> None:
    if run.schema_version not in CURRENT_TEAMWORK_VERSIONS:
        raise ValueError("LEGACY_WORKFLOW_READ_ONLY: historical states cannot start new role execution")
    if run.feedback_policy is None:
        raise ValueError("LEGACY_FEEDBACK_READ_ONLY: retain the historical run and start current governed work")


def _require_matching_action(run: TeamworkRun, result: TeamworkObservation) -> TeamworkAction:
    action = next_action(run)
    if action is None:
        raise ValueError("TERMINAL_RUN: no action is pending")
    if result.action_id != action.action_id:
        raise ValueError("ACTION_MISMATCH: result does not bind the pending task and candidate")
    return action


def _stamp_assigned_field(metadata: dict, present, key: str, value) -> None:
    if present and key not in metadata:
        metadata[key] = value


def _stamp_assignment(action: TeamworkAction, result: TeamworkObservation) -> None:
    _stamp_assigned_field(result.metadata, action.model_tier, "tier", action.model_tier)
    _stamp_assigned_field(result.metadata, action.assigned_model, "model", action.assigned_model)
    _stamp_assigned_field(result.metadata, action.assigned_family, "model_family", action.assigned_family)


def observe(run: TeamworkRun, result: TeamworkObservation) -> TeamworkRun:
    _reject_legacy_observe(run)
    action = _require_matching_action(run, result)
    if run.retinue_plan is not None:
        _validate_retinue_observation(action, result)
    result = _validate_action_result(run, action, result)
    _stamp_assignment(action, result)
    return run.model_copy(update={"observations": (*run.observations, result), "pending_prompt": None})


def _validate_review_digest(action: TeamworkAction, result: TeamworkObservation) -> None:
    if action.kind != "review" or result.blocked:
        return
    claimed_digest = result.metadata.get("candidate_digest")
    if claimed_digest is None:
        return
    active_digest = hashlib.sha256(action.candidate.encode("utf-8")).hexdigest()
    if claimed_digest != active_digest:
        raise ValueError(
            f"STALE_CANDIDATE_DIGEST: claim references {claimed_digest}, active is {active_digest}"
        )


def _route_context_changed(result: TeamworkObservation, action: TeamworkAction) -> bool:
    if result.intelligence is not None:
        return True
    if result.check is not None:
        return True
    if result.ddc_program is not None:
        return True
    return bool(result.artifacts and result.artifacts != action.artifacts)


def _validate_optional_route_context(action: TeamworkAction, result: TeamworkObservation) -> None:
    if _optional_route(result) is None:
        return
    if action.communication != "pfp":
        return
    if action.kind not in ("build", "review", "repair"):
        return
    if action.phase == "learning_review":
        raise ValueError("REQUIRED_REVIEW_UNAVAILABLE: learning review cannot be skipped")
    if _route_context_changed(result, action):
        raise ValueError("OPTIONAL_ROUTE_CONTEXT_CHANGED: a tool failure cannot rebind retained evidence")


def _native_should_stop(action: TeamworkAction, summary: dict) -> bool:
    if not summary["coverage_complete"]:
        return True
    return action.native_gate_check.policy == "require_pass" and not summary["all_pass"]


def _validate_native_receipt(action: TeamworkAction, result: TeamworkObservation, receipt) -> None:
    validate_native_gate_receipt(action, receipt)
    summary = native_gate_summary(receipt)
    should_stop = _native_should_stop(action, summary)
    if result.blocked != should_stop or result.metadata.get("native_gate_summary") != summary:
        raise ValueError("NATIVE_GATE_POLICY_MISMATCH")


def _validate_native_gate_action(run: TeamworkRun, action: TeamworkAction, result: TeamworkObservation) -> None:
    if run.schema_version != "omega.woland.teamwork.v4" or action.kind != "native_gates":
        return
    receipt = result.metadata.get("native_gate_receipt")
    if receipt is not None:
        _validate_native_receipt(action, result, receipt)
        return
    if not result.blocked:
        raise ValueError("NATIVE_GATE_RECEIPT_REQUIRED")


def _ddc_prompt_digest(objective: str) -> str:
    return hashlib.sha256(objective.encode("utf-8")).hexdigest()


def _ddc_premises_digest(premises) -> str:
    payload = json.dumps(premises, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def _ddc_binding_broken(run: TeamworkRun, program) -> bool:
    if program.binding.prompt_sha256 != _ddc_prompt_digest(run.objective):
        return True
    if program.binding.family_id != "woland-teamwork-" + run.schema_version.rsplit(".", 1)[1]:
        return True
    return program.binding.template_version != run.schema_version


def _ddc_readback_broken(run: TeamworkRun, action: TeamworkAction, result: TeamworkObservation, program) -> bool:
    if program is None:
        return True
    if result.metadata.get("execution_kind") != "host":
        return True
    if _ddc_binding_broken(run, program):
        return True
    if program.premises != ddc_task_premises(action):
        return True
    return program.binding.premises_sha256 != _ddc_premises_digest(program.premises)


def _run_intake_broken(action: TeamworkAction, program, source) -> bool:
    if source is None:
        return True
    if source.initial_task_id != action.initial_task_id:
        return True
    if source.parent_source_id is not None:
        return True
    if source.source_locator != program.run_path:
        return True
    return source.source_id != program.source_id


def _validate_stored_intake(run: TeamworkRun, action: TeamworkAction, program, result: TeamworkObservation) -> None:
    if not run.feedback_policy or action.kind != "ddc_store" or action.intelligence is not None:
        return
    if _run_intake_broken(action, program, result.intelligence):
        raise ValueError("RUN_INTAKE_REQUIRED: read the actual native retained context before learning")


def _validate_ddc_readback(run: TeamworkRun, action: TeamworkAction, result: TeamworkObservation) -> None:
    if action.kind not in ("ddc_store", "ddc_complete"):
        return
    program = result.ddc_program
    if _ddc_readback_broken(run, action, result, program):
        raise ValueError("DDC_READBACK_REQUIRED: retain the current task's sealed procedure")
    if result.findings:
        raise ValueError("DDC_READBACK_OPEN: storage cannot discharge task findings")
    _validate_stored_intake(run, action, program, result)


def _stopped_artifact_changed(action: TeamworkAction, result: TeamworkObservation) -> bool:
    for path, digest in action.artifacts.items():
        if result.artifacts.get(path, digest) != digest:
            return True
    return False


def _stopped_candidate_changed(action: TeamworkAction, result: TeamworkObservation) -> bool:
    if not action.stopped_status:
        return False
    return _stopped_artifact_changed(action, result)


def _learn_consumption_broken(action: TeamworkAction, result: TeamworkObservation) -> bool:
    if result.metadata.get("consumed_ddc_root") != action.ddc_program.binding.semantic_ddc_root:
        return True
    return result.metadata.get("consumed_procedure_sha256") != action.ddc_program.procedure_sha256


def _validate_learn_consumption(action: TeamworkAction, result: TeamworkObservation) -> None:
    if action.kind != "learn":
        return
    if action.ddc_program is None:
        raise ValueError("DDC_READBACK_REQUIRED: learning must consume the stored procedure")
    if _learn_consumption_broken(action, result):
        raise ValueError("DDC_CONSUMPTION_REQUIRED: bind the actual checked Bezdomny reply")
    if _stopped_candidate_changed(action, result):
        raise ValueError("STOPPED_CANDIDATE_CHANGED: preserve original stopped artifacts")


def _validate_host_intelligence_intake(run: TeamworkRun, action: TeamworkAction, result: TeamworkObservation) -> None:
    if run.feedback_policy and result.intelligence and action.kind not in ("ddc_store", "digest"):
        raise ValueError("INTELLIGENCE_HOST_INTAKE_REQUIRED: only native intake or digestion may bind a source")


def _validate_current_contracts(run: TeamworkRun, action: TeamworkAction, result: TeamworkObservation) -> None:
    if run.schema_version not in CURRENT_TEAMWORK_VERSIONS or result.blocked:
        return
    _validate_host_intelligence_intake(run, action, result)
    _validate_ddc_readback(run, action, result)
    _validate_learn_consumption(action, result)


def _learning_paths_apply(action: TeamworkAction, result: TeamworkObservation) -> bool:
    return action.kind == "learn" and bool(result.metadata.get("changed_paths"))


def _artifacts_rebound(action: TeamworkAction, result: TeamworkObservation) -> bool:
    for path, digest in action.artifacts.items():
        if result.artifacts.get(path) != digest:
            return True
    return False


def _require_retained_keys(action: TeamworkAction, result: TeamworkObservation) -> None:
    if not action.artifacts.keys() <= result.artifacts.keys():
        raise ValueError("APPLICATION_REQUIRED: retain all original and descendant artifacts")


def _validate_digest_bindings(action: TeamworkAction, result: TeamworkObservation) -> None:
    if action.kind == "digest" and result.findings:
        if _artifacts_rebound(action, result):
            raise ValueError("ARTIFACT_REBINDING: digestion must retain original output bindings")
        return
    if result.artifacts and result.artifacts != action.artifacts:
        raise ValueError("ARTIFACT_REBINDING: only application may change current output bindings")


def _validate_retinue_artifacts(run: TeamworkRun, action: TeamworkAction, result: TeamworkObservation) -> None:
    if run.retinue_plan is None or result.blocked:
        return
    if action.kind in ("build", "repair") or _learning_paths_apply(action, result):
        _require_retained_keys(action, result)
        return
    _validate_digest_bindings(action, result)


def _acceptance_identity_unbound(action: TeamworkAction, check) -> bool:
    if check.initial_task_id != action.initial_task_id:
        return True
    if check.source_id != action.check_source_id:
        return True
    if check.checker_id != action.checker_id:
        return True
    return check.command != action.check_command


def _acceptance_check_unbound(action: TeamworkAction, check) -> bool:
    if check is None:
        return True
    if _acceptance_identity_unbound(action, check):
        return True
    if check.artifacts != action.artifacts:
        return True
    return not check.artifacts


def _validate_acceptance_recheck(run: TeamworkRun, action: TeamworkAction, result: TeamworkObservation) -> None:
    if not run.acceptance_check or action.kind != "recheck" or result.blocked:
        return
    check = result.check
    if _acceptance_check_unbound(action, check):
        raise ValueError("CHECK_BINDING_MISMATCH: bind independent acceptance to the current candidate")
    if check.exit_status != 0 and not result.findings:
        raise ValueError("FAILED_CHECK: a failed independent judge cannot close work")


def _path_text_changed(paths) -> bool:
    for path in paths:
        if not isinstance(path, str) or not path.strip():
            return False
    return True


def _paths_changed(paths) -> bool:
    if not isinstance(paths, (list, tuple)) or not paths:
        return False
    return _path_text_changed(paths)


def _reason_present(reason) -> bool:
    return isinstance(reason, str) and bool(reason.strip())


def _require_learning_outcome(result: TeamworkObservation) -> None:
    paths = result.metadata.get("changed_paths", [])
    reason = result.metadata.get("no_change_reason", "")
    if not _paths_changed(paths) and not _reason_present(reason):
        raise ValueError("LEARNING_OUTCOME_REQUIRED: report changed paths or justified no-change")


def _stamp_learning_stage(result: TeamworkObservation, stage: str) -> TeamworkObservation:
    return result.model_copy(update={"metadata": {**result.metadata, "learning_stage": stage}})


def _validate_learning_outcome(run: TeamworkRun, action: TeamworkAction,
                               result: TeamworkObservation) -> TeamworkObservation:
    if action.kind != "learn" or result.blocked:
        return result
    if run.executor != "ide":
        if result.metadata.get("proposed_only") is not True:
            raise ValueError("PROPOSED_ONLY_REQUIRED: a text provider cannot install learning")
    elif not result.findings:
        _require_learning_outcome(result)
    return _stamp_learning_stage(result, "learn")


def _stamp_learning_review(action: TeamworkAction, result: TeamworkObservation) -> TeamworkObservation:
    if action.phase != "learning_review":
        return result
    return _stamp_learning_stage(result, "review")


def _bound_learning_applies(action: TeamworkAction, result: TeamworkObservation) -> bool:
    if action.kind != "learn":
        return False
    if result.metadata.get("changed_paths"):
        return True
    return bool(result.artifacts)


def _missing_learning_output(result: TeamworkObservation) -> bool:
    for path in result.metadata.get("changed_paths", []):
        if path not in result.artifacts:
            return True
    return False


def _require_bound_application(action: TeamworkAction, result: TeamworkObservation, applies: bool) -> None:
    if action.kind not in ("build", "repair") and not applies:
        return
    if not result.artifacts or not action.artifacts.keys() <= result.artifacts.keys():
        raise ValueError("APPLICATION_REQUIRED: retain all original and descendant artifacts")
    if applies and _missing_learning_output(result):
        raise ValueError("APPLICATION_REQUIRED: bind every learning output for recheck")


def _bound_source_id(action: TeamworkAction) -> str:
    if action.check_source_id:
        return action.check_source_id
    return action.intelligence.source_id


def _bound_recheck_identity(action: TeamworkAction, check) -> bool:
    if check.initial_task_id != action.initial_task_id:
        return True
    if check.source_id != _bound_source_id(action):
        return True
    if check.checker_id != action.checker_id:
        return True
    return check.command != action.check_command


def _bound_recheck_unbound(action: TeamworkAction, check) -> bool:
    if check is None:
        return True
    if _bound_recheck_identity(action, check):
        return True
    if check.artifacts != action.artifacts:
        return True
    return not check.artifacts


def _validate_bound_recheck(action: TeamworkAction, result: TeamworkObservation) -> None:
    if action.kind != "recheck":
        return
    check = result.check
    if _bound_recheck_unbound(action, check):
        raise ValueError("CHECK_BINDING_MISMATCH: recheck must bind the original task and current outputs")
    if check.exit_status != 0 and not result.findings:
        raise ValueError("FAILED_CHECK: nonzero outcome cannot close the task")


def _digestion_ancestry_broken(action: TeamworkAction, source) -> bool:
    if source is None:
        return True
    if source.initial_task_id != action.initial_task_id:
        return True
    return source.parent_source_id != action.intelligence.source_id


def _validate_bound_digest(action: TeamworkAction, result: TeamworkObservation) -> None:
    if action.kind != "digest":
        return
    source = result.intelligence
    if _digestion_ancestry_broken(action, source):
        raise ValueError("DIGESTION_ANCESTRY_MISMATCH: retain initial task and parent source")
    if source.coverage_gaps:
        raise ValueError("DIGESTION_COVERAGE_OPEN: unreadable/unsupported input cannot close")
    if result.findings != source.findings:
        raise ValueError("DIGESTION_FINDINGS_MISMATCH: preserve the actual extracted findings")


def _validate_bound_intelligence(action: TeamworkAction, result: TeamworkObservation) -> None:
    if not action.intelligence or result.blocked:
        return
    applies = _bound_learning_applies(action, result)
    _require_bound_application(action, result, applies)
    _validate_bound_recheck(action, result)
    _validate_bound_digest(action, result)


def _validate_action_result(run: TeamworkRun, action: TeamworkAction,
                            result: TeamworkObservation) -> TeamworkObservation:
    """Apply the same retained source/check/learning contracts during replay."""
    _validate_review_digest(action, result)
    _validate_optional_route_context(action, result)
    _validate_native_gate_action(run, action, result)
    _validate_current_contracts(run, action, result)
    _validate_retinue_artifacts(run, action, result)
    _validate_acceptance_recheck(run, action, result)
    result = _validate_learning_outcome(run, action, result)
    result = _stamp_learning_review(action, result)
    _validate_bound_intelligence(action, result)
    return result



from .run import (TeamworkRun, _require_acceptance_binding, _require_start_plan, _reject_unbound_explicit_checks, _require_checker_command, _teamwork_schema, _teamwork_run_id, _teamwork_objective, start_teamwork, _reject_legacy_resume, _reject_open_intake, _observation_coverage_open, _reject_open_sources, _reject_unstopped_resume, _require_continuation_allowance, resume_teamwork, _automatic_density_checkpoint, _density_checkpoint, _drive_executor_gate, _executor_failure, _drive_one, drive_teamwork, ref_parallel_blind_cohort_dispatch, _cohort_schedule, _cohort_first_action, _cohort_producer_match, _cohort_producer, _cohort_trace_producer, _cohort_step_closed, _collect_blind_actions, _run_cohort, _merge_cohort_seat, _merge_cohort, parallel_blind_cohort_dispatch, apply_preset_to_run, pack_run_bundle, verify_run_bundle, replay_run_bundle)
