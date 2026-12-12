"""Calibration campaign: one prompt, a direct reference model and Woland, under shared caps.

``init`` fixes the campaign's dollar and token caps and its price snapshot.
``reference`` sends the task once through the accounted PFP pilot turn.
``woland`` runs the full teamwork Retinue through the selected remote template.
``report`` prints totals and the exact answer comparison between arms.
Every arm is admitted only when its declared worst case fits the remaining caps.
Rated cost is a host estimate from the pinned snapshot, not a vendor bill.
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import time
from collections.abc import Sequence
from decimal import Decimal
from pathlib import Path

from ..use_cases.calibration_campaign import (
    ArmRecord,
    CampaignCaps,
    admit_arm,
    answers_match,
    totals,
)

PRICING = "pricing.json"
CAPS = "caps.json"
ARMS = "arms.jsonl"


def _caps(campaign: Path) -> tuple[CampaignCaps, dict]:
    data = json.loads((campaign / CAPS).read_text(encoding="utf-8"))
    return CampaignCaps(Decimal(data["max_cost_usd"]), data["max_tokens"]), data


def _records(campaign: Path) -> tuple[ArmRecord, ...]:
    """Latest record per label; earlier lines stay in the append-only file."""
    path = campaign / ARMS
    if not path.exists():
        return ()
    latest: dict[str, ArmRecord] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            record = ArmRecord.from_dict(json.loads(line))
            latest[record.label] = record
    return tuple(latest.values())


def _append(campaign: Path, record: ArmRecord, *, reconciles: bool = False) -> None:
    exists = any(existing.label == record.label for existing in _records(campaign))
    if exists != reconciles:
        raise ValueError(("ARM_LABEL_EXISTS: " if exists else "ARM_LABEL_UNKNOWN: ") + record.label)
    with (campaign / ARMS).open("a", encoding="utf-8", newline="\n") as handle:
        handle.write(json.dumps(record.to_dict(), sort_keys=True) + "\n")


def _rates(campaign: Path, model: str) -> tuple[Decimal, Decimal]:
    rows = json.loads((campaign / PRICING).read_text(encoding="utf-8"))["rows"]
    row = next((row for row in rows if row["id"] == model), None)
    if row is None:
        raise ValueError("MODEL_NOT_PRICED: " + model)
    return Decimal(row["pricing"]["prompt"]), Decimal(row["pricing"]["completion"])


def _task(task_dir: Path) -> tuple[str, Path]:
    prompt = (task_dir / "prompt.md").read_text(encoding="utf-8")
    checker = (task_dir / "check.py").resolve()
    if not checker.is_file():
        raise ValueError("TASK_CHECKER_MISSING")
    return prompt, checker


def _check(checker: Path, answer: Path) -> tuple[int, dict]:
    # --detail is for the campaign's own scoring only; Woland's check command gets pass/fail.
    done = subprocess.run([sys.executable, "-I", str(checker), "--detail", str(answer)], capture_output=True,
        text=True, check=False, timeout=120)
    try:
        verdict = json.loads(done.stdout)
    except json.JSONDecodeError:
        verdict = {"pass": False, "problems": ["checker output unreadable"], "stderr": done.stderr[-2000:]}
    return done.returncode, verdict


def _arm_dir(campaign: Path, label: str) -> Path:
    path = campaign / label
    if path.exists():
        raise ValueError("ARM_DIRECTORY_EXISTS: " + label)
    path.mkdir(parents=True)
    return path


def _admit(campaign: Path, caps: CampaignCaps, cost: Decimal, tokens: int) -> None:
    refusal = admit_arm(caps, _records(campaign), worst_case_cost_usd=cost, worst_case_tokens=tokens)
    if refusal is not None:
        spent = totals(_records(campaign))
        raise ValueError(f"{refusal}: spent ${spent.cost_usd} and {spent.tokens} tokens; "
                         f"worst case ${cost} and {tokens} tokens")


def command_init(parsed) -> dict:
    campaign = parsed.campaign
    campaign.mkdir(parents=True, exist_ok=False)
    snapshot = parsed.pricing_snapshot.read_bytes()
    (campaign / PRICING).write_bytes(snapshot)
    data = {"max_cost_usd": parsed.max_cost_usd, "max_tokens": parsed.max_tokens,
        "pricing_sha256": hashlib.sha256(snapshot).hexdigest(), "authority_effect": "None"}
    CampaignCaps(Decimal(data["max_cost_usd"]), data["max_tokens"])
    (campaign / CAPS).write_text(json.dumps(data, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    return data


def command_reference(parsed) -> dict:
    from omega_engine_pfp.infrastructure.pilot_matrix import (
        complete_pilot_turn,
        make_pilot_gateways,
    )
    from omega_engine_woland.domain.providers.types import (
        CandidateRequest,
        DecodingParamsV1,
        Provider,
    )

    campaign = parsed.campaign
    caps, _ = _caps(campaign)
    prompt, checker = _task(parsed.task)
    prompt_in, prompt_out = _rates(campaign, parsed.model)
    # The gateway reserves its own estimate; this campaign bound uses bytes as an upper token count.
    worst_tokens = len(prompt.encode("utf-8")) + 4096 + parsed.max_output_tokens
    _admit(campaign, caps, prompt_in * worst_tokens + prompt_out * parsed.max_output_tokens, worst_tokens)
    arm = _arm_dir(campaign, parsed.label)
    run_id = "calibration-" + parsed.label
    gateways = make_pilot_gateways([parsed.model], max_output_tokens=parsed.max_output_tokens,
        max_estimated_cost_microusd=parsed.ceiling_microusd, max_calls=1,
        accounting_path=arm / "provider.sqlite3", run_id=run_id,
        objective_sha256=hashlib.sha256(prompt.encode("utf-8")).hexdigest(),
        provider=Provider.ANTHROPIC, pricing_snapshot=json.loads((campaign / PRICING).read_text(encoding="utf-8")))
    request = CandidateRequest("Solve the task exactly. Put the complete file text in answer.", prompt,
        decoding=DecodingParamsV1(allow_fallbacks=False, effort=parsed.effort))
    started = time.monotonic()
    record = complete_pilot_turn(gateways[parsed.model], request, model=parsed.model,
        task_id=parsed.label, attempt_id=parsed.label + ":0", max_tokens=parsed.max_output_tokens,
        answer_schema={"type": "string", "minLength": 1}, provider=Provider.ANTHROPIC)
    wall = time.monotonic() - started
    (arm / "pilot_record.json").write_text(json.dumps(record, indent=1, sort_keys=True, default=str) + "\n",
        encoding="utf-8")
    answer_path = arm / "answer.json"
    exit_status, verdict = None, {"pass": False, "problems": ["no answer: " + str(record.get("error"))]}
    if record.get("ok"):
        answer_path.write_text(record["content"], encoding="utf-8")
        exit_status, verdict = _check(checker, answer_path)
    usage = record.get("usage") or {}
    rated = record.get("rated_cost_usd")
    arm_record = ArmRecord(label=parsed.label, kind="reference", model=parsed.model,
        input_tokens=usage.get("prompt_tokens") or 0, output_tokens=usage.get("completion_tokens") or 0,
        rated_cost_usd=Decimal(rated) if rated is not None else Decimal(0),
        unknown_cost_attempts=0 if rated is not None or not usage else 1, wall_seconds=round(wall, 3),
        provider_calls=1, checker_exit=exit_status, answer=verdict.get("answer"),
        notes={"effort": parsed.effort, "max_output_tokens": parsed.max_output_tokens,
               "error": record.get("error"), "problems": verdict.get("problems"),
               "task": parsed.task.name, "arm": parsed.arm or parsed.label})
    _append(campaign, arm_record)
    return arm_record.to_dict()


def command_reconcile(parsed) -> dict:
    """Re-rate a reference arm's retained wire with the pinned snapshot; never resend."""
    from omega_engine_pfp.infrastructure.estimated_gateway import (
        anthropic_price,
        rate_anthropic_usage,
    )

    campaign = parsed.campaign
    prior = {r.label: r for r in _records(campaign)}.get(parsed.label)
    if prior is None or prior.kind != "reference" or not prior.unknown_cost_attempts:
        raise ValueError("RECONCILE_REQUIRES_UNRATED_REFERENCE_ARM")
    arm = campaign / parsed.label
    record = json.loads((arm / "pilot_record.json").read_text(encoding="utf-8"))
    body = json.loads(record["raw_body"])
    if body.get("model") != prior.model:
        raise ValueError("RECONCILE_MODEL_MISMATCH")
    price = anthropic_price(json.loads((campaign / PRICING).read_text(encoding="utf-8")), prior.model)
    rated = Decimal(rate_anthropic_usage(body, price))
    checked = record.get("pfp") or {}
    exit_status, verdict = None, {"pass": False, "problems": ["retained reply failed the PFP check"]}
    if checked.get("schema_valid") and checked.get("failure_class") == "NONE" and type(checked.get("answer")) is str:
        answer_path = arm / "answer.json"
        if answer_path.exists():
            raise ValueError("RECONCILE_ANSWER_EXISTS")
        answer_path.write_text(checked["answer"], encoding="utf-8")
        exit_status, verdict = _check(_task(parsed.task)[1], answer_path)
    updated = ArmRecord(label=prior.label, kind=prior.kind, model=prior.model,
        input_tokens=body["usage"]["input_tokens"], output_tokens=body["usage"]["output_tokens"],
        rated_cost_usd=rated, unknown_cost_attempts=0, wall_seconds=prior.wall_seconds,
        provider_calls=prior.provider_calls, checker_exit=exit_status, answer=verdict.get("answer"),
        notes={**prior.notes, "reconciled": "re-rated retained wire; provider ledger left as recorded",
               "problems": verdict.get("problems")})
    _append(campaign, updated, reconciles=True)
    return updated.to_dict()


def _woland_usage(arm: Path) -> dict:
    """Spend from the run's provider ledger and retained wires, not from checkpointed state.

    A call that settles after the last state checkpoint is still in the ledger. Each attempt
    is read with its own retained wire. An unsettled attempt whose wire is an
    ``invalid_request_error`` envelope was rejected before generation and is recorded as an
    unbilled request error. An unsettled attempt with no retained reply stays charged at its
    ledger reservation and its reserved token bound, an upper bound on what it can cost.
    Anything else unsettled counts as unknown and blocks further arms.
    """
    import sqlite3

    ledger = arm / "state.budget.sqlite3"
    usage = {"calls": 0, "input_tokens": 0, "output_tokens": 0, "rated_cost_usd": Decimal(0),
             "unknown": 0, "request_errors": [], "charged_at_reservation": []}
    if not ledger.exists():
        return usage
    with sqlite3.connect(ledger) as db:
        row = db.execute("select * from provider_budget").fetchone()
    ledger_state = json.loads(row[1]) if row else {}
    attempts, claims = ledger_state.get("attempts", {}), ledger_state.get("action_claims", {})
    for key, entry in attempts.items():
        usage["calls"] += 1
        wire = _wire_body(arm, entry.get("wire_file") or (claims.get(key) or {}).get("wire_file"))
        counted = wire.get("usage") or {}
        usage["input_tokens"] += counted.get("input_tokens", counted.get("prompt_tokens", 0)) or 0
        usage["output_tokens"] += counted.get("output_tokens", counted.get("completion_tokens", 0)) or 0
        if entry.get("state") == "settled" and entry.get("rated_cost_usd") is not None:
            usage["rated_cost_usd"] += Decimal(entry["rated_cost_usd"])
        elif entry.get("state") == "settled" and entry.get("actual") is not None:
            usage["rated_cost_usd"] += Decimal(entry["actual"]) / Decimal(1_000_000)
        elif wire.get("type") == "error" and (wire.get("error") or {}).get("type") == "invalid_request_error":
            usage["request_errors"].append({"request_id": wire.get("request_id"),
                "message": wire["error"].get("message", "")[:300]})
        elif (type(entry.get("reserved")) is int and entry["reserved"] > 0
                and type(entry.get("input_token_estimate")) is int
                and type(entry.get("max_output_tokens")) is int):
            usage["rated_cost_usd"] += Decimal(entry["reserved"]) / Decimal(1_000_000)
            if not wire:
                usage["input_tokens"] += entry["input_token_estimate"]
                usage["output_tokens"] += entry["max_output_tokens"]
            usage["charged_at_reservation"].append({"attempt": key[:24], "state": entry.get("state"),
                "reserved_microusd": entry["reserved"]})
        else:
            usage["unknown"] += 1
    return usage


def _wire_body(arm: Path, name: object) -> dict:
    if type(name) is not str or "/" in name or "\\" in name:
        return {}
    try:
        body = json.loads((arm / "state.budget.sqlite3.replies" / name).read_bytes())
    except (OSError, json.JSONDecodeError, UnicodeDecodeError):
        return {}
    return body if isinstance(body, dict) else {}


def command_recover(parsed) -> dict:
    """Record, or re-derive, a Woland arm from its provider ledger and wires; never resends.

    An existing record may be re-derived only while it still counts unknown cost, so a
    settled arm is never rewritten. The earlier line stays in the append-only file.
    """
    campaign = parsed.campaign
    arm = campaign / parsed.label
    if not (arm / "state.json").exists() and not (arm / "state.budget.sqlite3").exists():
        raise ValueError("RECOVER_REQUIRES_RETAINED_ARM: " + parsed.label)
    prior = {r.label: r for r in _records(campaign)}.get(parsed.label)
    if prior is not None and not prior.unknown_cost_attempts:
        raise ValueError("RECOVER_REFUSES_SETTLED_ARM: " + parsed.label)
    usage = _woland_usage(arm)
    notes = {**(prior.notes if prior else {}), "stop": parsed.reason,
             "recovered_from": "provider ledger and retained wires",
             "request_errors": usage["request_errors"],
             "charged_at_reservation": usage["charged_at_reservation"]}
    record = ArmRecord(label=parsed.label, kind="woland", model=parsed.model,
        input_tokens=usage["input_tokens"], output_tokens=usage["output_tokens"],
        rated_cost_usd=usage["rated_cost_usd"], unknown_cost_attempts=usage["unknown"],
        wall_seconds=prior.wall_seconds if prior else 0.0, provider_calls=usage["calls"],
        checker_exit=prior.checker_exit if prior else None, answer=prior.answer if prior else None,
        notes=notes)
    _append(campaign, record, reconciles=prior is not None)
    return record.to_dict()


def command_woland(parsed) -> dict:
    from ..use_cases.teamwork import load_retinue_preset
    from ..use_cases.yardstick import compute_bundle_digest

    campaign = parsed.campaign
    caps, _ = _caps(campaign)
    prompt, checker = _task(parsed.task)
    preset = getattr(parsed, "preset", None)
    model = parsed.model or (load_retinue_preset(preset)["tier_frontier"] if preset else "")
    if not model:
        raise ValueError("WOLAND_MODEL_OR_PRESET_REQUIRED")
    worst_tokens = parsed.max_provider_calls * (parsed.input_tokens_per_call + parsed.max_output_tokens)
    _admit(campaign, caps, Decimal(parsed.ceiling_microusd) / Decimal(1_000_000), worst_tokens)
    arm = _arm_dir(campaign, parsed.label)
    state, answer = arm / "state.json", arm / "answer.json"
    argv = [sys.executable, "-m", "omega_engine_woland.entrypoints.cli", "teamwork", "run",
        "--executor", parsed.executor, "--objective", prompt, "--model", model,
        "--state", str(state), "--output", str(answer),
        "--max-output-tokens", str(parsed.max_output_tokens), "--max-repairs", str(parsed.max_repairs),
        "--max-estimated-cost-microusd", str(parsed.ceiling_microusd),
        "--max-provider-calls", str(parsed.max_provider_calls),
        "--response-profile", parsed.response_profile,
        "--density-dimension", str(parsed.density_dimension),
        "--forge-organization", parsed.forge_organization]
    if parsed.schedule:
        argv += ["--schedule", parsed.schedule]
    if preset:
        argv += ["--preset", preset]
    if parsed.executor == "anthropic":
        argv += ["--pricing-snapshot", str(campaign / PRICING)]
    if parsed.effort:
        argv += ["--effort", parsed.effort]
    if parsed.context_profile:
        argv += ["--context-profile", parsed.context_profile]
    if not parsed.learn_after_run:
        argv += ["--no-learn-after-run"]
    if getattr(parsed, "native_gate_scope", None):
        argv += ["--native-gate-scope", str(parsed.native_gate_scope)]
    argv += ["--checker-id", parsed.task.name + ".v1", "--checker-source", str(checker),
        "--check-command", sys.executable, "-I", str(checker), str(answer)]
    started = time.monotonic()
    done = subprocess.run(argv, capture_output=True, text=True, check=False, timeout=parsed.timeout)
    wall = time.monotonic() - started
    (arm / "cli_stdout.txt").write_text(done.stdout, encoding="utf-8")
    (arm / "cli_stderr.txt").write_text(done.stderr, encoding="utf-8")
    usage = _woland_usage(arm)
    exit_status, verdict = (_check(checker, answer) if answer.exists()
        else (None, {"pass": False, "problems": ["no answer file"]}))
    try:
        report = json.loads(done.stdout)
    except json.JSONDecodeError:
        report = {}
    bundle_digest = (compute_bundle_digest(preset,
        {"teamwork": "v4", "response_profile": parsed.response_profile}, [parsed.task.name + ".v1"])
        if preset else "")
    arm_record = ArmRecord(label=parsed.label, kind="woland", model=model,
        input_tokens=usage["input_tokens"], output_tokens=usage["output_tokens"],
        rated_cost_usd=usage["rated_cost_usd"], unknown_cost_attempts=usage["unknown"],
        wall_seconds=round(wall, 3), provider_calls=usage["calls"], checker_exit=exit_status,
        answer=verdict.get("answer"),
        notes={"executor": parsed.executor, "effort": parsed.effort, "max_output_tokens": parsed.max_output_tokens,
               "max_repairs": parsed.max_repairs, "response_profile": parsed.response_profile,
               "context_profile": parsed.context_profile, "density_dimension": parsed.density_dimension,
               "forge_organization": parsed.forge_organization, "learn_after_run": parsed.learn_after_run,
               "task": parsed.task.name, "arm": parsed.arm or parsed.label, "schedule": parsed.schedule,
               "preset": preset or "", "bundle_digest": bundle_digest,
               "coverage": report.get("retinue_coverage"),
               "cli_exit": done.returncode, "work_status": report.get("work_status"),
               "evidence_verdict": report.get("evidence_verdict"),
               "stop": (report.get("continuation") or {}).get("reason") or report.get("error"),
               "request_errors": usage["request_errors"],
               "charged_at_reservation": usage["charged_at_reservation"],
               "problems": verdict.get("problems")})
    _append(campaign, arm_record)
    return arm_record.to_dict()


def _trials(campaign: Path) -> tuple[list, list[str]]:
    from ..use_cases.yardstick import Trial

    trials, unlabelled = [], []
    for record in _records(campaign):
        task = record.notes.get("task")
        if not task:
            unlabelled.append(record.label)
            continue
        if record.checker_exit is None and record.tokens == 0:
            # Refused before any model saw the task (for example a budget milestone):
            # not a trial of the arm, so it is listed rather than counted as a failure.
            unlabelled.append(record.label)
            continue
        if record.unknown_cost_attempts:
            unlabelled.append(record.label)  # Unknown cost must not be priced as free.
            continue
        if record.checker_exit is None and record.notes.get("recovered_from"):
            # The harness was stopped (operator, memory reaper, disk) before the checker ran:
            # an infrastructure stop, not a model failure, so it is not a trial.
            unlabelled.append(record.label)
            continue
        coverage = record.notes.get("coverage") or {}
        ans = record.answer if isinstance(record.answer, dict) else {}
        trials.append(Trial(
            arm=record.notes.get("arm") or record.label,
            task=task,
            success=record.checker_exit == 0,
            cost_usd=record.rated_cost_usd,
            wall_seconds=Decimal(str(record.wall_seconds)),
            tokens=record.tokens,
            declared=int(coverage.get("declared", 0)),
            scheduled=int(coverage.get("scheduled", 0)),
            contributed=int(coverage.get("contributed", 0)),
            failures_reproduced=int(ans["detected"] if "detected" in ans else coverage.get("failures_reproduced", 0)),
            false_alarms=int(ans["false_alarms"] if "false_alarms" in ans else coverage.get("false_alarms", 0)),
            preset=str(record.notes.get("preset") or ""),
            bundle_digest=str(record.notes.get("bundle_digest") or ""),
        ))
    return trials, unlabelled


def command_yardstick(parsed) -> dict:
    """Success rate, cost and time per correct answer, and distance to a reference arm."""
    from ..use_cases.yardstick import distance_to_reference, pareto_frontier, summarize

    trials, unlabelled = _trials(parsed.campaign)
    if parsed.task:
        trials = [trial for trial in trials if trial.task in parsed.task]
    stats = summarize(trials)
    return {"arms": [stats[name].to_dict() for name in sorted(stats)],
        "distances": [distance_to_reference(trials, name, parsed.reference)
                      for name in sorted(stats) if parsed.reference and name != parsed.reference],
        "pareto_frontier": pareto_frontier(stats), "unlabelled_records": unlabelled,
        "note": "Success is the independent checker's verdict; rated cost is an estimate, not a bill.",
        "authority_effect": "None"}


def _refusal_code(exc: BaseException) -> str:
    text = str(exc).strip()
    head = text.split(":", 1)[0].strip()
    token = head.split()[0] if head else ""
    if token and " " not in token and token.replace("_", "").isalnum() and any(ch.isupper() for ch in token):
        return token
    return type(exc).__name__


_REPLAY_READ_CODES = frozenset({
    "OPERATION_SOURCE_CHANGED",
    "PFP_REPLAY_MISMATCH",
    "HELLA_CHECK_REQUIRED",
    "HOST_CHECK_REQUIRED",
    "PFP_PREPARED_PROMPT_MISMATCH",
    "PFP_RAW_REPLY_REQUIRED",
    "PFP_ATTEMPT_INVALID",
})


def _error_code(exc: BaseException) -> str:
    return str(exc).split(":", 1)[0].strip()


def _dispositions(run) -> dict:
    """Replay dispositions. A saved byte mismatch keeps the stored observation.

    The current adapter can refuse a saved run (``OPERATION_SOURCE_CHANGED``,
    ``PFP_REPLAY_MISMATCH``, and the other codes in ``_REPLAY_READ_CODES``).
    The second read still walks that run: the observation stays the stored
    record, and the reconstructed action supplies communication, role and
    candidate. Any other refusal is raised for ``refused_runs``.
    """
    from ..use_cases.teamwork_reports import finding_dispositions

    try:
        return finding_dispositions(run)
    except ValueError as exc:
        if _error_code(exc) not in _REPLAY_READ_CODES:
            raise
    import omega_engine_woland.use_cases.teamwork_pfp as pfp

    real = pfp.validate_teamwork_observation

    def read_stored(action, observation):
        try:
            return real(action, observation)
        except ValueError as exc:
            if _error_code(exc) not in _REPLAY_READ_CODES:
                raise
            return None

    pfp.validate_teamwork_observation = read_stored
    try:
        return finding_dispositions(run)
    finally:
        pfp.validate_teamwork_observation = real


def _marginal_wire(run) -> dict:
    """One leave-one-out run from replayed dispositions.

    Probes are an empty tuple on purpose: these saved runs carry no recorded host
    probe (D-ar009-2). When probes are recorded, this builder reads them. The
    invocation digest is required by ``ProbeBinding`` and is not read while no
    probe is passed. Planted faults are not matched (D-wo_009-3).
    """
    from ..use_cases.teamwork.finding import SCOPE_ADAPTER, ProbeBinding, adjudicate

    dispositions = _dispositions(run)
    grouped: dict[tuple, dict] = {}
    for entry in dispositions.get("entries", []):
        scope = SCOPE_ADAPTER.validate_python(entry["scope"])
        binding = ProbeBinding(
            artifact_digest=entry["candidate_sha256"],
            invocation_digest=entry["candidate_sha256"],
        )
        adjudication = adjudicate(entry["role_id"], scope, (), binding)
        key = (entry["role_id"], entry["communication"], entry["worker"], entry.get("model") or "")
        bucket = grouped.get(key)
        if bucket is None:
            bucket = {"role_id": entry["role_id"], "communication": entry["communication"],
                      "worker": entry["worker"], "model": entry.get("model") or "", "findings": []}
            grouped[key] = bucket
        bucket["findings"].append({
            "claim_sha256": entry["claim_sha256"], "scope": entry["scope"],
            "candidate_sha256": entry["candidate_sha256"],
            "adjudication": {"status": adjudication.status},
        })
    return {"run_id": run.run_id, "contributions": list(grouped.values())}


def _leave_one_out_report(parsed) -> dict:
    """Feed saved runs to the exact leave-one-out. A replay failure is listed, not skipped."""
    from pydantic import ValidationError

    from ..use_cases.teamwork import TeamworkRun
    from ..use_cases.yardstick import seat_marginal

    used, refused, wires = [], [], []
    records_with_state = 0
    for record in _records(parsed.campaign):
        state_path = parsed.campaign / record.label / "state.json"
        if record.kind != "woland" or not state_path.exists():
            continue
        records_with_state += 1
        try:
            run = TeamworkRun.model_validate_json(state_path.read_bytes())
            wires.append(_marginal_wire(run))
        except (ValueError, OSError, KeyError, ValidationError) as exc:
            refused.append({"label": record.label, "code": _refusal_code(exc)})
            continue
        used.append(record.label)
    marginal = seat_marginal(wires, min_settled_runs=parsed.min_settled_runs)
    return {"runs": used, "refused_runs": refused, "woland_records_with_state": records_with_state,
            "leave_one_out": marginal, "authority_effect": "None",
            "note": "INSUFFICIENT_EVIDENCE means not measured, not no value."}


def command_seat_value(parsed) -> dict:
    """Zero-cost per-seat credit from recorded Woland runs in the campaign."""
    if parsed.leave_one_out:
        return _leave_one_out_report(parsed)
    from ..use_cases.yardstick import SeatContribution, seat_value

    runs, used = [], []
    for record in _records(parsed.campaign):
        state_path = parsed.campaign / record.label / "state.json"
        if record.kind != "woland" or not state_path.exists():
            continue
        if parsed.only_completed and record.notes.get("work_status") != "completed":
            continue
        state = json.loads(state_path.read_text(encoding="utf-8"))
        contributions = []
        for item in state.get("observations", []):
            metadata = item.get("metadata") or {}
            if metadata.get("execution_kind") != "pfp" or item.get("blocked"):
                continue
            cost = metadata.get("rated_cost_usd") or metadata.get("cost_usd") or 0
            contributions.append(SeatContribution(role_id=str(metadata.get("role_id")),
                phase=str(metadata.get("phase") or ""), findings=tuple(item.get("findings") or ()),
                cost_usd=Decimal(str(cost)),
                tier=str(metadata.get("tier") or ""),
                model=str(metadata.get("model") or ""),
                model_family=str(metadata.get("model_family") or "")))
        runs.append(contributions)
        used.append(record.label)
    return {"runs": used, "seats": seat_value(runs), "authority_effect": "None",
            "note": "Unique findings bound a seat's marginal value from above; a finding may be wrong."}


def command_annotate(parsed) -> dict:
    """Label an existing arm with its task and arm name; appends, never rewrites."""
    prior = {r.label: r for r in _records(parsed.campaign)}.get(parsed.label)
    if prior is None:
        raise ValueError("ARM_LABEL_UNKNOWN: " + parsed.label)
    notes = {**prior.notes, "task": parsed.task, "arm": parsed.arm or prior.notes.get("arm") or prior.label}
    updated = ArmRecord(**{**prior.__dict__, "notes": notes})
    _append(parsed.campaign, updated, reconciles=True)
    return updated.to_dict()


def command_report(parsed) -> dict:
    caps, data = _caps(parsed.campaign)
    records = _records(parsed.campaign)
    spent = totals(records)
    by_label = {r.label: r for r in records}
    comparisons = []
    for pair in parsed.compare or []:
        left, right = pair.split(",", 1)
        comparisons.append({"left": left, "right": right,
            **answers_match(by_label[left].answer, by_label[right].answer, tuple(parsed.keys))})
    return {"caps": data, "spent_rated_usd": format(spent.cost_usd, "f"), "spent_tokens": spent.tokens,
        "unknown_cost_attempts": spent.unknown_cost_attempts,
        "remaining_usd": format(caps.max_cost_usd - spent.cost_usd, "f"),
        "remaining_tokens": caps.max_tokens - spent.tokens,
        "arms": [{key: r.to_dict()[key] for key in ("label", "kind", "model", "input_tokens", "output_tokens",
            "rated_cost_usd", "wall_seconds", "provider_calls", "checker_exit")} | {"notes": r.notes}
            for r in records], "comparisons": comparisons, "authority_effect": "None"}


def main(args: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    init = commands.add_parser("init")
    init.add_argument("--campaign", type=Path, required=True)
    init.add_argument("--max-cost-usd", required=True)
    init.add_argument("--max-tokens", type=int, required=True)
    init.add_argument("--pricing-snapshot", type=Path, required=True)
    for name in ("reference", "woland"):
        arm = commands.add_parser(name)
        arm.add_argument("--campaign", type=Path, required=True)
        arm.add_argument("--task", type=Path, required=True)
        arm.add_argument("--label", required=True)
        arm.add_argument("--model", required=(name == "reference"))
        arm.add_argument("--effort", choices=("low", "medium", "high", "xhigh", "max"))
        arm.add_argument("--max-output-tokens", type=int, default=3000)
        arm.add_argument("--ceiling-microusd", type=int, default=200_000)
        arm.add_argument("--arm", help="Arm name that groups repeated trials (default: the label)")
    woland = commands.choices["woland"]
    woland.add_argument("--executor", choices=("anthropic", "openrouter"), default="anthropic")
    woland.add_argument("--max-repairs", type=int, choices=range(4), default=1)
    woland.add_argument("--max-provider-calls", type=int, default=42)
    woland.add_argument("--input-tokens-per-call", type=int, default=12_000)
    woland.add_argument("--response-profile", choices=("legacy-v1", "compact-v1", "compact-v2"), default="legacy-v1")
    woland.add_argument("--context-profile", choices=("legacy-v1", "bounded-v1"))
    woland.add_argument("--density-dimension", type=int, default=128)
    woland.add_argument("--forge-organization", choices=("on", "off"), default="on")
    woland.add_argument("--schedule", help="Declared Retinue schedule (default: the full Retinue)")
    woland.add_argument("--preset", choices=("all-anthropic", "cross-family", "cheap-falsifiers"),
                        help="Declared Retinue model-tier preset (F4)")
    woland.add_argument("--native-gate-scope", type=Path,
                        help="Host-selected JSON map of all six native checkpoints to required gate IDs")
    woland.add_argument("--learn-after-run", action=argparse.BooleanOptionalAction, default=True)
    woland.add_argument("--timeout", type=int, default=3600)
    recover = commands.add_parser("recover")
    recover.add_argument("--campaign", type=Path, required=True)
    recover.add_argument("--label", required=True)
    recover.add_argument("--model", required=True)
    recover.add_argument("--reason", required=True)
    reconcile = commands.add_parser("reconcile")
    reconcile.add_argument("--campaign", type=Path, required=True)
    reconcile.add_argument("--task", type=Path, required=True)
    reconcile.add_argument("--label", required=True)
    yardstick = commands.add_parser("yardstick")
    yardstick.add_argument("--campaign", type=Path, required=True)
    yardstick.add_argument("--reference", help="Arm name every other arm is compared with")
    yardstick.add_argument("--task", action="append", help="Restrict to these task names")
    seats = commands.add_parser("seat-value")
    seats.add_argument("--campaign", type=Path, required=True)
    seats.add_argument("--only-completed", action="store_true")
    seats.add_argument("--leave-one-out", action="store_true")
    seats.add_argument("--min-settled-runs", type=int)
    annotate = commands.add_parser("annotate")
    annotate.add_argument("--campaign", type=Path, required=True)
    annotate.add_argument("--label", required=True)
    annotate.add_argument("--task", required=True)
    annotate.add_argument("--arm")
    report = commands.add_parser("report")
    report.add_argument("--campaign", type=Path, required=True)
    report.add_argument("--compare", action="append", help="left,right arm labels")
    report.add_argument("--keys", nargs="*", default=[])
    parsed = parser.parse_args(args)
    if parsed.command == "seat-value" and parsed.leave_one_out and parsed.min_settled_runs is None:
        parser.error("--min-settled-runs is required with --leave-one-out")
    try:
        handler = {"init": command_init, "reference": command_reference, "woland": command_woland,
                   "reconcile": command_reconcile, "recover": command_recover,
                   "yardstick": command_yardstick, "seat-value": command_seat_value,
                   "annotate": command_annotate,
                   "report": command_report}[parsed.command]
        print(json.dumps(handler(parsed), indent=1, sort_keys=True, default=str))
        return 0
    except (ValueError, OSError, KeyError) as exc:
        print(json.dumps({"status": "REFUSED", "error": f"{type(exc).__name__}: {exc}", "authority_effect": "None"}))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
