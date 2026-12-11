"""Freeze and execute a bounded matched study through existing PFP owners.

The paid runner reads PUBLIC tasks only. Private truth is loaded by the separate
offline scorer. Source/pricing/task bindings are checked before dispatch. Every
financial scope is preallocated; no automatic transport retry or fresh allowance.
AuthorityEffect: None.
"""

import base64
from concurrent.futures import ThreadPoolExecutor, as_completed
from copy import deepcopy
from datetime import datetime, timezone
import importlib.metadata
import json
from pathlib import Path
import random
import re
import sqlite3
import subprocess
import sys
import threading
import time

from omega_engine_pfp.ffi import RustSymbolGameHost
from omega_engine_pfp.infrastructure.adapters.pfp_campaign import canonical, digest, write_new
from omega_engine_pfp.infrastructure.adapters.finite_cochain_study import FiniteCochainStudyPort
from omega_engine_pfp.infrastructure.estimated_gateway import create_accounted_anthropic_gateway, anthropic_price
from omega_engine_pfp.infrastructure.finite_cochain_protocol import FiniteCochainProtocolJudge, residuals
from omega_engine_pfp.infrastructure.finite_cochain_study_config import study as study_config, task_counts
from omega_engine_pfp.infrastructure.finite_cochain_study_prompts import ROOT, participant_turn
from omega_engine_pfp.infrastructure.finite_cochain_study_tasks import (
    generate, generate_composed, pilots, validate_oracle_case, independent_answer_check,
)
from omega_engine_pfp.use_cases.finite_qm_workflow import RunFiniteQmWorkflowUseCase
from omega_engine_pfp.use_cases.finite_cochain_study import RunPlainCheckerAgentUseCase, RunFiniteQmAblationUseCase

MODEL = "claude-haiku-5-5"
ARMS = ("A", "B", "Bminus")
MAX_TOKENS = 3000
POLICIES = dict(A=RunPlainCheckerAgentUseCase, B=RunFiniteQmWorkflowUseCase, Bminus=RunFiniteQmAblationUseCase)


def save_pair(root, mirror, name, body):
    if not isinstance(body, bytes):
        body = canonical(body)
    relative = Path(name)
    if relative.is_absolute() or ".." in relative.parts or ":" in name or "\\" in name:
        raise ValueError("UNSAFE_ARTIFACT_NAME")
    for directory in (Path(root), Path(mirror)):
        destination = directory/relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        write_new(destination, body)


def pricing_snapshot():
    content = dict(source_url="https://platform.claude.com/docs/en/about-claude/pricing",
        observed_at_utc=datetime.now(timezone.utc).isoformat(),
        rows=[dict(id=MODEL, pricing=dict(prompt="0.0000001", completion="0.0000005"))])
    encoded = json.dumps(content, sort_keys=True, ensure_ascii=True, separators=(",", ":"), allow_nan=False).encode()
    return content | dict(catalog_sha256=digest(encoded))


def source_snapshot(protocol_document="omega_engine_pfp/documentation/finite_cochain_v8_protocol.md"):
    paths = set()
    for name, module in tuple(sys.modules.items()):
        origin = getattr(module, "__file__", None)
        if not origin:
            continue
        path = Path(origin).resolve()
        if path.is_relative_to(ROOT) and path.suffix == ".py":
            paths.add(path.relative_to(ROOT).as_posix())
        elif name.startswith("omega_engine") and path.suffix == ".py":
            raise ValueError("AMBIENT_REPOSITORY_MODULE:" + name)
    paths.update({
        "omega_engine_pfp/infrastructure/finite_cochain_study_evidence.py",
        protocol_document,
        "omega_engine_applications/prompt_workbench_bench/score.py",
        "omega_engine_pfp/infrastructure/yaml/prompts/finite_qm_operad_catalog.json",
        "omega_engine_pfp/infrastructure/yaml/prompts/finite_qm/mode.yaml",
        "omega_engine_pfp/infrastructure/yaml/prompts/finite_qm/workflow.yaml",
        "omega_engine_pfp/infrastructure/yaml/prompts/finite_qm/prompt_template.yaml",
        "omega_engine/crates_rs/omega_symbol_game_runtime/src/cochain.rs",
    })
    return {path: base64.b64encode((ROOT/path).read_bytes()).decode("ascii") for path in sorted(paths)}


def freeze(root, mirror, binary, *, supersedes=None, supersedes_mirror=None, version="v8"):
    config = study_config(version)
    if version != "v8":
        return freeze_composed(root, mirror, binary, config)
    root, mirror, binary = Path(root).resolve(), Path(mirror).resolve(), Path(binary).resolve()
    if root == mirror or root.is_relative_to(ROOT) or mirror.is_relative_to(ROOT):
        raise ValueError("TWO_EXTERNAL_ARTIFACT_ROOTS_REQUIRED")
    for directory in (root, mirror):
        directory.mkdir(parents=True, exist_ok=False)
    host, native = RustSymbolGameHost(binary), None
    native = FiniteCochainProtocolJudge(host)
    cases, pilot_cases = generate(), pilots()
    controls = []
    for case in cases + pilot_cases:
        validate_oracle_case(case)
        if not independent_answer_check(case, case["private_oracle"]["reference_answer"]):
            raise ValueError("INDEPENDENT_CONTROL_REJECTED")
        result = native.check(case["public_task"], case["private_oracle"]["reference_answer"])
        if not result["accepted"]:
            raise ValueError("REFERENCE_CONTROL_REJECTED")
        controls.append(dict(task_id=case["public_task"]["task_id"], capture_origin="NO_LLM_REFERENCE_CONTROL", **result))
        for arm in ARMS:
            turn = participant_turn(case["public_task"], arm, 1)
            if len(turn.prompt.system.encode()) + len(turn.prompt.user.encode()) > 60000:
                raise ValueError("PUBLIC_PROMPT_BOUND")
    # Includes transport dependencies without sending or resolving a key.
    import omega_engine_woland.infrastructure.providers.http
    snapshot = source_snapshot()
    contents = {
        "public_tasks.jsonl": b"".join(canonical(c["public_task"]) for c in cases),
        "private_oracle.jsonl": b"".join(canonical(c) for c in cases),
        "pilot_public.jsonl": b"".join(canonical(c["public_task"]) for c in pilot_cases[:3]),
        "pilot_private.jsonl": b"".join(canonical(c) for c in pilot_cases[:3]),
        "controls.json": canonical(controls),
        "source.base64.json": canonical(snapshot),
        "pricing.json": canonical(pricing_snapshot()),
        "bin/omega_symbol_game.exe": binary.read_bytes(),
    }
    # Pilot explicitly covers complete, harmless missing, and ambiguous data.
    selected = [pilot_cases[0], pilot_cases[3], pilot_cases[4]]
    contents["pilot_public.jsonl"] = b"".join(canonical(c["public_task"]) for c in selected)
    contents["pilot_private.jsonl"] = b"".join(canonical(c) for c in selected)
    schedule = []
    rng = random.Random(2026110910)
    for index, case in enumerate(cases):
        arms = list(ARMS)
        rng.shuffle(arms)
        schedule.append(dict(task_id=case["public_task"]["task_id"], shard=index//5, arms=arms))
    contents["schedule.json"] = canonical(schedule)
    versions = {}
    for name in ("jsonschema", "PyYAML", "pydantic", "numpy", "scipy", "sympy"):
        try: versions[name] = importlib.metadata.version(name)
        except importlib.metadata.PackageNotFoundError: pass
    manifest = dict(schema_id="omega.finite-cochain-study.freeze.v1", study_id="finite-cochain-v8-anthropic",
        model=MODEL, provider="anthropic", max_output_tokens=3000, max_calls_per_arm_task=4,
        max_native_certificate_queries_per_arm_task=12, max_prompt_bytes=60000,
        main_tasks=80, determined=60, underdetermined=20, determined_with_missing_data=10,
        task_seed=2026110908, pilot_seed=2026110909, samples_per_arm_task=1,
        decoding=dict(thinking="disabled", temperature=None, top_p=None, provider_fallback=False),
        budget=dict(total_cap_microusd=5000000, prior_thread_reserve_microusd=2000000,
            pilot_scope_limits_microusd=[50000,50000], main_scope_limits_microusd=[175000]*16,
            new_max_allowances_microusd=2900000, headroom_microusd=100000,
            note="Reserve $2 for prior known work and unrecovered/app usage; this is not a claim that $2 was billed. Canonical rated accounting is an estimate, distinct from an Anthropic invoice."),
        source_commit=subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        source_sha256={name:digest(base64.b64decode(body)) for name,body in snapshot.items()},
        files={name:digest(body) for name,body in contents.items()},
        runtime=dict(python=sys.version.split()[0], dependencies=versions, platform="Windows native replay"),
        checker_scope="Exact rational values on supplied finite cactus complexes; no general QM derivation.",
        primary="Final protocol HOST_ACCEPTED and independent oracle-correct on 60 determined targets; B challenge residuals are not final acceptance.",
        refusal_metric="Final protocol TYPED_REFUSAL with independent ambiguity label on 20 targets.",
        over_refusal="Final submitted derivation status UNKNOWN on determined targets, including rejected proposals; accepted over-refusals also reported.",
        win_rule=dict(primary_gain_tasks=6, no_additional_false_accepts=True,
            alternative_exact_accuracy_tie=True, alternative_refusal_gain_tasks=5,
            alternative_over_refusal_increase_at_most=3, p_value_role="Exact paired McNemar reported descriptively; no extra significance threshold added to the supplied decision rule."),
        ablation="Same mathematical checker and grammar; terminal refusal/challenge disabled. Three candidate attempts, four-call ceiling; valid mathematical refusals retained but not admitted as this arm's terminal.",
        plain_agent_tool="Explicit CHECK/FINAL application tool protocol; real check_certificate invocation with same predicates/codes/guidance; not a native Anthropic server tool.",
        challenge="Replay exact accepted control and single-coordinate mathematical decoy, or a genuine contradictory certificate. Equivalent valid witnesses do not refute a result. Contradictory checker acceptances stop the study.",
        stop_on=["unknown billing", "provider identity drift", "ambiguous transport", "source/task drift", "checker contradiction", "exhausted allocated scope"],
        authority_effect="None")
    if supersedes is not None:
        previous,previous_sha=verify_freeze(supersedes,supersedes_mirror,check_sources=False)
        previous_root=Path(supersedes)
        previous_summary=json.loads((previous_root/"pilot-0/phase_summary.json").read_bytes())
        if (previous_summary["status"]!="NOT_ADMITTED" or previous_summary["unreconciled_actions"]!=0
                or (previous_root/"main").exists() or (previous_root/"pilot-1").exists()
                or previous["budget"].get("superseded_pilot_reserve_microusd",0)):
            raise ValueError("ONLY_ONE_FAILED_FIRST_PILOT_MAY_BE_SUPERSEDED")
        manifest["supersedes"]=dict(root=str(previous_root),manifest_sha256=previous_sha,
            pilot_rated_microusd=previous_summary["rated_microusd"],reason="Identical provider JSON grammar across arms and explicit host CHECK transport; no main outcomes observed.")
        manifest["budget"].update(pilot_scope_limits_microusd=[0,50000],
            superseded_pilot_reserve_microusd=50000,new_max_allowances_microusd=2850000)
        manifest["decoding"]["structured_output"]="Same provider grammar for all arms; strict host schema unchanged."
    assert manifest["budget"]["prior_thread_reserve_microusd"] + manifest["budget"].get("superseded_pilot_reserve_microusd",0) + sum(manifest["budget"]["pilot_scope_limits_microusd"]) + sum(manifest["budget"]["main_scope_limits_microusd"]) <= 5000000
    for name, body in contents.items(): save_pair(root, mirror, name, body)
    body = canonical(manifest)
    save_pair(root, mirror, "manifest.json", body)
    save_pair(root, mirror, "manifest.sha256", (digest(body)+"\n").encode())
    return manifest


def freeze_composed(root, mirror, binary, config):
    """Freeze a later study version: fresh disjoint draw, calibration phase, v9 arena.

    The G1-G5 predicates, oracle, public-only assembly and arms are v8's. Only
    the parameters in finite_cochain_study_config change, and every one of them
    is written into the manifest before any provider call.
    """
    root, mirror, binary = Path(root).resolve(), Path(mirror).resolve(), Path(binary).resolve()
    if root == mirror or root.is_relative_to(ROOT) or mirror.is_relative_to(ROOT):
        raise ValueError("TWO_EXTERNAL_ARTIFACT_ROOTS_REQUIRED")
    for directory in (root, mirror):
        directory.mkdir(parents=True, exist_ok=False)
    judge = FiniteCochainProtocolJudge(RustSymbolGameHost(binary))
    cases = generate_composed(config["task_seed"], config["composition"], config["task_prefix"])
    calibration = generate_composed(config["pilot_seed"], config["calibration_composition"], config["task_prefix"])
    earlier = {c["public_task"]["task_id"] for c in generate() + pilots()}
    identities = [c["public_task"]["task_id"] for c in cases + calibration]
    if len(set(identities)) != len(identities) or set(identities) & earlier:
        raise ValueError("TASKS_NOT_FRESH_AND_DISJOINT")
    controls = []
    for case in cases + calibration:
        validate_oracle_case(case)
        reference = case["private_oracle"]["reference_answer"]
        if not independent_answer_check(case, reference):
            raise ValueError("INDEPENDENT_CONTROL_REJECTED")
        result = judge.check(case["public_task"], reference)
        if not result["accepted"]:
            raise ValueError("REFERENCE_CONTROL_REJECTED")
        if residuals(case["public_task"], reference):
            raise ValueError("RESIDUALS_ON_REFERENCE_CONTROL")
        controls.append(dict(task_id=case["public_task"]["task_id"], capture_origin="NO_LLM_REFERENCE_CONTROL", **result))
        for arm in ARMS:
            turn = participant_turn(case["public_task"], arm, 1, feedback=config["feedback"])
            if len(turn.prompt.system.encode()) + len(turn.prompt.user.encode()) > 60000:
                raise ValueError("PUBLIC_PROMPT_BOUND")
    import omega_engine_woland.infrastructure.providers.http
    snapshot = source_snapshot(config["protocol_document"])
    contents = {
        "public_tasks.jsonl": b"".join(canonical(c["public_task"]) for c in cases),
        "private_oracle.jsonl": b"".join(canonical(c) for c in cases),
        "pilot_public.jsonl": b"".join(canonical(c["public_task"]) for c in calibration),
        "pilot_private.jsonl": b"".join(canonical(c) for c in calibration),
        "controls.json": canonical(controls),
        "source.base64.json": canonical(snapshot),
        "pricing.json": canonical(pricing_snapshot()),
        "bin/omega_symbol_game.exe": binary.read_bytes(),
    }
    rng = random.Random(config["schedule_seed"])
    schedule = []
    for index, case in enumerate(cases):
        arms = list(ARMS)
        rng.shuffle(arms)
        schedule.append(dict(task_id=case["public_task"]["task_id"], shard=index//config["tasks_per_shard"], arms=arms))
    if max(row["shard"] for row in schedule) + 1 != config["main_shards"]:
        raise ValueError("SHARD_PLAN")
    contents["schedule.json"] = canonical(schedule)
    versions = {}
    for name in ("jsonschema", "PyYAML", "pydantic", "numpy", "scipy", "sympy"):
        try: versions[name] = importlib.metadata.version(name)
        except importlib.metadata.PackageNotFoundError: pass
    total, determined, under, harmless = task_counts(config["composition"])
    c_total, c_determined, c_under, c_harmless = task_counts(config["calibration_composition"])
    pilot_limits = list(config["pilot_scope_microusd"])
    main_limits = [config["main_scope_microusd"]] * config["main_shards"]
    new_allowance = sum(pilot_limits) + sum(main_limits)
    budget = dict(total_cap_microusd=config["total_cap_microusd"],
        prior_thread_reserve_microusd=config["prior_reserve_microusd"],
        pilot_scope_limits_microusd=pilot_limits, main_scope_limits_microusd=main_limits,
        new_max_allowances_microusd=new_allowance,
        headroom_microusd=config["total_cap_microusd"] - config["prior_reserve_microusd"] - new_allowance,
        note="The prior reserve is v8's accounted total ($2 reserve plus $0.763717 rated). Rated accounting is an estimate, distinct from an Anthropic invoice.")
    if budget["headroom_microusd"] < 0:
        raise ValueError("TOTAL_BUDGET_ALLOCATION")
    win = dict(config["win_rule"])
    manifest = dict(schema_id="omega.finite-cochain-study.freeze.v1", study_version=config["version"],
        study_id=config["study_id"], model=MODEL, provider="anthropic",
        max_output_tokens=config["max_output_tokens"], max_calls_per_arm_task=4,
        max_native_certificate_queries_per_arm_task=12, max_prompt_bytes=60000,
        main_tasks=total, determined=determined, underdetermined=under, determined_with_missing_data=harmless,
        calibration=dict(tasks=c_total, determined=c_determined, underdetermined=c_under,
            determined_with_missing_data=c_harmless, arms=list(config["pilot_arms"]),
            min_sessions_with_bound_reply=config["calibration_min_bound_replies"],
            min_independently_correct_acceptances=config["calibration_min_accepted"],
            projection=dict(fixed_calls_per_task=config["projection_fixed_calls_per_task"],
                calibration_tasks=c_total, main_tasks=total, ceiling_microusd=config["projection_ceiling_microusd"],
                formula="(spent/calls) * (fixed + calls/calibration_tasks) * main_tasks <= ceiling"),
            outcomes=["CALIBRATION_PASSED_MECHANICS_FLOOR_AND_PROJECTION", "NOT_ADMITTED_MECHANICS",
                      "FLOOR_PERSISTS", "BUDGET_PROJECTION_EXCEEDED"]),
        task_seed=config["task_seed"], pilot_seed=config["pilot_seed"], schedule_seed=config["schedule_seed"],
        samples_per_arm_task=1,
        decoding=dict(thinking=config["thinking"], effort=config["effort"], temperature=None, top_p=None,
            provider_fallback=False, structured_output="Same provider grammar for all arms; strict host schema unchanged."),
        feedback="Every check returns G1-G5 codes plus value-free predicate residual tokens for that candidate, identically for all arms.",
        budget=budget,
        source_commit=subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        source_sha256={name:digest(base64.b64decode(body)) for name,body in snapshot.items()},
        files={name:digest(body) for name,body in contents.items()},
        runtime=dict(python=sys.version.split()[0], dependencies=versions, platform="Windows native replay"),
        checker_scope="Exact rational values on supplied finite cactus complexes; no general QM derivation.",
        primary=f"Final protocol HOST_ACCEPTED and independent oracle-correct on {determined} determined targets; B challenge residuals are not final acceptance.",
        refusal_metric=f"Final protocol TYPED_REFUSAL with independent ambiguity label on {under} targets.",
        over_refusal="Final submitted derivation status UNKNOWN on determined targets, including rejected proposals; accepted over-refusals also reported.",
        floor_rule=dict(determined_correct_at_most=config["floor_determined_at_most"],
            outcome="FLOOR_NO_COMPARISON when every arm is at or below it"),
        win_rule=dict(primary_gain_tasks=win["primary_gain_tasks"], no_additional_false_accepts=True,
            alternative_exact_accuracy_tie=True, alternative_refusal_gain_tasks=win["alternative_refusal_gain_tasks"],
            alternative_over_refusal_increase_at_most=win["alternative_over_refusal_increase_at_most"],
            p_value_role="Exact paired McNemar reported descriptively; no extra significance threshold."),
        ablation="Same mathematical checker and grammar; terminal refusal/challenge disabled.",
        plain_agent_tool="Explicit CHECK/FINAL application tool protocol; not a native Anthropic server tool.",
        challenge="Replay exact accepted control and single-coordinate mathematical decoy, or a genuine contradictory certificate.",
        stop_on=["unknown billing", "provider identity drift", "ambiguous transport", "source/task drift",
                 "checker contradiction", "residuals on an accepted candidate", "exhausted allocated scope"],
        authority_effect="None")
    for name, body in contents.items(): save_pair(root, mirror, name, body)
    body = canonical(manifest)
    save_pair(root, mirror, "manifest.json", body)
    save_pair(root, mirror, "manifest.sha256", (digest(body)+"\n").encode())
    return manifest


def verify_freeze(root, mirror=None, *, check_sources=True, include_private=True):
    root = Path(root)
    body = (root/"manifest.json").read_bytes()
    if digest(body) != (root/"manifest.sha256").read_text().strip():
        raise ValueError("MANIFEST_DRIFT")
    manifest = json.loads(body)
    for name, sha in manifest["files"].items():
        if not include_private and name in ("private_oracle.jsonl", "pilot_private.jsonl", "controls.json"):
            continue
        if digest((root/name).read_bytes()) != sha:
            raise ValueError("FROZEN_FILE_DRIFT:"+name)
        if mirror is not None and (Path(mirror)/name).read_bytes() != (root/name).read_bytes():
            raise ValueError("FROZEN_MIRROR_DRIFT:"+name)
    if check_sources:
        for name, sha in manifest["source_sha256"].items():
            if digest((ROOT/name).read_bytes()) != sha:
                raise ValueError("SOURCE_DRIFT:"+name)
    return manifest, digest(body)


def backup_ledger(source, destination):
    """Study custody composition, using SQLite's consistent read-only backup."""
    source, destination = Path(source).resolve(), Path(destination).resolve()
    if destination.exists() or destination.is_symlink():
        raise ValueError("LEDGER_MIRROR_ALREADY_EXISTS")
    with sqlite3.connect(source.as_uri()+"?mode=ro", uri=True) as src:
        with sqlite3.connect(destination) as dst:
            src.backup(dst)


def run(root, mirror, env_file, *, pilot=False, pilot_index=0, workers=3):
    root, mirror = Path(root), Path(mirror)
    manifest, frozen_sha = verify_freeze(root, mirror, include_private=False)
    config = study_config(manifest.get("study_version"))
    phase_arms = tuple(config["pilot_arms"]) if pilot else ARMS
    if workers not in (1, 2, 3) or pilot_index not in (0,1):
        raise ValueError("EXECUTION_BOUND")
    if pilot and manifest["budget"]["pilot_scope_limits_microusd"][pilot_index]<=0:
        raise ValueError("PILOT_ALLOWANCE_ALREADY_CONSUMED_IN_SUPERSEDED_FREEZE")
    if not pilot and not (root/"pilot-0/phase_summary.json").exists() and not (root/"pilot-1/phase_summary.json").exists():
        raise ValueError("PILOT_REQUIRED_BEFORE_MAIN")
    if not pilot:
        admitted = False
        for path in root.glob("pilot-*/admission.json"):
            admission = json.loads(path.read_bytes())
            if (admission["manifest_sha256"] == frozen_sha
                    and admission["audit_sha256"] == digest((path.parent/"audit.json").read_bytes())
                    and admission["phase_summary_sha256"] == digest((path.parent/"phase_summary.json").read_bytes())
                    and admission["admission"] == ("MECHANICAL_REPLAY_ACCOUNTING_AND_SHADOW_PASSED"
                        if config["version"] == "v8" else "CALIBRATION_PASSED_MECHANICS_FLOOR_AND_PROJECTION")
                    and path.read_bytes() == (mirror/path.relative_to(root)).read_bytes()):
                admitted = True
        if not admitted: raise ValueError("AUDITED_PILOT_REQUIRED")
    phase = f"pilot-{pilot_index}" if pilot else "main"
    for directory in (root, mirror): (directory/phase).mkdir(exist_ok=False)
    # Deliberately never read private_oracle.jsonl or pilot_private.jsonl here.
    tasks = [json.loads(line) for line in (root/("pilot_public.jsonl" if pilot else "public_tasks.jsonl")).read_text().splitlines()]
    by_id = {task["task_id"]:task for task in tasks}
    if pilot:
        schedule = [dict(task_id=t["task_id"], shard=0, arms=list(phase_arms)) for t in tasks]
    else:
        schedule = json.loads((root/"schedule.json").read_bytes())
    pricing = json.loads((root/"pricing.json").read_bytes())
    price = anthropic_price(pricing, manifest["model"])
    stop, lock = threading.Event(), threading.Lock()
    last_send = [None]
    def source_guard():
        if stop.is_set(): raise RuntimeError("COOPERATIVE_STOP_BEFORE_PROVIDER_DISPATCH")
        if digest((root/"bin/omega_symbol_game.exe").read_bytes()) != manifest["files"]["bin/omega_symbol_game.exe"]:
            raise ValueError("NATIVE_BINARY_DRIFT")
        for name, sha in manifest["source_sha256"].items():
            if digest((ROOT/name).read_bytes()) != sha: raise ValueError("SOURCE_DRIFT:"+name)
        with lock:
            if config["version"] == "v8":
                previous = 0.0 if last_send[0] is None else last_send[0]
                delay = .75 - (time.monotonic()-previous)
                if delay > 0: time.sleep(delay)
                last_send[0] = time.monotonic()
            else:
                # Integer pacing: at least 750 ms between sends, waiting whole seconds.
                if last_send[0] is not None and time.monotonic_ns() - last_send[0] < 750_000_000:
                    time.sleep(1)
                last_send[0] = time.monotonic_ns()
    completed = []
    def shard_run(index):
        limit = manifest["budget"]["pilot_scope_limits_microusd"][pilot_index] if pilot else manifest["budget"]["main_scope_limits_microusd"][index]
        primary, secondary = root/phase, mirror/phase
        gateway = create_accounted_anthropic_gateway(manifest["model"], config["max_output_tokens"],
            pricing_snapshot=pricing, max_estimated_cost_microusd=limit, max_calls=60,
            accounting_path=primary/f"accounting-{index}.sqlite3", env_file=env_file,
            run_id=f"{manifest['study_id']}:{frozen_sha}:{phase}:{index}", objective_sha256=frozen_sha, timeout=120)
        host = RustSymbolGameHost(root/"bin/omega_symbol_game.exe")
        rows = []
        try:
            for item in (row for row in schedule if row["shard"] == index):
                for arm in item["arms"]:
                    if stop.is_set(): raise RuntimeError("COOPERATIVE_STOP")
                    port = FiniteCochainStudyPort(task=by_id[item["task_id"]], arm=arm,
                        root=primary, mirror=secondary, gateway=gateway, host=host,
                        model=manifest["model"], verify_sources=source_guard, study=config)
                    POLICIES[arm]().execute(port)
                    rows.append(port.summary)
                    print(json.dumps(dict(phase=phase, shard=index, task=item["task_id"], arm=arm,
                        status=port.summary["status"], calls=port.summary["calls"],
                        rated_microusd=port.summary["cost_microusd"])), flush=True)
                    if port.summary["status"] in ("INFRASTRUCTURE_ERROR", "CHECKER_DEFECT"):
                        raise RuntimeError("STUDY_STOP:" + port.summary["failure_class"])
            save_pair(root, mirror, f"{phase}/shard-{index}.json", rows)
            return rows
        except BaseException:
            stop.set()
            raise
        finally:
            backup_ledger(gateway.path, secondary/gateway.path.name)
            for wire in gateway.reply_root.glob("*.wire"):
                if re.fullmatch(r"[0-9a-f]{64}\.wire", wire.name) is None or wire.is_symlink():
                    raise ValueError("UNSAFE_CANONICAL_WIRE_PATH")
                target = secondary/gateway.reply_root.name/wire.name
                target.parent.mkdir(parents=True, exist_ok=True)
                write_new(target, wire.read_bytes())
    indices = [0] if pilot else list(range(config["main_shards"]))
    failures = []
    with ThreadPoolExecutor(max_workers=1 if pilot else workers) as pool:
        futures = {pool.submit(shard_run, index): index for index in indices}
        for future in as_completed(futures):
            try: completed.extend(future.result())
            except BaseException as exc:
                stop.set()
                failures.append(dict(shard=futures[future], error=type(exc).__name__, reason=str(exc)))
    expected = len(tasks)*len(phase_arms)
    accounting = []
    for path in sorted((root/phase).glob("accounting-*.sqlite3")):
        with sqlite3.connect(path.as_uri()+"?mode=ro", uri=True) as connection:
            states = connection.execute("SELECT state FROM provider_budget").fetchall()
        if len(states) != 1: raise ValueError("ACCOUNTING_SCOPE_CARDINALITY")
        state = json.loads(states[0][0])
        accounting.append(state)
    attempts = [a for state in accounting for a in state["attempts"].values()]
    bound_json = {arm:False for arm in phase_arms}
    for receipt in (root/phase/"turns").glob("*/stage_*/receipt.json"):
        data = json.loads(receipt.read_bytes())
        arm = receipt.parent.parent.name.rsplit("-", 1)[-1]
        if data["result"].get("schema_valid") is True: bound_json[arm] = True
    recorded_sessions = [json.loads(p.read_bytes()) for p in (root/phase/"turns").glob("*/summary.json")]
    summary = dict(status="COMPLETED" if not failures and len(recorded_sessions)==expected else "INCOMPLETE",
        sessions=len(recorded_sessions), expected_sessions=expected,
        calls=len(attempts), rated_completions=sum(a["state"]=="settled" for a in attempts),
        rated_microusd=sum(a.get("rated_microusd") or 0 for a in attempts),
        rated_or_held_microusd=sum(state["spent"] for state in accounting),
        unreconciled_actions=sum(a["state"]!="settled" for a in attempts),
        bound_json_seen_by_arm=bound_json,
        failures=failures, manifest_sha256=frozen_sha, authority_effect="None")
    if pilot and not all(bound_json.values()):
        summary["status"] = "NOT_ADMITTED"
    save_pair(root, mirror, f"{phase}/phase_summary.json", summary)
    if failures or summary["status"] != "COMPLETED":
        raise RuntimeError("INCOMPLETE_STUDY; retained holds/wires require inspection; no automatic retry")
    return summary
