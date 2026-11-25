"""Multi-tier live PFP campaign driver for WF_ZJHC_CLASSICAL_COMPUTATION.

Runs Wave 1 (cheap mining on calibration_public + adversarial refusal),
Wave 2 (Seam 2 logit_bias + WF55 held-out paired baseline vs immunized operad),
and Wave 3 (Frontier diversity synthesis + Astra P4_CHALLENGE + live Lean synthesis).

AuthorityEffect: None. Hard OpenAI budget cap $4.00 USD (`4_000_000` micro-USD), max_retries=0.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

PKG_ROOT = Path(__file__).resolve().parent
if str(PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_ROOT))

from pfp_cc.canonical import load_json_strict, sha256_bytes
from pfp_cc.immune import FailureAndRuleLedger, THYMUS_CANDIDATE_RULES, screen_all_candidates
from pfp_cc.prompt_family import (
    CallRecordV1,
    FitnessV1,
    PromptFamilyV1,
    PromptNodeV1,
    ReaderV1,
    RepairStepV1,
    ShapeV1,
    TerminalV1,
    replay_run_directory,
    validate_prompt_family,
)
from pfp_cc.providers import BudgetLedger
from pfp_cc.workflow import (
    EVIDENCE_DIR,
    RUNS_DIR,
    YAML_DIR,
    assemble_prompt,
    execute_single_dispatch,
    load_yaml,
    run_static_gates,
)

G0_TMPL = YAML_DIR / "templates" / "g0_baseline_spk001.yaml"
G1_TMPL = YAML_DIR / "templates" / "g1_operad_wireframe_copp.yaml"
G2_TMPL = YAML_DIR / "templates" / "g2_immunized_operad_scratchpad.yaml"
DEFAULT_CAMPAIGN_ID = "default_campaign"
_ACTIVE_RUNS_DIR = RUNS_DIR
_ACTIVE_RECEIPTS_DIR = EVIDENCE_DIR


def _configure_campaign_dirs(campaign_id: str) -> tuple[Path, Path, Path, Path]:
    """Isolate each live campaign into its own runs/ledger directory (never overwriting historical evidence)."""
    global _ACTIVE_RUNS_DIR, _ACTIVE_RECEIPTS_DIR
    cdir = RUNS_DIR / "campaigns" / campaign_id
    cdir.mkdir(parents=True, exist_ok=True)
    rdir = cdir / "runs"
    rcpt_dir = cdir / "receipts"
    rdir.mkdir(parents=True, exist_ok=True)
    rcpt_dir.mkdir(parents=True, exist_ok=True)
    _ACTIVE_RUNS_DIR = rdir
    _ACTIVE_RECEIPTS_DIR = rcpt_dir
    budget_path = cdir / "budget_ledger.json"
    ledger_path = cdir / "wf55_failure_rule_ledger.jsonl"
    if budget_path.exists():
        bdata = json.loads(budget_path.read_text(encoding="utf-8"))
        missing_runs = [
            row["run_name"]
            for row in bdata.get("attempts", [])
            if not (rdir / str(row.get("run_name", "")) / "replay_manifest.json").is_file()
        ]
        if missing_runs:
            raise RuntimeError(
                f"Cannot resume campaign {campaign_id!r}: ledger references missing run artifacts {missing_runs[:5]}"
            )
    return rdir, rcpt_dir, budget_path, ledger_path


def _load_task_map(pkt_file: str) -> dict[str, dict[str, Any]]:
    data = load_yaml(YAML_DIR / "packets" / pkt_file)
    return {t["task_id"]: t for t in data["tasks"]}


def _read_run_summary(run_name: str, runs_dir: Path | None = None) -> dict[str, Any]:
    rd = (runs_dir if runs_dir is not None else _ACTIVE_RUNS_DIR) / run_name
    meta = json.loads((rd / "provider_meta.json").read_text(encoding="utf-8"))
    hr = json.loads((rd / "host_receipt.json").read_text(encoding="utf-8"))
    rm = json.loads((rd / "replay_manifest.json").read_text(encoding="utf-8"))
    raw = (rd / "raw_output.txt").read_text(encoding="utf-8")
    return {
        "run_name": run_name,
        "task_id": rm["task_id"],
        "provider": meta["provider"],
        "model": meta["requested_model"],
        "provider_status": meta["status"],
        "accepted": hr["accepted"],
        "errors": hr.get("errors", []),
        "actual_microusd": meta.get("actual_microusd"),
        "cost_source": meta.get("cost_source"),
        "elapsed_ms": meta.get("elapsed_ms"),
        "usage": meta.get("usage"),
        "file_search_call_count": meta.get("file_search_call_count", 0),
        "raw_sha256": rm["raw_reply_sha256"],
        "raw_preview": raw[:220],
    }


def _dispatch_if_needed(
    *,
    run_name: str,
    template_path: Path,
    task: dict[str, Any],
    provider: str,
    model: str,
    effort: str = "none",
    max_output_tokens: int = 2048,
    timeout_s: float = 180.0,
    api_mode_override: str | None = None,
    logit_bias: dict[str, int] | None = None,
    antibody_override: list[dict[str, str]] | None = None,
    vector_store_ids: list[str] | None = None,
    budget: BudgetLedger | None = None,
    runs_dir: Path | None = None,
) -> dict[str, Any]:
    base_runs = runs_dir if runs_dir is not None else _ACTIVE_RUNS_DIR
    rd = base_runs / run_name
    if rd.exists():
        if not (rd / "replay_manifest.json").is_file() or not (rd / "provider_meta.json").is_file():
            raise RuntimeError(f"CAMPAIGN_RESUME_INCOMPLETE_RUN_DIR for {run_name}: missing manifest or provider_meta")
        rep = replay_run_directory(rd)
        if rep.get("status") != "REPLAY_VERIFIED":
            raise RuntimeError(f"CAMPAIGN_RESUME_REPLAY_FAILED for {run_name}: {rep}")
        rendered = load_json_strict(rd / "rendered_prompt.json")
        mismatches: list[str] = []
        if rendered.get("task_id") != task.get("task_id"):
            mismatches.append(f"task_id={rendered.get('task_id')!r} != {task.get('task_id')!r}")
        if rendered.get("provider") != provider:
            mismatches.append(f"provider={rendered.get('provider')!r} != {provider!r}")
        if rendered.get("model") != model:
            mismatches.append(f"model={rendered.get('model')!r} != {model!r}")
        if rendered.get("effort") != effort:
            mismatches.append(f"effort={rendered.get('effort')!r} != {effort!r}")
        if rendered.get("max_output_tokens") != max_output_tokens:
            mismatches.append(f"max_output_tokens={rendered.get('max_output_tokens')!r} != {max_output_tokens!r}")
        if rendered.get("api_mode") != (api_mode_override or "default"):
            mismatches.append(f"api_mode={rendered.get('api_mode')!r} != {(api_mode_override or 'default')!r}")
        if rendered.get("logit_bias") != logit_bias:
            mismatches.append("logit_bias mismatch")
        if rendered.get("vector_store_ids") != vector_store_ids:
            mismatches.append("vector_store_ids mismatch")
        if template_path.is_file() and "prompt" in task and "response_schema" in task:
            exp_sys, exp_usr, _, exp_gen, exp_fam = assemble_prompt(template_path, task, antibody_override)
            if rendered.get("system_prompt") != exp_sys or rendered.get("user_prompt") != exp_usr:
                mismatches.append("rendered prompt text mismatch")
            if rendered.get("generation_id") != exp_gen or rendered.get("prompt_family_id") != exp_fam:
                mismatches.append("prompt family/generation mismatch")
        if mismatches:
            raise RuntimeError(f"CAMPAIGN_RESUME_IDENTITY_MISMATCH for {run_name}: {'; '.join(mismatches)}")
        return _read_run_summary(run_name, runs_dir=base_runs)

    execute_single_dispatch(
        run_name=run_name,
        template_path=template_path,
        task=task,
        provider=provider,
        model=model,
        effort=effort,
        max_output_tokens=max_output_tokens,
        timeout_s=timeout_s,
        api_mode_override=api_mode_override,
        logit_bias=logit_bias,
        antibody_override=antibody_override,
        vector_store_ids=vector_store_ids,
        budget=budget,
        runs_dir=base_runs,
    )
    return _read_run_summary(run_name, runs_dir=base_runs)


def run_wave1(budget: BudgetLedger, ledger: FailureAndRuleLedger) -> dict[str, Any]:
    """Wave 1: Cheap miner failure & trap harvesting on public calibration + refusal sub-family."""
    cal_tasks = _load_task_map("calibration_public.yaml")
    ref_tasks = _load_task_map("adversarial_refusal.yaml")

    miners = [
        ("nv_bolt4b", "nvidia", "nvidia/nemotron-3.5-bolt-e4b", "none"),
        ("groq_oss20b", "groq", "openai/gpt-oss-20b", "none"),
        ("cerebras_qwen27b", "cerebras", "qwen-3.8-27b", "none"),
        ("nv_minimax", "nvidia", "minimaxai/minimax-m3.1-flash", "none"),
        ("oai_4omini", "openai", "gpt-4o-mini", "none"),
    ]
    rows: list[dict[str, Any]] = []
    existing_failures = {
        (e["payload"]["run_name"], e["payload"]["task_id"])
        for e in ledger.read_entries()
        if e["kind"] == "FAILURE_WITNESS"
    }

    for tag, prov, mod, eff in miners:
        for tid in ("CAL_01_SEMIRING_PAIR", "CAL_02_FIN4_ORBIT_PARITY", "CAL_03_CHART_SQUARE"):
            rn = f"w1_{tag}_{tid.lower()}"
            s = _dispatch_if_needed(
                run_name=rn,
                template_path=G0_TMPL,
                task=cal_tasks[tid],
                provider=prov,
                model=mod,
                effort=eff,
                max_output_tokens=2048,
                timeout_s=120.0,
                budget=budget,
            )
            rows.append(s)
            if not s["accepted"] and (rn, tid) not in existing_failures:
                errs = s["errors"] or [f"PROVIDER_STATUS:{s['provider_status']}"]
                ledger.record_failure(
                    task_id=tid,
                    model=mod,
                    run_name=rn,
                    host_errors=errs,
                    raw_digest=s["raw_sha256"],
                )
                existing_failures.add((rn, tid))

    # Adversarial refusal sub-family checks (Mode 14) on 3 cheap/mid readers
    for tag, prov, mod in [
        ("groq_oss20b", "groq", "openai/gpt-oss-20b"),
        ("oai_4omini", "openai", "gpt-4o-mini"),
    ]:
        for tid in ("REF_01_OPAQUE_MARK_NO_CARRIER", "REF_02_UNPRICED_ANCILLA_CLAIM"):
            rn = f"w1_refusal_{tag}_{tid.lower()}"
            s = _dispatch_if_needed(
                run_name=rn,
                template_path=G2_TMPL,
                task=ref_tasks[tid],
                provider=prov,
                model=mod,
                effort="none",
                max_output_tokens=1536,
                timeout_s=120.0,
                budget=budget,
            )
            rows.append(s)

    res = {
        "schema_id": "omega.pfp.wave1-receipt.v1",
        "authority_effect": "None",
        "total_runs": len(rows),
        "accepted_count": sum(1 for r in rows if r["accepted"]),
        "rejected_count": sum(1 for r in rows if not r["accepted"]),
        "rows": rows,
    }
    (_ACTIVE_RECEIPTS_DIR / "wave1_mining_receipt.json").write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    return res


def run_wave2(budget: BudgetLedger, ledger: FailureAndRuleLedger) -> dict[str, Any]:
    """Wave 2: Seam 2 logit_bias probe + WF55 disjoint held-out G0 vs G2 paired trials."""
    heldout = _load_task_map("heldout_eval.yaml")
    cal = _load_task_map("calibration_public.yaml")

    # Seam 2 logit_bias probe on OpenAI gpt-4o-mini chat completions:
    # Tokens for ' proves' (56555), ' guarantees' (49460), ' universal' (29983) suppressed (-100) vs neutral baseline
    hype_bias = {"56555": -100, "49460": -100, "29983": -100}
    seam2_base = _dispatch_if_needed(
        run_name="w2_seam2_oai_4omini_base",
        template_path=G0_TMPL,
        task=cal["CAL_03_CHART_SQUARE"],
        provider="openai",
        model="gpt-4o-mini",
        api_mode_override="chat",
        logit_bias=None,
        max_output_tokens=1536,
        timeout_s=120.0,
        budget=budget,
    )
    seam2_steered = _dispatch_if_needed(
        run_name="w2_seam2_oai_4omini_logit_steered",
        template_path=G0_TMPL,
        task=cal["CAL_03_CHART_SQUARE"],
        provider="openai",
        model="gpt-4o-mini",
        api_mode_override="chat",
        logit_bias=hype_bias,
        max_output_tokens=1536,
        timeout_s=120.0,
        budget=budget,
    )
    seam2_receipt = {
        "schema_id": "omega.pfp.seam2-logit-probe.v1",
        "authority_effect": "None",
        "provider": "openai",
        "model": "gpt-4o-mini",
        "logit_bias_applied": hype_bias,
        "baseline": seam2_base,
        "steered": seam2_steered,
        "layer2_vs_layer3_note": "Strict json_schema + logit_bias enforces Layer-2 token discipline while Layer-3 Host Oracle remains mandatory to certify partner_descent_exists.",
    }
    (_ACTIVE_RECEIPTS_DIR / "seam2_logit_probe_receipt.json").write_text(json.dumps(seam2_receipt, indent=2) + "\n", encoding="utf-8")

    # Thymus-tolerated antibodies (excluding AB_OVERBROAD_TRUE_BAN_AUTOIMMUNE!)
    thymus_batch = screen_all_candidates()
    tolerated_set = set(thymus_batch["tolerated_ids"])
    tolerated_rules = [r for r in THYMUS_CANDIDATE_RULES if r["id"] in tolerated_set]

    # Paired held-out G0 (baseline) vs G2 (Thymus-immunized COPP-v2 + derivation_witness) across two readers
    pair_readers = [
        ("oai_4omini", "openai", "gpt-4o-mini", "none"),
        ("nv_minimax", "nvidia", "minimaxai/minimax-m3.1-flash", "none"),
    ]
    heldout_ids = [
        "H1_SEMIRING_MIXED_THREE",
        "H2_CHART_FIVE_CYCLE_COMPARE",
        "H3_SWAP_COMMUTE_AND_NORMAL",
        "H4_FINITE_WIRE_CANON_AND_ESCAPE",
        "H5_FS_GENERATOR_AND_TRANSCRIPT",
    ]

    trial_rows: list[dict[str, Any]] = []
    agg_base: dict[str, bool] = {}
    agg_treat: dict[str, bool] = {}

    for tag, prov, mod, eff in pair_readers:
        for hid in heldout_ids:
            rb = _dispatch_if_needed(
                run_name=f"w2_g0_{tag}_{hid.lower()}",
                template_path=G0_TMPL,
                task=heldout[hid],
                provider=prov,
                model=mod,
                effort=eff,
                max_output_tokens=2048,
                timeout_s=150.0,
                budget=budget,
            )
            rt = _dispatch_if_needed(
                run_name=f"w2_g2_{tag}_{hid.lower()}",
                template_path=G2_TMPL,
                task=heldout[hid],
                provider=prov,
                model=mod,
                effort=eff,
                max_output_tokens=2560,
                timeout_s=150.0,
                antibody_override=tolerated_rules,
                budget=budget,
            )
            key = f"{tag}:{hid}"
            agg_base[key] = bool(rb["accepted"])
            agg_treat[key] = bool(rt["accepted"])
            trial_rows.append(
                {
                    "reader": tag,
                    "model": mod,
                    "task_id": hid,
                    "g0_accepted": rb["accepted"],
                    "g2_accepted": rt["accepted"],
                    "g0_errors": rb["errors"],
                    "g2_errors": rt["errors"],
                }
            )

    # Record WF55 trial-gated decisions (one per Thymus-screened rule + one for the retired control)
    existing_rule_ids = {
        e["payload"]["rule_id"]
        for e in ledger.read_entries()
        if e["kind"] == "RULE_TRIAL_DECISION"
    }
    for rec in thymus_batch["results"]:
        rid = rec["rule_id"]
        if rid in existing_rule_ids:
            continue
        ledger.record_trial_gated_rule(
            rule_id=rid,
            thymus_receipt=rec,
            source_task_ids=["CAL_01_SEMIRING_PAIR", "CAL_02_FIN4_ORBIT_PARITY", "CAL_03_CHART_SQUARE"],
            heldout_task_ids=sorted(agg_base.keys()),
            baseline_scores=agg_base,
            treated_scores=agg_treat,
        )

    out = {
        "schema_id": "omega.pfp.wave2-paired-trial.v1",
        "authority_effect": "None",
        "seam2_logit_probe": seam2_receipt,
        "heldout_panels": len(trial_rows),
        "g0_baseline_correct": sum(1 for v in agg_base.values() if v),
        "g2_immunized_correct": sum(1 for v in agg_treat.values() if v),
        "rows": trial_rows,
    }
    (_ACTIVE_RECEIPTS_DIR / "wave2_paired_trial_receipt.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    return out


def run_wave3(budget: BudgetLedger) -> dict[str, Any]:
    """Wave 3: Diverse Heavy Frontier Synthesis + Astra P4_CHALLENGE + Live Lean 4.33.0 Synthesis."""
    syn_task = _load_task_map("frontier_definitive_synthesis.yaml")["FRONTIER_DEFINITIVE_CLASSICAL_COMPUTATION"]
    ch_task = _load_task_map("adversarial_challenge_astra.yaml")["CHALLENGE_ASTRA_FOUR_SLOT_AND_RATES"]
    lean_task = _load_task_map("lean_soundness_candidate.yaml")["LEAN_PROB_WEIGHT_ZERO_SUM_FREE"]

    frontier_seats = [
        ("w3_nv_nemotron120b", "nvidia", "nvidia/nemotron-3.5-super-vl-120b-a12b", "none", 4096, 180.0),
        ("w3_nv_mistral1t", "nvidia", "mistralai/mistral-large-4-1t-a52b", "none", 4096, 180.0),
        ("w3_nv_kimi_k3pro", "nvidia", "moonshotai/kimi-k3.1-pro", "none", 4096, 180.0),
        ("w3_sakana_fugu_max", "sakana", "fugu-max", "high", 16384, 600.0),
        ("w3_sakana_fugu_ultrav2", "sakana", "fugu-ultra-v2.0", "high", 16384, 900.0),
        ("w3_openai_sol62", "openai", "gpt-6.2-sol", "high", 16384, 600.0),
    ]

    frontier_results: list[dict[str, Any]] = []
    for rn, prov, mod, eff, mtok, tout in frontier_seats:
        print(f"Dispatching Wave 3 seat: {rn} ({prov}:{mod}, effort={eff})...", flush=True)
        res = _dispatch_if_needed(
            run_name=rn,
            template_path=G2_TMPL,
            task=syn_task,
            provider=prov,
            model=mod,
            effort=eff,
            max_output_tokens=mtok,
            timeout_s=tout,
            budget=budget,
        )
        frontier_results.append(res)
        print(f"  -> status={res['provider_status']} accepted={res['accepted']} elapsed_ms={res['elapsed_ms']} errors={res['errors'][:2]}", flush=True)

    # P4_CHALLENGE on OpenAI gpt-6.2-astra
    print("Dispatching P4_CHALLENGE: w3_openai_astra62_challenge...", flush=True)
    astra_res = _dispatch_if_needed(
        run_name="w3_openai_astra62_challenge",
        template_path=G2_TMPL,
        task=ch_task,
        provider="openai",
        model="gpt-6.2-astra",
        effort="high",
        max_output_tokens=16384,
        timeout_s=600.0,
        budget=budget,
    )
    print(f"  -> astra status={astra_res['provider_status']} accepted={astra_res['accepted']}", flush=True)

    # Live Lean 4.33.0 candidate synthesis on gpt-6.2-sol
    print("Dispatching Lean 4.33.0 candidate synthesis: w3_lean_sol62...", flush=True)
    lean_res = _dispatch_if_needed(
        run_name="w3_lean_sol62",
        template_path=G2_TMPL,
        task=lean_task,
        provider="openai",
        model="gpt-6.2-sol",
        effort="high",
        max_output_tokens=16384,
        timeout_s=600.0,
        budget=budget,
    )
    print(f"  -> lean_sol62 status={lean_res['provider_status']} accepted={lean_res['accepted']} errors={lean_res['errors'][:2]}", flush=True)

    # Validate PromptFamilyV1 object across G0 -> G1 -> G2
    r_miner = ReaderV1("minimaxai/minimax-m3.1-flash", "nvidia", "miner", "cheap", "cfg_g0", "0")
    r_frontier = ReaderV1("gpt-6.2-sol", "openai", "frontier_solver", "high", "cfg_g2", "0")
    r_astra = ReaderV1("gpt-6.2-astra", "openai", "adversary", "high", "cfg_g2", "0")
    n0 = PromptNodeV1(sha256_bytes(G0_TMPL.read_bytes()), "root", ShapeV1.from_text(G0_TMPL.read_text(encoding="utf-8")), 0, None, r_miner.digest())
    n1 = PromptNodeV1(sha256_bytes(G1_TMPL.read_bytes()), "repaired_from", ShapeV1.from_text(G1_TMPL.read_text(encoding="utf-8")), 1, n0.node_id, r_frontier.digest())
    n2 = PromptNodeV1(sha256_bytes(G2_TMPL.read_bytes()), "repaired_from", ShapeV1.from_text(G2_TMPL.read_text(encoding="utf-8")), 2, n1.node_id, r_frontier.digest())
    pf = PromptFamilyV1(
        readers=(r_miner, r_frontier, r_astra),
        nodes=(n0, n1, n2),
        calls=(
            CallRecordV1("w3_openai_sol62", "FRONTIER_DEFINITIVE_CLASSICAL_COMPUTATION", sha256_bytes((_ACTIVE_RUNS_DIR / "w3_openai_sol62" / "rendered_prompt.json").read_bytes()), r_frontier.digest(), str(frontier_results[-1]["provider_status"]), str(frontier_results[-1]["cost_source"]), frontier_results[-1]["actual_microusd"], reply_digest=frontier_results[-1]["raw_sha256"]),
        ),
        steps=(
            RepairStepV1(n0.node_id, n1.node_id, "R", "Open", "Closed", (), FitnessV1(None, None, None, "ACCEPT", "host_oracle_v1")),
            RepairStepV1(n1.node_id, n2.node_id, "C", "Closed", "Exact" if any(r["accepted"] for r in frontier_results) else "Closed", ("w3_openai_sol62",), FitnessV1(frontier_results[-1]["actual_microusd"], None, None, "ACCEPT" if frontier_results[-1]["accepted"] else "REJECT", "host_oracle_v1")),
        ),
        terminal=TerminalV1("Repaired" if any(r["accepted"] for r in frontier_results) else "TypedResidual", "Multi-tier Classical Computation PFP campaign"),
    )
    pf_errs = validate_prompt_family(pf)
    pf_receipt = {
        "schema_id": "omega.pfp.prompt-family-receipt.v1",
        "authority_effect": "None",
        "valid": len(pf_errs) == 0,
        "errors": pf_errs,
        "terminal_kind": pf.terminal.kind,
        "node_ids": [n.node_id for n in pf.nodes],
    }
    (_ACTIVE_RECEIPTS_DIR / "prompt_family_receipt.json").write_text(json.dumps(pf_receipt, indent=2) + "\n", encoding="utf-8")

    out = {
        "schema_id": "omega.pfp.wave3-frontier-receipt.v1",
        "authority_effect": "None",
        "frontier_synthesis": frontier_results,
        "astra_challenge": astra_res,
        "lean_synthesis": lean_res,
        "prompt_family_receipt": pf_receipt,
    }
    (_ACTIVE_RECEIPTS_DIR / "wave3_frontier_receipt.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    return out


VECTOR_STORE_ID = "vs_6b06e5c94f448191bf41f8880f83ebbf"


def run_wave4(budget: BudgetLedger) -> dict[str, Any]:
    """Wave 4: Corpus-grounded file_search + Phantom-Citation Gate + NVIDIA 16k reasoning repair + verified Lean receipt."""
    vs_tasks = _load_task_map("vector_store_grounded.yaml")
    syn_v2 = _load_task_map("frontier_definitive_synthesis_v2.yaml")["FRONTIER_DEFINITIVE_CLASSICAL_COMPUTATION_V2"]
    lean_task = _load_task_map("lean_soundness_candidate.yaml")["LEAN_PROB_WEIGHT_ZERO_SUM_FREE"]

    # 1. Paired corpus-grounding arm: NO vector store vs WITH vector store on VS_01
    vs01_task = vs_tasks["VS_01_CORPUS_ANCHORED_CLASSICAL_COMPUTATION"]
    vs_paired = []
    for tag, prov, mod, eff in [
        ("oai_4omini", "openai", "gpt-4o-mini", "none"),
        ("oai_sol62", "openai", "gpt-6.2-sol", "high"),
    ]:
        print(f"Dispatching Wave 4 paired VS_01 ({tag}: no_vs vs with_vs)...", flush=True)
        no_vs = _dispatch_if_needed(
            run_name=f"w4_vs01_novs_{tag}",
            template_path=G2_TMPL,
            task=vs01_task,
            provider=prov,
            model=mod,
            effort=eff,
            max_output_tokens=4096,
            timeout_s=300.0,
            vector_store_ids=None,
            budget=budget,
        )
        with_vs = _dispatch_if_needed(
            run_name=f"w4_vs01_withvs_{tag}",
            template_path=G2_TMPL,
            task=vs01_task,
            provider=prov,
            model=mod,
            effort=eff,
            max_output_tokens=4096,
            timeout_s=300.0,
            vector_store_ids=[VECTOR_STORE_ID],
            budget=budget,
        )
        print(
            f"  -> {tag} no_vs={no_vs['accepted']} (errs={no_vs['errors'][:1]}) "
            f"| with_vs={with_vs['accepted']} (fs_calls={with_vs['file_search_call_count']}, errs={with_vs['errors'][:1]})",
            flush=True,
        )
        vs_paired.append({"reader": tag, "model": mod, "no_vs": no_vs, "with_vs": with_vs})

    # 2. Vector-store grounded V2 definitive synthesis on gpt-6.2-sol
    print("Dispatching w4_vs_openai_sol62_synthesis (V2 + vector store)...", flush=True)
    sol_v2_vs = _dispatch_if_needed(
        run_name="w4_vs_openai_sol62_synthesis",
        template_path=G2_TMPL,
        task=syn_v2,
        provider="openai",
        model="gpt-6.2-sol",
        effort="high",
        max_output_tokens=8192,
        timeout_s=600.0,
        vector_store_ids=[VECTOR_STORE_ID],
        budget=budget,
    )
    print(f"  -> sol62_v2_vs accepted={sol_v2_vs['accepted']} fs_calls={sol_v2_vs['file_search_call_count']} errors={sol_v2_vs['errors'][:2]}", flush=True)

    # 3. Vector-store grounded Astra 6.2 red-team challenge over all 1,076 files
    print("Dispatching w4_vs_openai_astra62_redteam (Astra 6.2 + vector store)...", flush=True)
    astra_vs = _dispatch_if_needed(
        run_name="w4_vs_openai_astra62_redteam",
        template_path=G2_TMPL,
        task=vs_tasks["VS_02_ASTRA_CORPUS_REDTEAM_CHALLENGE"],
        provider="openai",
        model="gpt-6.2-astra",
        effort="high",
        max_output_tokens=8192,
        timeout_s=600.0,
        vector_store_ids=[VECTOR_STORE_ID],
        budget=budget,
    )
    print(f"  -> astra62_vs accepted={astra_vs['accepted']} fs_calls={astra_vs['file_search_call_count']} errors={astra_vs['errors'][:2]}", flush=True)

    # 4. NVIDIA Nemotron 120B 16k token repair (curing Wave-3 reasoning exhaustion at 4096 tokens)
    print("Dispatching w4_nv_nemotron120b_16k (V2 @ 16384 tokens)...", flush=True)
    nv_16k = _dispatch_if_needed(
        run_name="w4_nv_nemotron120b_16k",
        template_path=G2_TMPL,
        task=syn_v2,
        provider="nvidia",
        model="nvidia/nemotron-3.5-super-vl-120b-a12b",
        effort="none",
        max_output_tokens=16384,
        timeout_s=240.0,
        budget=budget,
    )
    print(f"  -> nv_16k status={nv_16k['provider_status']} accepted={nv_16k['accepted']} errors={nv_16k['errors'][:2]}", flush=True)

    # 5. Live Lean 4.33.0 verified receipt (now that LEAN_PROB_WEIGHT_ZERO_SUM_FREE is registered in host oracle)
    print("Dispatching w4_lean_sol62_verified...", flush=True)
    lean_verified = _dispatch_if_needed(
        run_name="w4_lean_sol62_verified",
        template_path=G2_TMPL,
        task=lean_task,
        provider="openai",
        model="gpt-6.2-sol",
        effort="high",
        max_output_tokens=6144,
        timeout_s=450.0,
        vector_store_ids=[VECTOR_STORE_ID],
        budget=budget,
    )
    print(f"  -> w4_lean_sol62 accepted={lean_verified['accepted']} errors={lean_verified['errors'][:2]}", flush=True)

    out = {
        "schema_id": "omega.pfp.wave4-vector-store-receipt.v1",
        "authority_effect": "None",
        "vector_store_id": VECTOR_STORE_ID,
        "vs01_paired": vs_paired,
        "sol62_v2_vs": sol_v2_vs,
        "astra62_vs_redteam": astra_vs,
        "nv_nemotron120b_16k": nv_16k,
        "lean_sol62_verified": lean_verified,
    }
    (_ACTIVE_RECEIPTS_DIR / "wave4_vector_store_receipt.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    return out


def _unreported_providers_allowed(args: argparse.Namespace) -> bool:
    """Unpriced providers stay off unless the explicit flag is set. A wave flag is not that flag."""
    return bool(args.allow_unreported_providers)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run WF_ZJHC_CLASSICAL_COMPUTATION live waves in an isolated campaign directory.")
    parser.add_argument("--campaign-id", default=DEFAULT_CAMPAIGN_ID, help="Isolated campaign subdirectory under runs/campaigns/<id>/ (keeps historical evidence/ immutable).")
    parser.add_argument("--allow-unreported-providers", action="store_true", help="Permit providers with unreported token pricing (nvidia/groq/cerebras) under estimate threshold mode.")
    parser.add_argument("--wave1", action="store_true")
    parser.add_argument("--wave2", action="store_true")
    parser.add_argument("--wave3", action="store_true")
    parser.add_argument("--wave4", action="store_true")
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args(argv)

    _rdir, rcpt_dir, budget_path, ledger_path = _configure_campaign_dirs(args.campaign_id)
    gate_out = run_static_gates(rcpt_dir)
    if not gate_out.get("all_static_gates_passed", False):
        print(
            json.dumps(
                {
                    "campaign_id": args.campaign_id,
                    "status": "STATIC_GATES_FAILED",
                    "operad_ok": gate_out.get("operad_catalog", {}).get("all_checks_passed"),
                    "operad_errors": gate_out.get("operad_catalog", {}).get("colour_errors", []),
                    "receipts_dir": str(rcpt_dir),
                },
                indent=2,
            )
        )
        return 1
    budget = BudgetLedger(
        budget_path,
        cap_microusd=4_000_000,
        allow_unreported_providers=_unreported_providers_allowed(args),
    )
    ledger = FailureAndRuleLedger(ledger_path)

    summary: dict[str, Any] = {"campaign_id": args.campaign_id}
    if args.wave1 or args.all:
        summary["wave1"] = run_wave1(budget, ledger)
    if args.wave2 or args.all:
        summary["wave2"] = run_wave2(budget, ledger)
    if args.wave3 or args.all:
        summary["wave3"] = run_wave3(budget)
    if args.wave4 or args.all:
        summary["wave4"] = run_wave4(budget)

    summary["ledger_entry_count"] = len(ledger.read_entries())
    summary["budget_snapshot"] = json.loads(budget_path.read_text(encoding="utf-8"))
    (rcpt_dir / "campaign_summary_receipt.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "wave1_ok": summary.get("wave1", {}).get("accepted_count"),
        "wave1_total": summary.get("wave1", {}).get("total_runs"),
        "wave2_g0": summary.get("wave2", {}).get("g0_baseline_correct"),
        "wave2_g2": summary.get("wave2", {}).get("g2_immunized_correct"),
        "wave2_total": summary.get("wave2", {}).get("heldout_panels"),
        "wave3_frontier_accepted": [r["run_name"] for r in summary.get("wave3", {}).get("frontier_synthesis", []) if r["accepted"]],
        "astra_accepted": summary.get("wave3", {}).get("astra_challenge", {}).get("accepted"),
        "wave4_sol_v2_accepted": summary.get("wave4", {}).get("sol62_v2_vs", {}).get("accepted"),
        "wave4_astra_vs_accepted": summary.get("wave4", {}).get("astra62_vs_redteam", {}).get("accepted"),
        "wave4_nv16k_accepted": summary.get("wave4", {}).get("nv_nemotron120b_16k", {}).get("accepted"),
        "wave4_lean_accepted": summary.get("wave4", {}).get("lean_sol62_verified", {}).get("accepted"),
        "spent_microusd": summary["budget_snapshot"]["spent_microusd"],
        "ledger_entries": summary["ledger_entry_count"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

