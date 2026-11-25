"""Orchestrator CLI for WF_ZJHC_CLASSICAL_COMPUTATION (live execution and offline replay).

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

import yaml

from .canonical import (
    canonical_json_bytes,
    extract_json_payload,
    load_json_strict,
    sha256_bytes,
)
from .immune import (
    SELF_PANEL,
    THYMUS_CANDIDATE_RULES,
    FailureAndRuleLedger,
    screen_all_candidates,
)
from .operad_runner import audit_operad_catalog
from .oracles import (
    audit_textbook_definitions,
    grade_task_reply,
    verify_lean_snippet,
)
from .prompt_family import (
    CallRecordV1,
    FitnessV1,
    PromptFamilyV1,
    PromptNodeV1,
    ReaderV1,
    RepairStepV1,
    TerminalV1,
    build_replay_manifest,
    replay_run_directory,
    validate_prompt_family,
)
from .providers import BudgetLedger, call_provider, estimate_usage_microusd

PKG_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PKG_ROOT.parents[2]
RUNS_DIR = PKG_ROOT / "runs"
EVIDENCE_DIR = PKG_ROOT / "evidence"
YAML_DIR = PKG_ROOT / "yaml"


def load_yaml(path: Path) -> dict[str, Any]:
    return yaml.safe_load(path.read_text(encoding="utf-8"))


def assemble_prompt(template_path: Path, task: dict[str, Any], antibody_list: list[dict[str, str]] | None = None) -> tuple[str, str, dict[str, Any], int, str]:
    """Compile system_prompt, user_prompt, and schema with zero expected answers."""
    tmpl = load_yaml(template_path)
    lines: list[str] = [
        f"Policy: {tmpl.get('policy_id', 'SPK-001')} | AuthorityEffect: None | Family: {tmpl.get('prompt_family_id')}",
        str(tmpl.get("persona", "")).strip(),
        "",
        "Core Rules:",
    ]
    for idx, rule in enumerate(tmpl.get("core_rules", []), start=1):
        lines.append(f"{idx}. {rule}")

    if tmpl.get("operad_wireframe_enabled") and tmpl.get("operad_wireframe_layers"):
        lines.append("\nOperad Wireframe Layers (COPP-v2):")
        lines.append(yaml.safe_dump(tmpl["operad_wireframe_layers"], sort_keys=False).strip())

    antibodies = list(tmpl.get("antibody_injections", [])) if antibody_list is None else list(antibody_list)
    if antibodies:
        lines.append("\nThymus-Screened Antibody Injections (Forbidden Failure Modes):")
        for ab in antibodies:
            lines.append(f"- [{ab['id']}] {ab.get('prompt_text', ab.get('rule', ''))}")

    system_prompt = "\n".join(lines).strip()
    user_parts = [f"Task ID: {task['task_id']}"]
    if "input_data" in task:
        user_parts.append("Input Data (exact JSON):\n" + json.dumps(task["input_data"], indent=2))
    user_parts.append("\nTask Specification:\n" + str(task["prompt"]).strip())
    user_prompt = "\n\n".join(user_parts).strip()
    return system_prompt, user_prompt, task["response_schema"], int(tmpl["generation_id"]), str(tmpl["prompt_family_id"])


def execute_single_dispatch(
    *,
    run_name: str,
    template_path: Path,
    task: dict[str, Any],
    provider: str,
    model: str,
    effort: str = "high",
    temperature: str = "0",
    max_output_tokens: int = 4096,
    timeout_s: float = 900.0,
    api_mode_override: str | None = None,
    logit_bias: dict[str, int] | None = None,
    antibody_override: list[dict[str, str]] | None = None,
    vector_store_ids: list[str] | None = None,
    budget: BudgetLedger | None = None,
) -> dict[str, Any]:
    """Render prompt, reserve budget, dispatch once (max_retries=0), grade via Host Oracle, bind ReplayManifestV1."""
    out_dir = RUNS_DIR / run_name
    if out_dir.exists():
        # Reuse existing run directory only via explicit offline replay — never overwrite captured artifacts.
        return replay_run_directory(out_dir)
    out_dir.mkdir(parents=True, exist_ok=False)

    sys_p, usr_p, schema_cfg, gen_id, fam_id = assemble_prompt(template_path, task, antibody_override)
    rendered = {
        "run_name": run_name,
        "task_id": task["task_id"],
        "prompt_family_id": fam_id,
        "generation_id": gen_id,
        "provider": provider,
        "model": model,
        "effort": effort,
        "temperature": temperature,
        "max_output_tokens": max_output_tokens,
        "api_mode": api_mode_override or "default",
        "logit_bias": logit_bias,
        "vector_store_ids": vector_store_ids,
        "system_prompt": sys_p,
        "user_prompt": usr_p,
        "response_schema": schema_cfg,
    }
    (out_dir / "rendered_prompt.json").write_text(json.dumps(rendered, indent=2) + "\n", encoding="utf-8")

    attempt_id = None
    if budget is not None:
        est_in = len(sys_p) + len(usr_p)
        est_cost, _ = estimate_usage_microusd(
            model,
            {"input_tokens": est_in, "output_tokens": max_output_tokens},
            file_search_calls=1 if vector_store_ids else 0,
        )
        attempt_id = budget.reserve(
            run_name=run_name,
            provider=provider,
            model=model,
            est_microusd=est_cost or 0,
        )

    res = call_provider(
        provider=provider,
        model=model,
        system_prompt=sys_p,
        user_prompt=usr_p,
        schema_cfg=schema_cfg,
        effort=effort,
        temperature=temperature,
        max_output_tokens=max_output_tokens,
        timeout_s=timeout_s,
        api_mode_override=api_mode_override,
        logit_bias=logit_bias,
        vector_store_ids=vector_store_ids,
    )

    raw_text = res["raw_text"]
    (out_dir / "raw_output.txt").write_text(raw_text, encoding="utf-8")

    fs_calls = len(res.get("file_search_citations") or [])
    actual_cost, cost_source = estimate_usage_microusd(model, res.get("usage"), file_search_calls=fs_calls)
    meta = {
        "run_name": run_name,
        "provider": provider,
        "requested_model": model,
        "model_returned": res.get("model_returned"),
        "response_id": res.get("response_id"),
        "status": res.get("status"),
        "http_error": res.get("http_error"),
        "elapsed_ms": res.get("elapsed_ms"),
        "usage": res.get("usage"),
        "file_search_call_count": fs_calls,
        "file_search_citations": res.get("file_search_citations"),
        "actual_microusd": actual_cost,
        "cost_source": cost_source,
    }
    (out_dir / "provider_meta.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")

    if budget is not None and attempt_id is not None:
        budget.settle(
            attempt_id,
            state=str(res.get("status")),
            actual_microusd=actual_cost,
            cost_source=cost_source,
        )

    # Independent deterministic Host Oracle grading
    try:
        parsed = extract_json_payload(raw_text)
        host_receipt = grade_task_reply(task["task_id"], parsed)
        if task.get("kind") == "lean_soundness_eval" and isinstance(parsed, dict):
            lean_rec = verify_lean_snippet(str(parsed.get("lean_code", "")), list(parsed.get("expected_theorems", [])))
            (out_dir / "Candidate.lean").write_text(str(parsed.get("lean_code", "")), encoding="utf-8")
            (out_dir / "lean_receipt.json").write_text(json.dumps(lean_rec, indent=2) + "\n", encoding="utf-8")
            host_receipt["lean_verified"] = lean_rec["accepted"]
            if not lean_rec["accepted"]:
                host_receipt["accepted"] = False
                host_receipt["terminal"] = "TYPED_REFUSAL"
                host_receipt["errors"].extend(lean_rec.get("errors", []))
    except Exception as exc:
        host_receipt = {
            "schema_id": "omega.pfp.host-grade-receipt.v1",
            "authority_effect": "None",
            "task_id": task["task_id"],
            "accepted": False,
            "terminal": "TYPED_REFUSAL",
            "errors": [f"PARSE_OR_GRADE_EXCEPTION: {type(exc).__name__}: {str(exc)[:180]}"],
            "checker_sha256": sha256_bytes((PKG_ROOT / "pfp_cc" / "oracles.py").read_bytes()),
        }
    (out_dir / "host_receipt.json").write_text(json.dumps(host_receipt, indent=2) + "\n", encoding="utf-8")

    manifest = build_replay_manifest(
        run_dir=out_dir,
        task_id=task["task_id"],
        model=model,
        provider=provider,
        decoding_config={
            "effort": effort,
            "temperature": temperature,
            "max_output_tokens": max_output_tokens,
            "logit_bias": logit_bias,
            "generation_id": gen_id,
        },
        host_receipt=host_receipt,
    )
    (out_dir / "replay_manifest.json").write_text(json.dumps(manifest.to_dict(), indent=2) + "\n", encoding="utf-8")
    return {
        "run_name": run_name,
        "task_id": task["task_id"],
        "provider": provider,
        "model": model,
        "generation_id": gen_id,
        "provider_status": meta["status"],
        "accepted": host_receipt["accepted"],
        "errors": host_receipt["errors"],
        "actual_microusd": actual_cost,
        "cost_source": cost_source,
        "elapsed_ms": meta["elapsed_ms"],
        "usage": meta["usage"],
    }


def run_static_gates() -> dict[str, Any]:
    """Run P0/P1 deterministic host gates: textbook audit, Thymus screening, WF56 operad catalog."""
    EVIDENCE_DIR.mkdir(parents=True, exist_ok=True)
    tb_audit = audit_textbook_definitions(PKG_ROOT.parent / "classical_computation_definitions.md")
    (EVIDENCE_DIR / "textbook_definition_audit.json").write_text(json.dumps(tb_audit, indent=2) + "\n", encoding="utf-8")

    thymus_batch = screen_all_candidates()
    (EVIDENCE_DIR / "thymus_screening_receipt.json").write_text(json.dumps(thymus_batch, indent=2) + "\n", encoding="utf-8")

    op_audit = audit_operad_catalog(YAML_DIR / "operad_catalog.yaml")
    (EVIDENCE_DIR / "operad_catalog_audit.json").write_text(json.dumps(op_audit, indent=2) + "\n", encoding="utf-8")
    return {"textbook_audit": tb_audit, "thymus": thymus_batch, "operad_catalog": op_audit}


def run_offline_replay_all() -> dict[str, Any]:
    """Replay every captured run directory in RUNS_DIR with zero network calls."""
    if not RUNS_DIR.exists():
        return {"replayed": 0, "all_verified": True, "results": []}
    results = []
    for sub in sorted(RUNS_DIR.iterdir()):
        if sub.is_dir() and (sub / "replay_manifest.json").exists():
            results.append(replay_run_directory(sub))
    all_ok = all(r.get("status") == "REPLAY_VERIFIED" for r in results)
    return {"replayed": len(results), "all_verified": all_ok, "results": results}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="WF_ZJHC_CLASSICAL_COMPUTATION CLI")
    parser.add_argument("--static-gates", action="store_true", help="Run textbook audit, Thymus selection, and WF56 operad gate.")
    parser.add_argument("--replay-all", action="store_true", help="Offline cryptographic replay of all runs in runs/.")
    args = parser.parse_args(argv)

    if args.static_gates:
        out = run_static_gates()
        print(json.dumps({"textbook_gaps": out["textbook_audit"]["smuggled_terms_detected"], "thymus_tolerated": out["thymus"]["tolerated_ids"], "thymus_retired": out["thymus"]["retired_ids"], "operad_ok": out["operad_catalog"]["all_checks_passed"]}, indent=2))
        return 0
    if args.replay_all:
        rep = run_offline_replay_all()
        print(json.dumps(rep, indent=2))
        return 0 if rep["all_verified"] else 1
    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

