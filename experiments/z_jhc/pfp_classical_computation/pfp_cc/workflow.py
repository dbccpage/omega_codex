"""Orchestrator CLI for WF_ZJHC_CLASSICAL_COMPUTATION (live execution and offline replay).

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

import yaml

from .canonical import canonical_json_bytes, extract_json_payload, sha256_bytes
from .immune import screen_all_candidates
from .operad_runner import audit_operad_catalog
from .oracles import (
    audit_textbook_definitions,
    evaluate_raw_reply,
)
from .prompt_family import (
    build_replay_manifest,
    replay_run_directory,
)
from .providers import BudgetLedger, call_provider, estimate_usage_microusd
from .transition_verifier import ResidualLedger

PKG_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PKG_ROOT.parents[2]
RUNS_DIR = PKG_ROOT / "runs"
EVIDENCE_DIR = PKG_ROOT / "evidence"
YAML_DIR = PKG_ROOT / "yaml"
FIXTURES_DIR = EVIDENCE_DIR / "replay_fixtures"


def load_yaml(path: Path) -> dict[str, Any]:
    return yaml.safe_load(path.read_text(encoding="utf-8"))


def assemble_prompt(
    template_path: Path,
    task: dict[str, Any],
    antibody_list: list[dict[str, str]] | None = None,
) -> tuple[str, str, dict[str, Any], int, str]:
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
    runs_dir: Path | None = None,
    residual_ledger: ResidualLedger | None = None,
) -> dict[str, Any]:
    """Render prompt, reserve pre-dispatch budget, publish run directory only after preflight, and grade."""
    base_runs = runs_dir if runs_dir is not None else RUNS_DIR
    out_dir = base_runs / run_name
    manifest_path = out_dir / "replay_manifest.json"
    if manifest_path.is_file():
        return replay_run_directory(out_dir)
    if out_dir.exists():
        has_dispatched = (
            (budget is not None and budget.has_attempt(run_name))
            or (out_dir / "raw_output.txt").exists()
            or (out_dir / "provider_meta.json").exists()
        )
        if has_dispatched:
            raise RuntimeError(
                f"Incomplete dispatched run directory {out_dir}; cannot retry automatically while prior dispatch liability/output exists"
            )

    sys_p, usr_p, schema_cfg, gen_id, fam_id = assemble_prompt(template_path, task, antibody_override)
    rendered = {
        "run_name": run_name,
        "task_id": task["task_id"],
        "task_kind": task.get("kind"),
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

    attempt_id = None
    if budget is not None:
        est_in = len(sys_p) + len(usr_p)
        if vector_store_ids:
            # Conservative multi-call retrieval estimate: up to 20 file_search calls & retrieved chunks.
            est_cost, _ = estimate_usage_microusd(
                model,
                {"input_tokens": max(est_in, 100_000), "output_tokens": max_output_tokens},
                file_search_calls=20,
            )
        else:
            est_cost, _ = estimate_usage_microusd(
                model,
                {"input_tokens": est_in, "output_tokens": max_output_tokens},
                file_search_calls=0,
            )
        attempt_id = budget.reserve(
            run_name=run_name,
            provider=provider,
            model=model,
            est_microusd=est_cost,
            reservation_is_bound=(not bool(vector_store_ids)),
        )

    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "rendered_prompt.json").write_text(json.dumps(rendered, indent=2) + "\n", encoding="utf-8")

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

    schema_obj = schema_cfg.get("schema") if isinstance(schema_cfg, dict) else None
    known_res = residual_ledger.known_fingerprints() if residual_ledger is not None else None
    host_receipt = evaluate_raw_reply(
        task["task_id"],
        raw_text,
        response_schema=schema_obj,
        task_kind=task.get("kind"),
        write_artifacts_dir=out_dir,
        known_residuals=known_res,
    )
    if (
        residual_ledger is not None
        and host_receipt.get("accepted")
        and host_receipt.get("terminal") == "TYPED_RESIDUAL"
        and (host_receipt.get("transition_meta") or {}).get("is_new_result") is True
    ):
        parsed_res = extract_json_payload(raw_text)
        res_block = parsed_res.get("missing_term_residual") if isinstance(parsed_res, dict) else None
        if isinstance(res_block, dict):
            residual_ledger.record_if_novel(
                run_name=run_name,
                prompt_digest=sha256_bytes(canonical_json_bytes(rendered)),
                residual_payload=res_block,
            )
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


def run_static_gates(receipts_dir: Path | None = None) -> dict[str, Any]:
    """Run P0/P1 deterministic host gates: lexical gap audit, Thymus selection, WF56 operad catalog."""
    out_dir = receipts_dir if receipts_dir is not None else EVIDENCE_DIR
    out_dir.mkdir(parents=True, exist_ok=True)
    tb_audit = audit_textbook_definitions(PKG_ROOT.parent / "classical_computation_definitions.md")
    (out_dir / "textbook_definition_audit.json").write_text(json.dumps(tb_audit, indent=2) + "\n", encoding="utf-8")

    thymus_batch = screen_all_candidates()
    (out_dir / "thymus_screening_receipt.json").write_text(json.dumps(thymus_batch, indent=2) + "\n", encoding="utf-8")

    op_audit = audit_operad_catalog(YAML_DIR / "operad_catalog.yaml")
    (out_dir / "operad_catalog_audit.json").write_text(json.dumps(op_audit, indent=2) + "\n", encoding="utf-8")
    return {"textbook_audit": tb_audit, "thymus": thymus_batch, "operad_catalog": op_audit}


def run_offline_replay_all(target_dir: Path | None = None) -> dict[str, Any]:
    """Replay every captured run directory in `target_dir` with zero network calls; never passes vacuously."""
    base = target_dir if target_dir is not None else RUNS_DIR
    if not base.exists():
        return {
            "replayed": 0,
            "all_verified": False,
            "status": "NO_LOCAL_RUNS_PRESENT",
            "target_dir": str(base),
            "results": [],
        }
    manifests = sorted(
        sub for sub in base.iterdir() if sub.is_dir() and (sub / "replay_manifest.json").exists()
    )
    if not manifests:
        return {
            "replayed": 0,
            "all_verified": False,
            "status": "NO_LOCAL_RUNS_PRESENT",
            "target_dir": str(base),
            "results": [],
        }
    results = [replay_run_directory(sub) for sub in manifests]
    all_ok = all(r.get("status") == "REPLAY_VERIFIED" for r in results)
    return {"replayed": len(results), "all_verified": all_ok, "status": "OK" if all_ok else "FAILED", "results": results}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="WF_ZJHC_CLASSICAL_COMPUTATION CLI")
    parser.add_argument("--static-gates", action="store_true", help="Run lexical audit, Thymus selection, and WF56 operad gate.")
    parser.add_argument("--replay-all", action="store_true", help="Offline cryptographic replay of all runs in runs/ (fails if empty).")
    parser.add_argument("--replay-fixtures", action="store_true", help="Offline replay of committed sanitized fixtures in evidence/replay_fixtures/.")
    args = parser.parse_args(argv)

    if args.static_gates:
        out = run_static_gates()
        print(json.dumps({"textbook_gaps": out["textbook_audit"]["smuggled_terms_detected"], "thymus_tolerated": out["thymus"]["tolerated_ids"], "thymus_retired": out["thymus"]["retired_ids"], "operad_ok": out["operad_catalog"]["all_checks_passed"]}, indent=2))
        return 0
    if args.replay_all:
        rep = run_offline_replay_all()
        print(json.dumps(rep, indent=2))
        return 0 if (rep["replayed"] > 0 and rep["all_verified"]) else 1
    if args.replay_fixtures:
        rep = run_offline_replay_all(FIXTURES_DIR)
        print(json.dumps(rep, indent=2))
        return 0 if (rep["replayed"] > 0 and rep["all_verified"]) else 1
    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
