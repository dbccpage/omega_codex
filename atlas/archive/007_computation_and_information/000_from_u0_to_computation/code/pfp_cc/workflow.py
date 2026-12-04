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
    revalidate_run_directory,
)
from .providers import BudgetLedger, call_provider, estimate_usage_microusd
from .transition_verifier import ResidualLedger

REPO_ROOT = Path(__file__).resolve().parents[6]
PKG_ROOT = REPO_ROOT / "atlas" / "archive" / "007_computation_and_information" / "000_from_u0_to_computation" / "docs" / "pfp_classical_computation"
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

    # Validate residual ledger integrity before reserving budget, creating run dir, or calling provider.
    if residual_ledger is not None:
        residual_ledger.known_fingerprints()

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
            est_cost, est_source = estimate_usage_microusd(
                model,
                {"input_tokens": max(est_in, 100_000), "output_tokens": max_output_tokens},
                file_search_calls=20,
            )
        else:
            est_cost, est_source = estimate_usage_microusd(
                model,
                {"input_tokens": est_in, "output_tokens": max_output_tokens},
                file_search_calls=0,
            )
        preflight_est = est_cost if est_source == "PUBLISHED_RATE_UPPER_BOUND" else None
        attempt_id = budget.reserve(
            run_name=run_name,
            provider=provider,
            model=model,
            est_microusd=preflight_est,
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
    if known_res is not None:
        (out_dir / "residual_context.json").write_bytes(canonical_json_bytes(known_res) + b"\n")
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


def run_static_gates(
    receipts_dir: Path | None = None,
    *,
    evidence_dir: Path | None = None,
    catalog_path: Path | None = None,
) -> dict[str, Any]:
    """Run P0/P1 deterministic host gates: lexical gap audit, Thymus selection, WF56 operad catalog."""
    out_dir = receipts_dir if receipts_dir is not None else (evidence_dir if evidence_dir is not None else EVIDENCE_DIR)
    out_dir.mkdir(parents=True, exist_ok=True)
    tb_audit = audit_textbook_definitions(PKG_ROOT.parents[1] / "papers" / "classical_computation_definitions.md")
    (out_dir / "textbook_definition_audit.json").write_text(json.dumps(tb_audit, indent=2) + "\n", encoding="utf-8")

    thymus_batch = screen_all_candidates()
    (out_dir / "thymus_screening_receipt.json").write_text(json.dumps(thymus_batch, indent=2) + "\n", encoding="utf-8")

    cat_path = catalog_path if catalog_path is not None else (YAML_DIR / "operad_catalog.yaml")
    op_audit = audit_operad_catalog(cat_path)
    (out_dir / "operad_catalog_audit.json").write_text(json.dumps(op_audit, indent=2) + "\n", encoding="utf-8")
    thymus_ok = (
        "AB_OVERBROAD_TRUE_BAN_AUTOIMMUNE" in thymus_batch.get("retired_ids", [])
        and bool(thymus_batch.get("tolerated_ids"))
    )
    all_ok = bool(op_audit.get("all_checks_passed")) and thymus_ok
    return {
        "textbook_audit": tb_audit,
        "thymus": thymus_batch,
        "operad_catalog": op_audit,
        "all_static_gates_passed": all_ok,
    }


def run_offline_replay_all(target_dir: Path | None = None) -> dict[str, Any]:
    """Replay every captured run directory under `target_dir` recursively with zero network calls; never passes vacuously."""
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
        p.parent
        for p in base.rglob("replay_manifest.json")
        if not any(part.startswith(".") for part in p.relative_to(base).parts)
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
    return {
        "replayed": len(results),
        "all_verified": all_ok,
        "status": "OK" if all_ok else "FAILED",
        "target_dir": str(base),
        "results": results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="WF_ZJHC_CLASSICAL_COMPUTATION CLI")
    parser.add_argument("--static-gates", action="store_true", help="Run lexical audit, Thymus selection, and WF56 operad gate.")
    parser.add_argument("--catalog-path", type=str, default=None, help="Optional operad catalog YAML path for --static-gates.")
    parser.add_argument("--receipts-dir", type=str, default=None, help="Optional output directory for --static-gates receipts.")
    parser.add_argument("--evidence-dir", type=str, default=None, help="Alias for --receipts-dir.")
    parser.add_argument("--replay-all", action="store_true", help="Offline cryptographic replay of all runs in runs/ (fails if empty).")
    parser.add_argument("--campaign-id", type=str, default=None, help="Restrict --replay-all to runs/campaigns/<campaign-id>/runs.")
    parser.add_argument("--runs-dir", type=str, default=None, help="Explicit directory for --replay-all.")
    parser.add_argument("--replay-fixtures", action="store_true", help="Offline replay of committed sanitized fixtures in evidence/replay_fixtures/.")
    parser.add_argument("--revalidate-fixtures", action="store_true", help="Explicitly revalidate immutable fixtures with the current verifier, preserving old receipts.")
    args = parser.parse_args(argv)

    if args.static_gates:
        out = run_static_gates(
            receipts_dir=Path(args.receipts_dir) if args.receipts_dir else None,
            evidence_dir=Path(args.evidence_dir) if args.evidence_dir else None,
            catalog_path=Path(args.catalog_path) if args.catalog_path else None,
        )
        print(
            json.dumps(
                {
                    "textbook_gaps": out["textbook_audit"]["smuggled_terms_detected"],
                    "thymus_tolerated": out["thymus"]["tolerated_ids"],
                    "thymus_retired": out["thymus"]["retired_ids"],
                    "operad_ok": out["operad_catalog"]["all_checks_passed"],
                    "all_static_gates_passed": out["all_static_gates_passed"],
                },
                indent=2,
            )
        )
        return 0 if out["all_static_gates_passed"] else 1
    if args.replay_all:
        if args.runs_dir:
            target = Path(args.runs_dir)
        elif args.campaign_id:
            target = RUNS_DIR / "campaigns" / args.campaign_id / "runs"
        else:
            target = RUNS_DIR
        rep = run_offline_replay_all(target)
        print(json.dumps(rep, indent=2))
        return 0 if (rep["replayed"] > 0 and rep["all_verified"]) else 1
    if args.revalidate_fixtures:
        manifests = sorted(FIXTURES_DIR.rglob("replay_manifest.json"))
        results = [revalidate_run_directory(p.parent) for p in manifests]
        consistent = bool(results) and all(
            r.get("status") == "REVALIDATED" and r.get("verdict_changed") is False
            for r in results
        )
        print(json.dumps({"revalidated": len(results), "all_verdicts_preserved": consistent, "results": results}, indent=2))
        return 0 if consistent else 1
    if args.replay_fixtures:
        rep = run_offline_replay_all(FIXTURES_DIR)
        print(json.dumps(rep, indent=2))
        return 0 if (rep["replayed"] > 0 and rep["all_verified"]) else 1
    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
