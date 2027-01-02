"""Orchestration pipeline (run_all) for paper review swarm.

AuthorityEffect: None.
"""

from __future__ import annotations

import datetime
import hashlib
import json
import os
import pathlib
import sys
from dataclasses import asdict
from typing import Any, Dict, List, Optional, Tuple

from .common import _configure_console_utf8, extract_paper_metadata, find_repo_root, resolve_paper_paths
from .handoff import trigger_autop_handoff, trigger_paper_review_digestion
from .models import StageResult, SwarmReviewReceipt


def _get_cli():
    from .. import cli
    return cli


def run_all(
    paper_path_input: str,
    output_path: Optional[str] = None,
    dev_only: bool = False,
    fuel: int = 3,
    verbose: bool = False,
    auto_rebuild: bool = True,
    farm: bool = False,
    digest: bool = True,
) -> SwarmReviewReceipt:
    paper_dir, monograph = resolve_paper_paths(paper_path_input)
    meta = extract_paper_metadata(monograph)

    now_utc = datetime.datetime.now(datetime.timezone.utc)
    review_id = f"SWARM_REV_{now_utc.strftime('%Y%m%d_%H%M%S')}"

    receipt = SwarmReviewReceipt(
        review_id=review_id,
        paper_id=meta.get("paper_id", paper_dir.name),
        paper_path=str(monograph),
        timestamp_utc=now_utc.isoformat(),
        authority_effect="None",
    )

    remaining_fuel = fuel
    round_index = 1
    while True:
        if verbose:
            print(f"[omega-paper-review-swarm] === Review Round {round_index} (Remaining Fuel: {remaining_fuel}) ===")

        cli_mod = _get_cli()
        # Execute stages sequentially
        st0 = cli_mod.run_stage_0(paper_dir, monograph)
        st1 = cli_mod.run_stage_1(paper_dir, monograph)
        st2 = cli_mod.run_stage_2(paper_dir)
        st3 = cli_mod.run_stage_3(paper_dir)
        st4 = cli_mod.run_stage_4(paper_dir, dev_only=dev_only)
        st5 = cli_mod.run_stage_5(paper_dir, monograph)
        st6 = cli_mod.run_stage_6(paper_dir, [st0, st1, st2, st3, st4, st5], verbose=verbose)

        receipt.stages = [st0, st1, st2, st3, st4, st5, st6]
        blocked_count = sum(1 for s in receipt.stages if s.status not in ("PASS", "NOT_APPLICABLE"))

        if blocked_count == 0:
            if verbose:
                print(f"[omega-paper-review-swarm] Convergence reached in Round {round_index}! All 7 stages passed.")
            break

        if auto_rebuild and remaining_fuel > 0:
            if verbose:
                print(f"[omega-paper-review-swarm] Round {round_index} encountered {blocked_count} blocked/failed stage(s). Initiating harmonization pass...")
            try:
                from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.paper_edition.rebuild import (
                    rebuild_package,
                )
                rebuild_res = rebuild_package(paper_dir, verbose=verbose)
                if verbose:
                    status_str = "SUCCESS" if rebuild_res.get("success") else "DEFECTS_PERSIST"
                    print(f"[omega-paper-review-swarm] Harmonization pass result: {status_str}")
            except Exception as exc:
                if verbose:
                    print(f"[omega-paper-review-swarm] Harmonization error: {exc}")
            remaining_fuel -= 1
            round_index += 1
            continue
        break

    total_errors = sum(len(s.errors) for s in receipt.stages)
    total_warnings = sum(len(s.warnings) for s in receipt.stages)
    blocked_count = sum(1 for s in receipt.stages if s.status not in ("PASS", "NOT_APPLICABLE"))

    if blocked_count > 0:
        receipt.overall_status = "NEEDS_REVISION"
        receipt.summary = {
            "verdict": "NOT READY FOR ZENODO REPUBLICATION",
            "stages_run": len(receipt.stages),
            "stages_passed": sum(1 for s in receipt.stages if s.status in ("PASS", "NOT_APPLICABLE")),
            "stages_blocked": blocked_count,
            "total_errors": total_errors,
            "total_warnings": total_warnings,
            "rounds_executed": round_index,
            "remediation_route": f"python -m omega_engine_applications.omega_codex_apps.codex_papers edition rebuild --paper-path {paper_dir}",
            "obstruction_report": {
                "status": "TERMINAL_OBSTRUCTION",
                "blocked_stages": [f"Stage {s.stage_index} ({s.stage_name})" for s in receipt.stages if s.status not in ("PASS", "NOT_APPLICABLE")],
                "unresolved_errors": [err for s in receipt.stages for err in s.errors],
                "required_work": (
                    "Automated review and harmonization exhausted fuel without resolving all gates. "
                    "The unresolved defects listed above require manual code/proof editing, algorithm redesign, "
                    "or further mathematical research before publication on Zenodo can proceed."
                ),
            },
        }
    else:
        receipt.overall_status = "PASS"
        receipt.summary = {
            "verdict": "LOCAL PIPELINE PASSED; INDEPENDENT REPUBLICATION REVIEW REQUIRED",
            "stages_run": len(receipt.stages),
            "stages_passed": len(receipt.stages),
            "stages_blocked": 0,
            "total_errors": 0,
            "total_warnings": total_warnings,
            "rounds_executed": round_index,
            "remediation_route": f"python -m omega_engine_applications.omega_codex_apps.codex_papers edition rebuild --paper-path {paper_dir}",
        }

    if output_path:
        out_p = pathlib.Path(output_path).resolve()
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(asdict(receipt), indent=2), encoding="utf-8")
        if verbose:
            print(f"[omega-paper-review-swarm] Receipt written to {out_p}")

        if digest:
            try:
                digestion_res = trigger_paper_review_digestion(
                    out_p,
                    repo_root=find_repo_root(out_p),
                    farm=farm,
                    verbose=verbose,
                )
                if verbose:
                    print(f"[omega-paper-review-swarm] Post-review digestion status: {digestion_res.get('status')}")
            except Exception as d_exc:
                if verbose:
                    print(f"[omega-paper-review-swarm] Post-review digestion warning: {d_exc}")
    elif farm:
        try:
            with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as tmp_f:
                tmp_f.write(json.dumps(asdict(receipt), indent=2))
                tmp_p = pathlib.Path(tmp_f.name)
            digestion_res = trigger_paper_review_digestion(
                tmp_p,
                repo_root=find_repo_root(paper_dir),
                farm=True,
                verbose=verbose,
            )
            if verbose:
                print(f"[omega-paper-review-swarm] Post-review digestion status: {digestion_res.get('status')}")
        except Exception as d_exc:
            if verbose:
                print(f"[omega-paper-review-swarm] Post-review digestion warning: {d_exc}")
        finally:
            try:
                tmp_p.unlink(missing_ok=True)
            except Exception:
                pass

    return receipt

