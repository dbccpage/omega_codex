"""Handoff and digestion triggers for paper review swarm.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import pathlib
import subprocess
import sys
from typing import Any, Dict, List, Optional

from .common import find_repo_root
from .models import SwarmReviewReceipt


def _get_cli():
    from .. import cli
    return cli


def trigger_autop_handoff(
    receipt_path: pathlib.Path,
    repo_root: Optional[pathlib.Path] = None,
    verbose: bool = False,
) -> Dict[str, Any]:
    root = repo_root or find_repo_root(receipt_path)
    candidates = [
        root / "anomalon/omega_engine/operads" / "skills" / "auto-oe-autop" / "scripts" / "orchestrate_autop.py",
        root / ".agents" / "skills" / "auto-oe-autop" / "scripts" / "orchestrate_autop.py",
    ]
    script = next((c for c in candidates if c.is_file()), candidates[0])
    if not script.is_file():
        return {
            "status": "SKIPPED",
            "reason": f"orchestrate_autop.py not found at {script}",
        }
    cli_mod = _get_cli()
    py_runner = cli_mod._get_python_runner()
    cmd = [*py_runner, str(script), "--receipt", str(receipt_path)]
    code, stdout, stderr = cli_mod._run_cmd(cmd, cwd=root, timeout=300)
    if code != 0:
        return {
            "status": "FAIL",
            "reason": f"AutoP failed (exit {code}): {stderr or stdout}",
        }
    receipt_file = root / "autop_receipt.json"
    return {
        "status": "PASS",
        "receipt": str(receipt_file),
        "output": stdout,
    }


def trigger_paper_review_digestion(
    receipt_path: pathlib.Path,
    repo_root: Optional[pathlib.Path] = None,
    farm: bool = True,
    verbose: bool = False,
) -> Dict[str, Any]:
    """Post-review dispatch hook: ingest review receipt into digest JSON-L and farm candidate antibodies into OEEIS."""
    root = repo_root or find_repo_root(receipt_path)
    if not receipt_path.is_file():
        return {
            "status": "FAIL",
            "reason": f"Review receipt not found at {receipt_path}",
        }

    try:
        from omega_engine_woland.use_cases.intelligence_digestion.paper_review_miner import (
            PaperReviewMiner,
        )
        miner = PaperReviewMiner(repo_root=root)
        result = miner.ingest_single_receipt(
            receipt_path=receipt_path,
            farm=farm,
        )
        if verbose:
            print(f"[paper_review:digestion] Digested {receipt_path.name} -> status: {result.get('status')}")
        return result
    except Exception as exc:
        return {
            "status": "FAIL",
            "reason": f"Paper review digestion failed: {exc}",
        }

