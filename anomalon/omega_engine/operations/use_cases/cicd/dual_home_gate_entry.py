#!/usr/bin/env python3
"""Protected-locus entry for dual-home gates (Wave E landed on main).

AuthorityEffect: None.

This entry lives under anomalon/omega_engine/operations/use_cases/cicd/ (alongside local_ci), not
only under the pathspec PR branch's playpen tree. It:

  1. Invokes the playpen gate modules for measurement (object under judgment)
  2. Emits a hash-bound EvidenceOnly receipt binding base/head SHA, policy,
     evaluator digests, baseline digest, audited targets, and dependency set
  3. Ordinary PASS only when gate_admission == EVALUATOR_BOUND_TO_ANCHOR
     (controlling evaluator/policy digest matches origin/main). Candidate
     evaluator/policy is VERIFIER_RECEIPT_REQUIRED (or POLICY_MIGRATION_PROPOSAL
     with --policy-migration). BOOTSTRAP_ONLY is never ordinary PASS.

Post-merge hygiene (after PR #1971): normal runs must NOT pass
--allow-bootstrap. The emergency env OMEGA_DUAL_HOME_ALLOW_BOOTSTRAP=1 remains
human-only when the protected anchor is unavailable; it still does not mint
ordinary PASS.

A locally invoked playpen command alone is an auditor. This entry is what
local_ci step 12 runs so the check is on the protected merge path
(pre-push local_ci). GitHub Actions is disabled estate-wide; local_ci is the
live gate surface.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from pathlib import Path
from typing import Optional, Sequence


def _repo_root() -> Path:
    here = Path(__file__).resolve()
    # .../anomalon/omega_engine/operations/use_cases/cicd/this.py -> repo root is parents[3]
    for p in [here.parents[i] for i in range(2, 6)]:
        if (p / ".git").exists() or (p / "omega_engine").is_dir() and (
            p / "scripts"
        ).is_dir():
            return p
    return here.parents[3]


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Protected entry: Wave E dual-home EvidenceOnly gates"
    )
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--anchor-ref", default="origin/main")
    parser.add_argument(
        "--allow-bootstrap",
        action="store_true",
        help=(
            "Emergency only: allow measurement when origin/main has no dual-home "
            "baseline. Does not mint ordinary PASS (BOOTSTRAP_ONLY disposition)."
        ),
    )
    parser.add_argument(
        "--policy-migration",
        action="store_true",
        help=(
            "Typed policy-migration lane when evaluator/policy digests differ. "
            "Emits POLICY_MIGRATION_PROPOSAL; still not ordinary PASS."
        ),
    )
    args = parser.parse_args(list(argv) if argv is not None else None)

    root = _repo_root()
    docs_root = root / "omega_engine" / "research" / "ooutwire_docs"
    if not docs_root.is_dir():
        print(f"dual_home_gate_entry: FAIL missing playpen root {docs_root}", file=sys.stderr)
        return 1

    # Ensure playpen imports resolve
    docs_s = str(docs_root)
    if docs_s not in sys.path:
        sys.path.insert(0, docs_s)

    try:
        from universe_anomalonica.omega_engine.contracts.dual_home_gates import (
            run_all_gates,
        )
    except (ImportError, OSError, SyntaxError, ValueError, RuntimeError) as exc:
        print(f"dual_home_gate_entry: FAIL import: {exc}", file=sys.stderr)
        return 1

    allow = bool(args.allow_bootstrap) or os.environ.get(
        "OMEGA_DUAL_HOME_ALLOW_BOOTSTRAP"
    ) == "1"
    policy_migration = bool(args.policy_migration) or os.environ.get(
        "OMEGA_DUAL_HOME_POLICY_MIGRATION"
    ) == "1"

    result = run_all_gates(
        anchor_ref=args.anchor_ref,
        allow_bootstrap=allow,
        policy_migration=policy_migration,
        repo_root=root,
    )

    # Tag locus in receipt
    if isinstance(result.get("evidence_receipt"), dict):
        result["evidence_receipt"]["protected_entry"] = (
            "anomalon/omega_engine/operations/use_cases/cicd/dual_home_gate_entry.py"
        )
        result["evidence_receipt"]["entry_claim"] = (
            "cicd_entry_invoked; not playpen-only auditor CLI; "
            "ordinary PASS requires EVALUATOR_BOUND_TO_ANCHOR"
        )

    if args.json:
        json.dump(result, sys.stdout, indent=2)
        sys.stdout.write("\n")
    else:
        print(
            "dual_home_gate_entry: "
            + ("PASS" if result.get("ok") else "FAIL")
        )
        print(f"  gate_admission: {result.get('gate_admission')}")
        print(f"  admission_disposition: {result.get('admission_disposition')}")
        print(f"  measure_ok: {result.get('measure_ok')}")
        print(f"  admission_ok: {result.get('admission_ok')}")
        print(f"  wave: {result.get('wave')}")
        print(f"  wave_status: {result.get('wave_status') or result.get('wave_e_status')}")
        print(f"  prototype_status: {result.get('prototype_status')}")
        er = result.get("evidence_receipt") or {}
        print(f"  evaluator_locus: {er.get('evaluator_locus')}")
        print(f"  receipt_digest: {er.get('receipt_digest')}")
        for v in (result.get("violations") or [])[:20]:
            print(f"  - {v}")

    return 0 if result.get("ok") else 1


if __name__ == "__main__":
    raise SystemExit(main())
