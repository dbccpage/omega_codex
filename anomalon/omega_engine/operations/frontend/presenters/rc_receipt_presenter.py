"""RC Receipt presenter extracted from rc_receipt_cli.py. AuthorityEffect: None."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from anomalon.omega_engine.operations.use_cases.release.rc_gate_receipt import write_rc_receipt


class RcReceiptPresenter:
    @staticmethod
    def print_receipt_summary(receipt_dict: dict) -> None:
        """Print human-readable summary of release candidate measurement."""
        print("=" * 72)
        print(" OMEGA ENGINE RELEASE CANDIDATE MEASUREMENT (OEv1.0.0-rc.1)")
        print("=" * 72)
        print(f" Target Version     : {receipt_dict['target_version']}")
        print(f" HEAD Commit        : {receipt_dict['head_commit']}")
        print(f" Commit Timestamp   : {receipt_dict['commit_timestamp']}")
        print(f" Operator Status    : {receipt_dict['operator_acceptance']}")
        print(f" RC Ready Verdict   : {'GREEN (READY)' if receipt_dict['rc_ready'] else 'RED (BLOCKED)'}")
        print("-" * 72)

        print(" POLICY SURFACES (D1 Blockers):")
        for key, surf in sorted(receipt_dict["policy_surfaces"].items()):
            ready_tag = "[PASS]" if surf["ready"] else "[FAIL]"
            print(f"   {ready_tag} {key:16} ({surf['name']})")
            for g_id, g in surf["gates"].items():
                status_tag = f"[{g['status']}]"
                print(f"         {g_id}: {status_tag:10} {g['detail']}")

        print("-" * 72)
        print(" INFORMATIONAL SURFACES:")
        for key, surf in sorted(receipt_dict["informational_surfaces"].items()):
            ready_tag = "[PASS]" if surf["ready"] else "[FAIL]"
            print(f"   {ready_tag} {key:16} ({surf['name']})")
            for g_id, g in surf["gates"].items():
                status_tag = f"[{g['status']}]"
                print(f"         {g_id}: {status_tag:10} {g['detail']}")

        print("-" * 72)
        print(" LGGR GATE AUDIT:")
        lggr = receipt_dict["lggr_audit"]
        defect = lggr["lggr1_evaluator_defect"]
        print(f"   D1 Modes Covered   : {lggr['d1_failure_modes_covered']}")
        print(f"   Local-green/global-red: {defect.get('has_local_green_global_red')}")
        print(f"   Host confirmed     : {defect.get('host_confirmed')}")
        print(f"   Audit Passed       : {lggr['audit_passed']}")

        print("-" * 72)
        print(f" BLOCKER SUMMARY: {len(receipt_dict['blockers'])} blocker(s)")
        for b in receipt_dict["blockers"]:
            print(f"   • {b['surface']}: failed gates {b['failed_gates']}")

        print("=" * 72)

    @staticmethod
    def render_and_save(receipt: Any, output_path: Path | None, json_mode: bool) -> int:
        receipt_dict = receipt.to_dict()
        target_path, sidecar_path = write_rc_receipt(receipt, output_path)

        if json_mode:
            print(json.dumps(receipt_dict, indent=2, sort_keys=True))
        else:
            RcReceiptPresenter.print_receipt_summary(receipt_dict)
            print(f"\nEmitted receipt: {target_path}")
            print(f"Emitted digest : {sidecar_path}")

        return 0 if receipt.rc_ready else 1
