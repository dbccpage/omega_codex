"""CliView presenter extracted from local_ci_cli.py. AuthorityEffect: None."""

from __future__ import annotations

import json
from typing import Any, Dict

from anomalon.omega_engine.operations.controllers.cicd_controller import (
    CicdController,
)
from anomalon.omega_engine.operations.domain.cicd import (
    active_gate_specs,
    get_local_ci_serializer,
    quarantined_gate_specs,
)


class CliView:
    @staticmethod
    def render_json(response: Dict[str, Any]) -> str:
        return json.dumps(response, indent=2)

    @staticmethod
    def render_evaluate_results(response: Dict[str, Any], json_mode: bool = False) -> str:
        if json_mode:
            return CliView.render_json(response)
        if response.get("status") != "SUCCESS":
            error = response.get("error", {})
            return (
                f"\n[oecicd] ❌ Gate Execution Refused/Failed:\n"
                f"  Code   : {error.get('code')}\n"
                f"  Message: {error.get('message')}\n"
            )
        verdict = response.get("verdict")
        catalog_sha = response.get("gate_catalog_sha256")
        results = response.get("results", [])
        lines = [
            "\n" + "=" * 70,
            " OECICD GATE EVALUATION RESULTS",
            "=" * 70,
            f" Verdict              : {verdict}",
            f" Gate Catalog SHA256  : {catalog_sha}",
            f" Total Gates Executed : {len(results)}",
            "-" * 70,
            f"{'Gate ID':<40} | {'Status':<10} | {'Duration (ms)'}",
            "-" * 70,
        ]
        for res in results:
            gate_id = res.get("gate_id", "")
            status = res.get("status", "")
            duration = res.get("duration_ms", 0)
            status_icon = "✅" if status == "PASS" else "❌"
            lines.append(f"{gate_id:<40} | {status_icon} {status:<7} | {duration:>7} ms")
        lines.append("=" * 70 + "\n")
        return "\n".join(lines)

    @staticmethod
    def render_catalog(response: Dict[str, Any], json_mode: bool = False) -> str:
        if json_mode:
            return CliView.render_json(response)
        lines = [
            "\n" + "=" * 70,
            " OECICD GATE CATALOG V3",
            "=" * 70,
            f" Catalog SHA256     : {response.get('gate_catalog_sha256')}",
            f" Active Gates       : {response.get('active_gates_count')}",
            f" Quarantined Gates  : {response.get('quarantined_gates_count')}",
            "-" * 70,
            " ACTIVE GATES:",
        ]
        for g in response.get("active_gates", []):
            lines.append(
                f"   • {g.get('gate_id'):<38} [{g.get('disposition')}] (timeout: {g.get('timeout_seconds')}s)"
            )
        lines.append("\n QUARANTINED GATES:")
        for g in response.get("quarantined_gates", []):
            lines.append(f"   • {g.get('gate_id'):<38} [QUARANTINED]")
        lines.append("=" * 70 + "\n")
        return "\n".join(lines)

    @staticmethod
    def _emit_catalog(args: Any, catalog_sha: str) -> int:
        from anomalon.omega_engine.operations.infrastructure.cicd.gate_catalog_loader import (
            ensure_gate_catalog,
        )

        ensure_gate_catalog()
        active, quarantined = active_gate_specs(), quarantined_gate_specs()
        cat_info = {
            "gate_catalog_sha256": catalog_sha,
            "active_gates_count": len(active),
            "quarantined_gates_count": len(quarantined),
            "active_gates": [
                {
                    "gate_id": g.gate_id,
                    "disposition": g.disposition.value,
                    "timeout_seconds": g.timeout_seconds,
                }
                for g in active
            ],
            "quarantined_gates": [{"gate_id": g.gate_id} for g in quarantined],
        }
        print(CliView.render_catalog(cat_info, json_mode=args.json))
        return 0

    @staticmethod
    def _append_error_lines(lines: list[str], errors: list[Any]) -> None:
        if not errors:
            return
        lines.append("\n Errors:")
        for err in errors:
            lines.append(f"   • ❌ {err}")

    @staticmethod
    def _pass_exit(status: Any) -> int:
        return 0 if status == "PASS" else 1

    @staticmethod
    def _emit_checklist(args: Any) -> int:
        receipt_data = CicdController().run_republication_checklist_gate()
        if args.json:
            print(CliView.render_json(receipt_data))
            return CliView._pass_exit(receipt_data.get("status"))
        status = receipt_data.get("status")
        status_icon = "✅" if status == "PASS" else "❌"
        lines = [
            "\n" + "=" * 70,
            " OECICD OPTIONAL GATE: REPUBLICATION CHECKLIST",
            "=" * 70,
            f" Status               : {status_icon} {status}",
            f" Schema Version       : {receipt_data.get('schema_version')}",
            f" Channels Verified    : {receipt_data.get('total_channels')} / 9",
            f" Checks Verified      : {receipt_data.get('total_checks')} / 52",
            f" Dual-Home Parity     : {'✅ PASS' if receipt_data.get('parity_verified') else '❌ FAIL'}",
            f" Runtime Bindings     : {'✅ PASS' if receipt_data.get('runtime_binding_verified') else '❌ FAIL'}",
            f" AuthorityEffect      : {receipt_data.get('authority_effect')}",
        ]
        CliView._append_error_lines(lines, receipt_data.get("errors", []))
        lines.append("=" * 70 + "\n")
        print("\n".join(lines))
        return CliView._pass_exit(status)

    @staticmethod
    def _emit_gate_evaluation(args: Any) -> int:
        try:
            receipt, results = CicdController().run_local_ci(
                base_oid=args.base,
                head_oid=args.head,
                output_receipt_path=args.output,
                pre_clean_teamwork=args.pre_clean_teamwork,
            )
        except RuntimeError as err:
            if "PRE_CLEAN_HARVEST_GATE_FAILED" in str(err):
                print(f"\n[oecicd] ❌ Pre-clean harvest gate refused clearing or failed: {err}\n")
                return 1
            raise
        res_data = {
            "status": "SUCCESS",
            "verdict": receipt.verdict.value,
            "gate_catalog_sha256": receipt.gate_catalog_sha256,
            "results": [
                {
                    "gate_id": r.gate_id,
                    "status": r.status.value,
                    "duration_ms": r.duration_ms,
                    "detail": r.detail,
                }
                for r in results
            ],
        }
        print(CliView.render_evaluate_results(res_data, json_mode=args.json))
        return 0 if "PASS" in receipt.verdict.value else 1

    @staticmethod
    def _emit_code_scoring(args: Any) -> int:
        enforce = getattr(args, "enforce_code_scoring", False)
        receipt_data = CicdController().run_code_scoring_evaluator(enforce=enforce)
        if args.json:
            print(CliView.render_json(receipt_data))
            return CliView._pass_exit(receipt_data.get("status"))
        status = receipt_data.get("status")
        status_icon = "✅" if status == "PASS" else "❌"
        lines = [
            "\n" + "=" * 70,
            " OECICD OPTIONAL GATE: CODE SCORING RUBRIC (SCORING.MD)",
            "=" * 70,
            f" Status               : {status_icon} {status}",
            f" Operational Mode     : {receipt_data.get('operational_status')}",
            f" Files Evaluated      : {receipt_data.get('files_evaluated')}",
            f" Execution Time       : {receipt_data.get('execution_time_sec')}s",
            f" AuthorityEffect      : {receipt_data.get('authority_effect')}",
            "=" * 70 + "\n",
        ]
        if not receipt_data.get("enforced", False):
            lines.append("[NOTICE] Code scoring gate is in STANDBY_OFF mode. Results are advisory only.")
        print("\n".join(lines))
        return CliView._pass_exit(status)

    @staticmethod
    def run_cli_flow(args: Any) -> int:
        if args.catalog:
            catalog_sha = get_local_ci_serializer().canonical_gate_catalog_sha256()
            return CliView._emit_catalog(args, catalog_sha)
        if getattr(args, "checklist_gate", False):
            return CliView._emit_checklist(args)
        if getattr(args, "code_scoring_gate", False):
            return CliView._emit_code_scoring(args)
        return CliView._emit_gate_evaluation(args)
