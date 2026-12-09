"""
cicd_controller.py
==================

Unified Controller orchestrating Local CI executions, gate resolutions, receipt verifications,
and MVC API actions for the Anomalon CI/CD Verification Suite.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/controllers/cicd_controller.py
Claim: urn:omega:operations:cicd_controller:v1
Scope fence: Coordinates gate execution and receipts; creates no release authority and never bypasses compiled gates.
"""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path
from typing import Any

from pydantic import ValidationError

from anomalon.omega_engine.operations.domain.cicd import (
    GateResult,
    LocalCiExecutionReceiptV3,
    LocalCiReceiptError,
    LocalCiRunnerProtocol,
    LocalCiVerificationInputsV1,
    ReceiptSinkProtocol,
    active_gate_specs,
    quarantined_gate_specs,
)
from anomalon.omega_engine.operations.infrastructure.cicd import (
    AtomicReceiptSink,
    CiExecutionContext,
    ExecutionContextConfig,
    canonical_gate_catalog_sha256,
    ensure_gate_catalog,
    load_local_ci_receipt,
    parse_local_ci_receipt_bytes,
)
from anomalon.omega_engine.operations.use_cases.cicd import verify_local_ci_receipt

_CONTROLLER_RUNTIME_ERRORS = (
    OSError,
    RuntimeError,
    ValueError,
    TypeError,
    LookupError,
    ValidationError,
)


def _refused_eval_payload(error: LocalCiReceiptError) -> dict[str, Any]:
    return {
        "status": "REFUSED",
        "verdict": "FAIL",
        "gate_catalog_sha256": None,
        "results_sha256": None,
        "receipt": None,
        "results": [],
        "error": {
            "code": (
                error.code.value
                if hasattr(error.code, "value")
                else str(error.code)
            ),
            "message": error.message,
        },
    }


def _error_eval_payload(error: BaseException) -> dict[str, Any]:
    return {
        "status": "ERROR",
        "verdict": "FAIL",
        "gate_catalog_sha256": None,
        "results_sha256": None,
        "receipt": None,
        "results": [],
        "error": str(error),
    }


class CicdController:
    """Unified controller mediating local CI gate workflows, receipt production, and API actions."""

    def __init__(
        self,
        repo_root: Path | None = None,
        execution_context: LocalCiRunnerProtocol | None = None,
        *,
        runner: LocalCiRunnerProtocol | None = None,
        receipt_sink: ReceiptSinkProtocol | None = None,
    ) -> None:
        resolved_runner = runner or execution_context
        self.context: LocalCiRunnerProtocol = resolved_runner or CiExecutionContext(
            ExecutionContextConfig(repo_root=repo_root or Path.cwd())
        )
        self.receipt_sink: ReceiptSinkProtocol = receipt_sink or AtomicReceiptSink()

    def run_local_ci(
        self,
        base_oid: str | None = None,
        head_oid: str | None = None,
        output_receipt_path: Path | str | None = None,
        pre_clean_teamwork: bool = False,
    ) -> tuple[LocalCiExecutionReceiptV3, tuple[GateResult, ...]]:
        """Execute all active gates, construct receipt, and optionally write atomic report."""
        if pre_clean_teamwork:
            from anomalon.omega_engine.operads.frontend.cli.harvest_cli import run_harvest_cli

            exit_code = run_harvest_cli(["pre-clean-teamwork", "--clear-after"])
            if exit_code != 0:
                raise RuntimeError(
                    "PRE_CLEAN_HARVEST_GATE_FAILED: Ingestion incomplete or verification refused."
                )

        receipt, results = self.context.run_all_active_gates(
            base_oid=base_oid, head_oid=head_oid
        )
        if output_receipt_path:
            self.receipt_sink.write_receipt(receipt, Path(output_receipt_path))
        return receipt, results

    def verify_receipt(
        self,
        receipt_path: Path | str,
        expected_head: str,
        expected_main: str,
        nonce: str,
        verification_inputs: LocalCiVerificationInputsV1,
    ) -> LocalCiExecutionReceiptV3:
        """Verify an on-disk receipt against externally supplied bindings."""
        receipt = load_local_ci_receipt(Path(receipt_path))
        return verify_local_ci_receipt(
            receipt=receipt,
            expected_head=expected_head,
            expected_main=expected_main,
            nonce=nonce,
            verification_inputs=verification_inputs,
        )

    def api_evaluate_gates(self, request: dict[str, Any]) -> dict[str, Any]:
        """API Action: Run active gates in Execution Context and return receipt + evaluation."""
        try:
            receipt, results = self.context.run_all_active_gates(
                base_oid=request.get("base_oid"),
                head_oid=request.get("head_oid"),
            )
            return {
                "status": "SUCCESS",
                "verdict": receipt.verdict.value,
                "gate_catalog_sha256": receipt.gate_catalog_sha256,
                "results_sha256": receipt.results_sha256,
                "receipt": receipt.model_dump(mode="json", by_alias=True),
                "results": [
                    r.model_dump(mode="json", by_alias=True) for r in results
                ],
                "error": None,
            }
        except LocalCiReceiptError as err:
            return _refused_eval_payload(err)
        except _CONTROLLER_RUNTIME_ERRORS as err:
            return _error_eval_payload(err)

    def api_get_status(self, request: dict[str, Any] | None = None) -> dict[str, Any]:
        """API Action: Return application status and catalog digest."""
        del request
        return {
            "status": "HEALTHY",
            "app_id": "anomalon.omega_engine.operations.use_cases.cicd",
            "catalog_digest": canonical_gate_catalog_sha256(),
        }

    def api_inspect_catalog(
        self, request: dict[str, Any] | None = None
    ) -> dict[str, Any]:
        """API Action: Inspect active and quarantined gate definitions and catalog hash."""
        del request
        ensure_gate_catalog()
        active = active_gate_specs()
        quarantined = quarantined_gate_specs()
        return {
            "status": "SUCCESS",
            "gate_catalog_sha256": canonical_gate_catalog_sha256(),
            "active_gates_count": len(active),
            "quarantined_gates_count": len(quarantined),
            "active_gates": [
                {
                    "gate_id": g.gate_id,
                    "disposition": g.disposition.value,
                    "timeout_seconds": g.timeout_seconds,
                    "route": g.route.runner_kind,
                }
                for g in active
            ],
            "quarantined_gates": [{"gate_id": g.gate_id} for g in quarantined],
        }

    def api_verify_receipt(self, request: dict[str, Any]) -> dict[str, Any]:
        """API Action: Verify on-disk receipt payload against expected context bindings."""
        receipt_path_raw = request.get("receipt_path")
        expected_head = request.get("expected_head")
        expected_main = request.get("expected_main")
        nonce = request.get("nonce")
        inputs_raw = request.get("verification_inputs", {})
        if not (receipt_path_raw and expected_head and expected_main and nonce):
            return {
                "status": "ERROR",
                "is_valid": False,
                "error": "Missing required verification parameter(s).",
            }
        try:
            verification_inputs = LocalCiVerificationInputsV1.model_validate(
                inputs_raw
            )
            verified_receipt = self.verify_receipt(
                receipt_path=Path(receipt_path_raw),
                expected_head=expected_head,
                expected_main=expected_main,
                nonce=nonce,
                verification_inputs=verification_inputs,
            )
            return {
                "status": "SUCCESS",
                "is_valid": True,
                "verdict": verified_receipt.verdict.value,
                "receipt": verified_receipt.model_dump(mode="json", by_alias=True),
                "error": None,
            }
        except LocalCiReceiptError as err:
            return {
                "status": "REJECTED",
                "is_valid": False,
                "error_code": (
                    err.code.value if hasattr(err.code, "value") else str(err.code)
                ),
                "error": err.message,
            }
        except _CONTROLLER_RUNTIME_ERRORS as err:
            return {"status": "ERROR", "is_valid": False, "error": str(err)}

    def api_get_catalog_info(self) -> dict[str, Any]:
        """API Action: Return static active gate definitions and catalog hash."""
        return self.api_inspect_catalog()

    def api_parse_receipt(self, raw_bytes: bytes) -> dict[str, Any]:
        """API Action: Parse raw receipt byte payload into domain model."""
        try:
            receipt = parse_local_ci_receipt_bytes(raw_bytes)
            return {
                "status": "SUCCESS",
                "receipt": receipt.model_dump(mode="json", by_alias=True),
                "error": None,
            }
        except (LocalCiReceiptError, *_CONTROLLER_RUNTIME_ERRORS) as err:
            return {"status": "ERROR", "receipt": None, "error": str(err)}

    def run_republication_checklist_gate(self) -> dict[str, Any]:
        """Optional gate: Execute republication checklist validation."""
        from anomalon.omega_engine.operations.use_cases.cicd.republication_checklist_gate import (
            evaluate_checklist_gate,
        )

        return evaluate_checklist_gate().to_dict()

    def run_receipt_truth_gate(
        self, argv: Sequence[str] | None = None
    ) -> int:
        """Optional manual diagnostics: run receipt-truth CLI workflow."""
        from anomalon.omega_engine.operations.controllers.receipt_truth_gate_cli import (
            main as run_truth_cli,
        )

        return run_truth_cli(argv)

    def run_code_scoring_evaluator(
        self,
        paths: Any = None,
        enforce: bool = False,
        min_grade: str | None = None,
    ) -> dict[str, Any]:
        """Optional/advisory gate: Execute code scoring evaluation rubric."""
        from anomalon.omega_engine.operations.use_cases.cicd.code_scoring_evaluator import (
            evaluate_scoring_rubric,
        )

        target_paths = [Path(p) for p in paths] if paths else [Path("SCORING.md")]
        receipt = evaluate_scoring_rubric(
            target_paths=target_paths,
            enforced=enforce,
            min_required_grade=min_grade,
        )
        return receipt.to_dict()


# Aliases for backward compatibility
CicdVerificationController = CicdController
LocalCiController = CicdController
