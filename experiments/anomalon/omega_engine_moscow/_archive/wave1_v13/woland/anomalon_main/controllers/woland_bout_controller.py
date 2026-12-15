"""
woland_bout_controller.py
=========================

Controller for Woland Bout & Scene Execution.

AuthorityEffect: None.
Orchestrates CLI and API requests to execute Woland retinue scenes.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import replace
from pathlib import Path
from typing import Any, List, Optional

from omega_engine_woland.domain.debate.hella import (
    HellaDebateRole,
    HellaObjectionV1,
    normalize_protected_report_records,
)
from omega_engine_woland.domain.native import NativeOperationPort
from omega_engine_woland.domain.residual_algebra.scene_models import (
    SceneExecutionReceipt,
    WolandScene,
)
from omega_engine_woland.runtime import build_scene_use_case
from omega_engine_woland.use_cases.scenes.woland_bout_use_case import (
    WolandBoutUseCase,
)


class WolandBoutController:
    """
    Controller that routes CLI and program invocations to the WolandBoutUseCase.
    """

    def __init__(
        self, repo_root: Optional[Path] = None, *, use_case: WolandBoutUseCase | None = None
    ):
        self.use_case = (
            use_case if use_case is not None else build_scene_use_case(repo_root=repo_root)
        )

    def list_scenes(self) -> List[WolandScene]:
        """Lists all registered scenes in canonical scenes.yaml."""
        return self.use_case.load_scenes()

    def list_roles(self, scene_id: str | None = None) -> tuple[str, ...]:
        """Scene IDs are distinct from the live runtime's seat IDs."""
        scene = self.use_case.get_scene(scene_id) if scene_id is not None else None
        if scene_id is not None and scene is None:
            return ()
        return self.use_case.list_roles(scene)

    def route_inventory(self) -> dict:
        """Discover executable scene routes without running or licensing a scene."""
        return {
            "schema": "omega.woland.scene-routes.v1",
            "entrypoint": "omega_engine_woland.entrypoints.woland_retinue_cli",
            "mode": "diagnostic_scene",
            "authority_effect": "None",
            "required_roles": ["hella", "woland"],
            "required_stages": ["obstruction_valuation", "licensing_boundary"],
            "selection_scope": "scene operators; never live runtime seat authorization",
            "roles": list(self.list_roles()),
            "routes": ["--list", "--list-roles", "--routes", "--scene ID", "--all"],
            "scenes": [
                {"id": scene.id, "title": scene.title, "roles": list(self.list_roles(scene.id))}
                for scene in self.list_scenes()
            ],
        }

    @staticmethod
    def _bind_protected_scene_output(
        receipt: SceneExecutionReceipt, descent_request: Mapping[str, Any]
    ) -> Mapping[str, Any]:
        """Bind the screened request to the scene output being persisted.

        When the scene receipt carries report records (`carrier_out["report_records"]`, a list
        of `{record_id, report, readout}` or `{"records": [...]}`), they are set as the
        request's `protected_report_records` (overriding any caller-declared value). The Rust
        gate then refuses with `DESCENT_TASK_OUTPUT_MISMATCH` whenever the caller's
        `report_table` differs from those records, and derives the table from them when the
        task omits `report_table`. Scenes without report records are screened as submitted.
        """
        protected = receipt.carrier_out.get("report_records")
        if protected is None:
            return descent_request
        return {
            **dict(descent_request),
            "protected_report_records": normalize_protected_report_records(protected),
        }

    def _apply_scene_descent_gate(
        self,
        candidate_id: str,
        receipt: SceneExecutionReceipt,
        *,
        descent_request: Mapping[str, Any] | None,
        receipt_root: Path | str | None,
        native_port: NativeOperationPort | None,
        require_descent_gate: bool,
    ) -> tuple[SceneExecutionReceipt, bool]:
        """Screen a scene receipt through the authoritative Rust descent gate.

        Activation policy:
        - When `descent_request` is supplied OR `require_descent_gate=True`, mandatory
          Rust Stage A / Stage B screening runs before persistence. Any refusal,
          invalid envelope, request mismatch, protected-output mismatch, or missing
          required request fails closed and blocks `save_receipt`.
        - When both `descent_request is None` and `require_descent_gate=False`, legacy
          diagnostic scenes remain opt-in backwards compatible.
        """
        if descent_request is None:
            if require_descent_gate:
                raise ValueError(
                    "DESCENT_GATE_REQUIRED: descent_request is required when require_descent_gate=True"
                )
            return receipt, False

        try:
            bound_request = self._bind_protected_scene_output(receipt, descent_request)
        except ValueError as exc:
            carrier_out = dict(receipt.carrier_out)
            carrier_out["descent_gate"] = {
                "decision": "Refused",
                "summary_collapse_blocked": True,
                "error": f"DESCENT_TASK_OUTPUT_MISMATCH: {exc}",
                "authority_effect": "None",
            }
            carrier_out["summary_collapse_blocked"] = True
            return (
                replace(
                    receipt,
                    carrier_out=carrier_out,
                    licensing_verdict="DESCENT_GATE_BLOCKED",
                    licensing_token=None,
                ),
                True,
            )
        objection, decision = self.evaluate_descent_gate(
            candidate_id,
            bound_request,
            receipt_root=receipt_root,
            native_port=native_port,
        )
        blocked = bool(decision.get("summary_collapse_blocked", True)) or bool(objection.blocking)
        carrier_out = dict(receipt.carrier_out)
        carrier_out["descent_gate"] = decision
        carrier_out["summary_collapse_blocked"] = blocked
        if blocked:
            updated = replace(
                receipt,
                carrier_out=carrier_out,
                licensing_verdict="DESCENT_GATE_BLOCKED",
                licensing_token=None,
            )
            return updated, True
        return replace(receipt, carrier_out=carrier_out), False

    def run_scene(
        self,
        scene_id: str,
        save_receipt: bool = True,
        target_dir: Optional[Path] = None,
        *,
        selected_roles: Sequence[str] | None = None,
        descent_request: Mapping[str, Any] | None = None,
        receipt_root: Path | str | None = None,
        native_port: NativeOperationPort | None = None,
        require_descent_gate: bool = False,
    ) -> Optional[SceneExecutionReceipt]:
        """Executes a single scene by id and optionally persists receipts.

        Passing `descent_request` or `require_descent_gate=True` activates mandatory
        Rust descent-gate screening and blocks receipt persistence on any Stage A /
        Stage B refusal. Leaving both unset preserves legacy diagnostic scene behavior.
        """
        import time

        if require_descent_gate and descent_request is None:
            raise ValueError(
                "DESCENT_GATE_REQUIRED: descent_request is required when require_descent_gate=True"
            )

        scene = self.use_case.get_scene(scene_id)
        if scene is None:
            return None

        receipt = self.use_case.execute_scene(scene, selected_roles=selected_roles)
        receipt, blocked = self._apply_scene_descent_gate(
            f"scene:{scene_id}",
            receipt,
            descent_request=descent_request,
            receipt_root=receipt_root,
            native_port=native_port,
            require_descent_gate=require_descent_gate,
        )
        if save_receipt and not blocked:
            timestamp_str = time.strftime("%m%d%Y_%H%M%S")
            run_dir = target_dir or (
                self.use_case.intelligence_dir / f"{timestamp_str}_scene_{scene_id}"
            )
            self.use_case.save_receipt(receipt, target_dir=run_dir)
        return receipt

    def run_all(
        self,
        save_receipts: bool = True,
        target_dir: Optional[Path] = None,
        *,
        selected_roles: Sequence[str] | None = None,
        descent_request: Mapping[str, Any] | None = None,
        receipt_root: Path | str | None = None,
        native_port: NativeOperationPort | None = None,
        require_descent_gate: bool = False,
    ) -> List[SceneExecutionReceipt]:
        """Executes all 10 canonical scenes in sequence and optionally persists receipts.

        Passing `descent_request` or `require_descent_gate=True` activates mandatory
        Rust descent-gate screening before persisting any receipt.
        """
        import time

        if require_descent_gate and descent_request is None:
            raise ValueError(
                "DESCENT_GATE_REQUIRED: descent_request is required when require_descent_gate=True"
            )

        receipts = self.use_case.execute_all_scenes(selected_roles=selected_roles)
        screened: List[SceneExecutionReceipt] = []
        any_blocked = False
        for r in receipts:
            updated, blocked = self._apply_scene_descent_gate(
                f"scene:{r.scene_id}",
                r,
                descent_request=descent_request,
                receipt_root=receipt_root,
                native_port=native_port,
                require_descent_gate=require_descent_gate,
            )
            screened.append(updated)
            if blocked:
                any_blocked = True
        if save_receipts and not any_blocked:
            timestamp_str = time.strftime("%m%d%Y_%H%M%S")
            run_dir = target_dir or (
                self.use_case.intelligence_dir / f"{timestamp_str}_canonical_sequence"
            )
            for r in screened:
                self.use_case.save_receipt(r, target_dir=run_dir)
        return screened

    def run_all_scenes(
        self,
        save_receipts: bool = True,
        target_dir: Optional[Path] = None,
        *,
        selected_roles: Sequence[str] | None = None,
        descent_request: Mapping[str, Any] | None = None,
        receipt_root: Path | str | None = None,
        native_port: NativeOperationPort | None = None,
        require_descent_gate: bool = False,
    ) -> List[SceneExecutionReceipt]:
        """Alias for run_all."""
        return self.run_all(
            save_receipts=save_receipts,
            target_dir=target_dir,
            selected_roles=selected_roles,
            descent_request=descent_request,
            receipt_root=receipt_root,
            native_port=native_port,
            require_descent_gate=require_descent_gate,
        )

    def evaluate_descent_gate(
        self,
        candidate_id: str,
        descent_request: Mapping[str, Any],
        *,
        receipt_root: Path | str | None = None,
        native_port: NativeOperationPort | None = None,
    ) -> tuple[HellaObjectionV1, dict[str, Any]]:
        """Delegate summary-collapse descent screening to Hella over the Rust gate."""
        return HellaDebateRole().screen_summary_collapse(
            candidate_id,
            descent_request,
            receipt_root=receipt_root,
            native_port=native_port,
        )

    def run_obstruction_to_repair_cycle(
        self,
        descent_request: Mapping[str, Any],
        *,
        receipt_root: Path | str | None = None,
        native_port: NativeOperationPort | None = None,
    ) -> dict[str, Any]:
        """Delegate live obstruction-to-repair execution to Hella over the Rust gate."""
        return HellaDebateRole().run_obstruction_to_repair_cycle(
            descent_request,
            receipt_root=receipt_root,
            native_port=native_port,
        )
