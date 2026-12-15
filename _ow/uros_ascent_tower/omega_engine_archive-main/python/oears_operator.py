"""
--- yaml
title: oears_operator_adapter
file_name: oears_operator.py
file_location: omega_engine_py/omega_factory_interfaces/adapters
status: Goo
invariance_level: Tier 3
logic_system: EPIC-ORT-OEARS-SCALE-004 / S1 operator adapter over AuthorizationReceipt
substrate: Python
---

Bind FactoryOperator to oears_host.authorization.AuthorizationReceipt.issue.

Does not apply package diffs. Does not mint AuthorityEffect.
"""

from __future__ import annotations

from typing import Any, Mapping

from omega_factory_interfaces.operator import (
    INTERFACE_ID,
    OperatorCommand,
    OperatorDecisionRecord,
)
from omega_factory_interfaces.types import (
    S1_RESIDUAL_OPEN_IDS,
    FactoryInterfaceError,
    InterfaceReceipt,
    merge_residual_ids,
)


class OearsOperatorAdapter:
    """FactoryOperator over oears_host.authorization.AuthorizationReceipt.

    applied is always False at this surface — APPLY remains host merge_apply path.
    """

    def issue(self, command: OperatorCommand) -> OperatorDecisionRecord:
        # Local validation (agents, hashes) before host call.
        try:
            from oears_host.authorization import (
                AuthorizationError,
                AuthorizationReceipt,
            )
        except ImportError as exc:  # pragma: no cover - env misconfig
            raise FactoryInterfaceError(
                f"oears_host.authorization unavailable: {exc}"
            ) from exc

        try:
            receipt = AuthorizationReceipt.issue(
                job_id=command.job_id,
                operator_id=command.operator_id,
                decision=command.decision,  # type: ignore[arg-type]
                proposal_hash=command.proposal_hash,
                pre_tree_hash=command.pre_tree_hash,
                note=command.note,
            )
        except AuthorizationError as exc:
            raise FactoryInterfaceError(str(exc)) from exc

        host_dict: Mapping[str, Any] = receipt.to_dict()
        residuals = merge_residual_ids(
            S1_RESIDUAL_OPEN_IDS,
            ("OEARS-SCALE-004-OPERATOR-NO-AUTO-APPLY",),
        )
        return OperatorDecisionRecord(
            command=command,
            status="HOST_RECEIPT_ISSUED",
            result_token=receipt.result_token,
            residual_open_ids=residuals,
            host_receipt=host_dict,
            applied=False,
        )

    def describe(self) -> InterfaceReceipt:
        return InterfaceReceipt(
            interface_id=INTERFACE_ID,
            surface="OearsOperatorAdapter",
            status="STUB_READY",
            residual_open_ids=merge_residual_ids(
                S1_RESIDUAL_OPEN_IDS,
                ("OEARS-SCALE-004-OPERATOR-NO-AUTO-APPLY",),
            ),
            notes=(
                "Binds AuthorizationReceipt.issue only",
                "applied always False — no merge_apply",
                "Agents cannot self-authorize",
            ),
            payload={"bind": "oears_host.authorization.AuthorizationReceipt.issue"},
        )


def default_oears_operator() -> OearsOperatorAdapter:
    return OearsOperatorAdapter()
