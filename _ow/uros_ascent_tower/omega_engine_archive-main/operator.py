"""
--- yaml
title: omega_factory_interfaces_operator
file_name: operator.py
file_location: omega_engine_py/omega_factory_interfaces
status: Goo
invariance_level: Tier 3
logic_system: EPIC-ORT-OEARS-SCALE-004 / S1 operator interface
substrate: Python
---

Operator factory interface: human/host command surface (ACCEPT, HOLD, REJECT).

AuthorityEffect: None. Agents cannot self-authorize.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Literal, Mapping, Optional, Protocol, runtime_checkable

from omega_factory_interfaces.types import (
    AUTHORITY_EFFECT,
    S1_RESIDUAL_OPEN_IDS,
    FactoryInterfaceError,
    InterfaceReceipt,
    assert_authority_none,
    merge_residual_ids,
)

INTERFACE_ID = "operator"

OperatorDecision = Literal["ACCEPT", "REJECT", "HOLD"]
_VALID_DECISIONS = frozenset({"ACCEPT", "REJECT", "HOLD"})
_AGENT_SENTINELS = frozenset(
    {"agent", "auto", "automatic", "bot", "system", "oears-host"}
)


@dataclass(frozen=True)
class OperatorCommand:
    """Host/human command intent (not yet a host AuthorizationReceipt)."""

    job_id: str
    operator_id: str
    decision: str
    proposal_hash: str
    pre_tree_hash: str
    note: str = ""
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False

    def __post_init__(self) -> None:
        assert_authority_none(
            self.authority_effect,
            claims_global_green=self.claims_global_green,
        )
        if not self.job_id.strip():
            raise FactoryInterfaceError("job_id required")
        if not self.operator_id.strip():
            raise FactoryInterfaceError("operator_id required")
        if self.operator_id.strip().lower() in _AGENT_SENTINELS:
            raise FactoryInterfaceError(
                f"agent/sentinel operator_id refused: {self.operator_id!r}"
            )
        if self.decision not in _VALID_DECISIONS:
            raise FactoryInterfaceError(
                f"decision must be one of {sorted(_VALID_DECISIONS)}; got {self.decision!r}"
            )
        if len(self.proposal_hash) != 64:
            raise FactoryInterfaceError("proposal_hash must be 64-char hex")
        if len(self.pre_tree_hash) != 64:
            raise FactoryInterfaceError("pre_tree_hash must be 64-char hex")

    def to_dict(self) -> dict[str, Any]:
        return {
            "job_id": self.job_id,
            "operator_id": self.operator_id,
            "decision": self.decision,
            "proposal_hash": self.proposal_hash,
            "pre_tree_hash": self.pre_tree_hash,
            "note": self.note,
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
        }


@dataclass(frozen=True)
class OperatorDecisionRecord:
    """Result of issuing an operator command through a bound surface."""

    command: OperatorCommand
    status: str
    result_token: str
    residual_open_ids: tuple[str, ...]
    host_receipt: Optional[Mapping[str, Any]] = None
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    applied: bool = False

    def __post_init__(self) -> None:
        assert_authority_none(
            self.authority_effect,
            claims_global_green=self.claims_global_green,
        )
        if self.applied:
            raise FactoryInterfaceError(
                "operator surface must not claim package apply (applied=False required)"
            )

    def to_dict(self) -> dict[str, Any]:
        return {
            "command": self.command.to_dict(),
            "status": self.status,
            "result_token": self.result_token,
            "residual_open_ids": list(self.residual_open_ids),
            "host_receipt": dict(self.host_receipt) if self.host_receipt else None,
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "applied": self.applied,
        }


@runtime_checkable
class FactoryOperator(Protocol):
    """Protocol for human/host operator commands."""

    def issue(self, command: OperatorCommand) -> OperatorDecisionRecord: ...

    def describe(self) -> InterfaceReceipt: ...


class StaticOperator:
    """PROTO operator that validates and records decisions without host I/O.

    Does not apply package diffs. Prefer OearsOperatorAdapter for live host bind.
    """

    def issue(self, command: OperatorCommand) -> OperatorDecisionRecord:
        # OperatorCommand.__post_init__ already refused agents.
        token = {
            "ACCEPT": "HUMAN_PROMOTION_GRANTED",
            "REJECT": "HUMAN_PROMOTION_REFUSED",
            "HOLD": "AWAITING_HUMAN_PROMOTION",
        }[command.decision]
        residuals = merge_residual_ids(
            S1_RESIDUAL_OPEN_IDS,
            ("OEARS-SCALE-004-OPERATOR-STATIC-NO-HOST-BIND",),
        )
        return OperatorDecisionRecord(
            command=command,
            status="RECORDED",
            result_token=token,
            residual_open_ids=residuals,
            host_receipt=None,
            applied=False,
        )

    def describe(self) -> InterfaceReceipt:
        return InterfaceReceipt(
            interface_id=INTERFACE_ID,
            surface="StaticOperator",
            status="STUB_READY",
            residual_open_ids=merge_residual_ids(
                S1_RESIDUAL_OPEN_IDS,
                ("OEARS-SCALE-004-OPERATOR-STATIC-NO-HOST-BIND",),
            ),
            notes=(
                "StaticOperator records decisions only",
                "Agents cannot self-authorize",
                "applied always False",
            ),
        )
