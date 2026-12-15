"""
--- yaml
title: omega_factory_interfaces_proposal
file_name: proposal.py
file_location: omega_engine_py/omega_factory_interfaces
status: Goo
logic_system: EPIC-ORT-OEARS-SCALE-004 / S3 proposal
substrate: Python
---

Hashable candidate proposal carrier. Not applied. AuthorityEffect None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Protocol, Sequence, runtime_checkable

from omega_factory_interfaces.types import (
    AUTHORITY_EFFECT,
    FactoryInterfaceError,
    InterfaceReceipt,
    assert_authority_none,
)

INTERFACE_ID = "proposal"


@dataclass(frozen=True)
class ProposalCarrier:
    proposal_id: str
    proposal_hash: str
    status: str  # DRAFT | SUBMITTED | HELD | REJECTED
    body_digest: str
    residual_open_ids: tuple[str, ...] = field(default_factory=tuple)
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    applied: bool = False

    def __post_init__(self) -> None:
        assert_authority_none(
            self.authority_effect, claims_global_green=self.claims_global_green
        )
        if not self.proposal_id.strip():
            raise FactoryInterfaceError("proposal_id required")
        if len(self.proposal_hash) != 64:
            raise FactoryInterfaceError("proposal_hash must be 64-char hex")
        if len(self.body_digest) != 64:
            raise FactoryInterfaceError("body_digest must be 64-char hex")
        allowed = {"DRAFT", "SUBMITTED", "HELD", "REJECTED"}
        if self.status not in allowed:
            raise FactoryInterfaceError(f"bad proposal status {self.status!r}")
        if self.applied:
            raise FactoryInterfaceError(
                "proposal must not claim apply (applied=False required)"
            )

    def to_dict(self) -> dict[str, Any]:
        return {
            "proposal_id": self.proposal_id,
            "proposal_hash": self.proposal_hash,
            "status": self.status,
            "body_digest": self.body_digest,
            "residual_open_ids": list(self.residual_open_ids),
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "applied": self.applied,
        }


@runtime_checkable
class FactoryProposal(Protocol):
    def draft(
        self,
        proposal_id: str,
        proposal_hash: str,
        body_digest: str,
        *,
        residual_open_ids: Sequence[str] = (),
    ) -> ProposalCarrier: ...

    def describe(self) -> InterfaceReceipt: ...


class StaticProposal:
    def draft(
        self,
        proposal_id: str,
        proposal_hash: str,
        body_digest: str,
        *,
        residual_open_ids: Sequence[str] = (),
    ) -> ProposalCarrier:
        return ProposalCarrier(
            proposal_id=proposal_id,
            proposal_hash=proposal_hash,
            status="DRAFT",
            body_digest=body_digest,
            residual_open_ids=tuple(residual_open_ids),
            applied=False,
        )

    def describe(self) -> InterfaceReceipt:
        return InterfaceReceipt(
            interface_id=INTERFACE_ID,
            surface="StaticProposal",
            status="STUB_READY",
            residual_open_ids=(),
            notes=("Candidate only; applied always False",),
        )
