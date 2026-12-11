"""Human terminal authorization for OEARS applies.
Agents cannot self-authorize. AuthorityEffect: None.

The deny-only receipt check is host-owned: ``omega_woland::research_policy``
decides it through the ``woland_domain`` action. ACCEPT stays fenced and an
agent or sentinel operator is refused there; this record is the wire view.
"""

from __future__ import annotations

import hashlib
import uuid
from dataclasses import dataclass
from datetime import datetime, timezone
from typing import Any, Literal, Optional

from omega_engine_woland.domain.domain_laws import domain_value

Decision = Literal["ACCEPT", "REJECT", "HOLD"]


class AuthorizationError(ValueError):
    """Illegal authorization."""


@dataclass(frozen=True)
class AuthorizationReceipt:
    receipt_id: str
    job_id: str
    operator_id: str
    decision: str
    proposal_hash: str
    pre_tree_hash: str
    authorized_at_utc: str
    note: str = ""
    post_tree_hash: str = ""
    result_token: str = ""
    independence_class: str = "HUMAN_OPERATOR"
    authority_effect: str = "None"
    claims_global_green: bool = False
    schema_version: str = "omega.oears.authorization.v0"
    actor_role: str = "HUMAN_OPERATOR"
    context_id: str = "OEARS-V1"

    def __post_init__(self) -> None:
        answer = domain_value(
            "authorization_check",
            receipt={
                "authority_effect": self.authority_effect,
                "claims_global_green": bool(self.claims_global_green),
                "decision": self.decision,
                "operator_id": self.operator_id,
                "proposal_hash": self.proposal_hash,
                "pre_tree_hash": self.pre_tree_hash,
                "result_token": self.result_token,
            },
        )
        refusal = answer["refusal"]
        if refusal is not None:
            raise AuthorizationError(refusal["message"])
        object.__setattr__(self, "result_token", answer["result_token"])

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "receipt_id": self.receipt_id,
            "job_id": self.job_id,
            "operator_id": self.operator_id,
            "decision": self.decision,
            "proposal_hash": self.proposal_hash,
            "pre_tree_hash": self.pre_tree_hash,
            "post_tree_hash": self.post_tree_hash,
            "authorized_at_utc": self.authorized_at_utc,
            "note": self.note,
            "result_token": self.result_token,
            "independence_class": self.independence_class,
            "actor_role": self.actor_role,
            "context_id": self.context_id,
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "law": (
                "Compatibility receipts are deny-only; ACCEPT and APPLY remain "
                "fenced until P3-07D/P3-07A; AuthorityEffect None"
            ),
        }

    @classmethod
    def issue(
        cls,
        *,
        job_id: str,
        operator_id: str,
        decision: Decision,
        proposal_hash: str,
        pre_tree_hash: str,
        note: str = "",
        post_tree_hash: str = "",
        receipt_id: Optional[str] = None,
    ) -> AuthorizationReceipt:
        return cls(
            receipt_id=receipt_id or str(uuid.uuid4()),
            job_id=job_id,
            operator_id=operator_id.strip(),
            decision=decision,
            proposal_hash=proposal_hash.lower(),
            pre_tree_hash=pre_tree_hash.lower(),
            post_tree_hash=post_tree_hash.lower() if post_tree_hash else "",
            authorized_at_utc=datetime.now(timezone.utc).isoformat(),
            note=note,
        )


def proposal_hash_from_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()
