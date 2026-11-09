"""Canonical Chapter 2: Residuals and the Typed Witness Taxonomy.

AuthorityEffect: None; constructive witness typing and role isolation.
Governing claim: WDP-CH02-P01 (Witness role isolation and refusal semantics).
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import hashlib
import json
from typing import Any

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused


class WitnessRole(str, Enum):
    """The seven constructive roles of witness data."""
    REGISTRATION = "Registration"
    DISTINCTION = "Distinction"
    RESIDUAL = "Residual"
    OBSERVATION = "Observation"
    EVALUATION = "Evaluation"
    REACCESS = "Reaccess"
    RECEIPT = "Receipt"


@dataclass(frozen=True)
class TypedWitnessToken:
    """A strongly-typed witness token bound to a specific role."""
    role: WitnessRole
    tag: str
    payload: dict[str, Any]
    digest: str

    def __post_init__(self) -> None:
        if not isinstance(self.role, WitnessRole):
            raise TypeError(f"Invalid witness role: {self.role!r}")
        if not isinstance(self.digest, str) or len(self.digest) != 64:
            raise ValueError(f"Invalid SHA-256 digest: {self.digest!r}")


def compute_payload_digest(role: WitnessRole, tag: str, payload: dict[str, Any]) -> str:
    """Compute deterministic SHA-256 digest over role, tag, and payload."""
    canonical_json = json.dumps(
        {"role": role.value, "tag": tag, "payload": payload},
        sort_keys=True,
        separators=(",", ":"),
    )
    return hashlib.sha256(canonical_json.encode("utf-8")).hexdigest()


def create_typed_witness(role: WitnessRole, tag: str, payload: dict[str, Any]) -> Outcome[TypedWitnessToken]:
    """Construct a typed witness token with verified SHA-256 digest."""
    digest = compute_payload_digest(role, tag, payload)
    return Accepted(TypedWitnessToken(role=role, tag=tag, payload=payload, digest=digest))


def adapt_witness_role(
    token: TypedWitnessToken,
    target_role: WitnessRole,
    declared_hypotheses: tuple[str, ...],
) -> Outcome[TypedWitnessToken]:
    """Coerce a witness token to a target role if an explicit adapter hypothesis is provided."""
    if token.role == target_role:
        return Accepted(token)

    required_adapter = f"ADAPTER_{token.role.name}_TO_{target_role.name}"
    if required_adapter not in declared_hypotheses:
        return Refused(
            code=RefusalCode.SCOPE_VIOLATION,
            message=f"Cross-role coercion from {token.role.value} to {target_role.value} requires hypothesis {required_adapter}",
        )

    new_payload = dict(token.payload)
    new_payload["_adapted_from"] = token.role.value
    new_payload["_adapter_hypothesis"] = required_adapter
    new_digest = compute_payload_digest(target_role, token.tag, new_payload)
    return Accepted(TypedWitnessToken(role=target_role, tag=token.tag, payload=new_payload, digest=new_digest))


def evaluate_ch02() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 2 witness role isolation and refusal semantics."""
    token_res = create_typed_witness(
        role=WitnessRole.OBSERVATION,
        tag="obs_001",
        payload={"sensor": "detector_1", "count": 42},
    )
    if not token_res.is_ok:
        return Refused(code=token_res.code, message=token_res.message)
    token = token_res.value

    # Test that cross-role coercion to EVALUATION refuses without adapter
    refused_coercion = adapt_witness_role(token, WitnessRole.EVALUATION, declared_hypotheses=())
    if refused_coercion.is_ok or refused_coercion.code != RefusalCode.SCOPE_VIOLATION:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Unlawful witness role coercion did not fail closed",
        )

    # Test that cross-role coercion succeeds when explicit adapter hypothesis is declared
    adapted = adapt_witness_role(
        token,
        WitnessRole.EVALUATION,
        declared_hypotheses=("ADAPTER_OBSERVATION_TO_EVALUATION",),
    )
    if not adapted.is_ok:
        return Refused(code=adapted.code, message="Lawful adapter coercion failed")

    return Accepted({
        "chapter": 2,
        "witness_role_isolation_verified": True,
        "unlawful_coercions_refused": True,
        "lawful_adapter_accepted": True,
        "token_digest": token.digest,
        "authority_effect": AuthorityEffect.NONE,
    })
