"""Wire: class-id derivation + reconcile (Python twin of ``wire.rs``).

``derive_q1_class_id_from_serialized`` / ``derive_gamma2_class_id_from_serialized``
accept pre-serialized ``value`` and ``d0`` byte buffers so callers can match
Rust ``serde_json::to_vec`` encoding when they control the encoder.

Full ``record_from_verified`` over live ``VerifiedExactPhi1`` /
``ExactGamma2Result`` Rust types is out of scope for the Python prototype
(those types live in Rust PROD). Reconciliation of pre-replay lookup with
observed class ids is in scope.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

from omega_hashes import Blake3Hasher

from .record import Gamma2ClassId, Q1ClassId
from .registry import (
    FamilyConsultation,
    FamilyRegistry,
    RegistryWrite,
    RegistryWriteKind,
)
from .signature import ShapeSignature


def _truncate_to_u64(digest: bytes) -> int:
    return int.from_bytes(digest[:8], "little", signed=False)


def derive_q1_class_id_from_serialized(
    value_bytes: bytes, d0_bytes: bytes
) -> Q1ClassId:
    """Blake3 over shape-bearing Phi1 accessors (value + d0 only; S7b)."""
    h = Blake3Hasher()
    h.update(b"omega_residual_families::derive_q1_class_id::v1")
    h.update(b"phi1.value")
    h.update(len(value_bytes).to_bytes(8, "little", signed=False))
    h.update(value_bytes)
    h.update(b"phi1.d0")
    h.update(len(d0_bytes).to_bytes(8, "little", signed=False))
    h.update(d0_bytes)
    return Q1ClassId.from_u64(_truncate_to_u64(h.digest()))


def derive_gamma2_class_id_from_serialized(
    value_bytes: bytes, d0_bytes: bytes
) -> Gamma2ClassId:
    """Blake3 over shape-bearing Gamma2 accessors (value + d0 only; S7b)."""
    h = Blake3Hasher()
    h.update(b"omega_residual_families::derive_gamma2_class_id::v1")
    h.update(b"gamma2.value")
    h.update(len(value_bytes).to_bytes(8, "little", signed=False))
    h.update(value_bytes)
    h.update(b"gamma2.d0")
    h.update(len(d0_bytes).to_bytes(8, "little", signed=False))
    h.update(d0_bytes)
    return Gamma2ClassId.from_u64(_truncate_to_u64(h.digest()))


@dataclass(frozen=True)
class FamilyResolution:
    signature: ShapeSignature
    q1_class_id: Q1ClassId
    gamma2_class_id: Gamma2ClassId
    lookup_hit: bool
    write: RegistryWrite


@dataclass(frozen=True)
class FamilyCollision(Exception):
    """Same shape key produced a different exact residual class."""

    signature: ShapeSignature
    prior_q1_class_id: Q1ClassId
    prior_gamma2_class_id: Gamma2ClassId
    observed_q1_class_id: Q1ClassId
    observed_gamma2_class_id: Gamma2ClassId

    def __str__(self) -> str:
        return "residual-family shape mapped to a different exact Phi1/Gamma2 class"


def reconcile_verified(
    reg: FamilyRegistry,
    consultation: FamilyConsultation,
    q1: Q1ClassId,
    g2: Gamma2ClassId,
) -> FamilyResolution:
    """Reconcile pre-replay lookup with current class ids (Rust twin).

    On collision the prior record is preserved and ``FamilyCollision`` is raised.
    """
    signature = consultation.signature()
    lookup_hit = consultation.was_hit()
    write = reg.record(signature, q1, g2)
    if write.kind is RegistryWriteKind.HIT and write.collision:
        prior = reg.lookup(signature)
        assert prior is not None
        raise FamilyCollision(
            signature=signature,
            prior_q1_class_id=prior.q1_class_id,
            prior_gamma2_class_id=prior.gamma2_class_id,
            observed_q1_class_id=q1,
            observed_gamma2_class_id=g2,
        )
    return FamilyResolution(
        signature=signature,
        q1_class_id=q1,
        gamma2_class_id=g2,
        lookup_hit=lookup_hit,
        write=write,
    )


def record_from_class_ids(
    reg: FamilyRegistry,
    signature: ShapeSignature,
    q1: Q1ClassId,
    g2: Gamma2ClassId,
    observer: Optional[object] = None,
) -> RegistryWrite:
    """Record class ids under a shape (observer accepted, not folded into key)."""
    _ = observer
    return reg.record(signature, q1, g2)
