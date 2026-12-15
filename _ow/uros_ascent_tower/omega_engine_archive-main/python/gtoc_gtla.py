"""Canonical finite GTOC/GTLA composition (Rust: ``omega_pipelines::gtoc_gtla``).

Evidence-only. Domain adapters construct inputs; this module owns the shared
evaluator seams. Host promotion and authority remain outside.

Full exact evaluation (Phi1 / Gamma2 / trichotomy / checked packet) is owned by
the Rust crate. Python exposes the public names and domain-binding helpers so
adapters can share vocabulary without re-implementing the evaluator.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from hashlib import blake2b
from typing import Any, Optional, Sequence


class PrimitiveDifferenceReceiptError(Exception):
    """Typed refusal from finite primitive-difference validation."""


class DomainEvidenceBindingError(Exception):
    """Typed refusal from domain evidence binding."""


class GtocGtlaEvaluationError(Exception):
    """Typed refusal from the shared exact evaluator path."""


@dataclass(frozen=True)
class PrimitiveDifferenceReceipt:
    declared_carrier_hash: bytes
    domain_len: int
    quotient_class_count: int


@dataclass
class DomainEvidenceBinding:
    carrier_hash: bytes
    packet_args: dict


@dataclass
class GtocExactInput:
    """Inputs for the exact finite obstruction path (domain-supplied)."""

    carrier_manifest: bytes
    evidence_manifest: bytes
    namespace: str = "domain"
    extras: dict = field(default_factory=dict)


@dataclass
class GtocGtlaEvaluation:
    """Evidence-only evaluation result. Never carries authority."""

    diagnostic_class: str
    replay_hex: str
    authority_effect: str = "None"
    details: dict = field(default_factory=dict)


def _domain_hash(
    namespace: str,
    label: str,
    carrier_hash: Optional[bytes],
    payload: bytes,
) -> bytes:
    h = blake2b(digest_size=32)
    h.update(b"omega-pipeline-domain-binding-v1\0")
    h.update(len(namespace).to_bytes(8, "little"))
    h.update(namespace.encode("utf-8"))
    h.update(len(label).to_bytes(8, "little"))
    h.update(label.encode("utf-8"))
    if carrier_hash is not None:
        h.update(carrier_hash)
    h.update(len(payload).to_bytes(8, "little"))
    h.update(payload)
    return h.digest()


def bind_domain_evidence(
    namespace: str,
    carrier_manifest: bytes,
    evidence_manifest: bytes,
) -> DomainEvidenceBinding:
    """Bind domain carrier/evidence bytes to packet hashes (evidence-only)."""
    if not namespace.strip():
        raise DomainEvidenceBindingError("EmptyNamespace")
    if not carrier_manifest:
        raise DomainEvidenceBindingError("EmptyCarrierManifest")
    if not evidence_manifest:
        raise DomainEvidenceBindingError("EmptyEvidenceManifest")

    carrier_hash = _domain_hash(namespace, "carrier-manifest", None, carrier_manifest)

    def bound(label: str, payload: bytes) -> bytes:
        return _domain_hash(namespace, label, carrier_hash, payload)

    packet_args = {
        "packet_id": bound("packet", evidence_manifest).hex(),
        "evidence_refs": [bound("evidence", evidence_manifest).hex()],
        "checker_ref": f"{namespace}::gtoc_gtla",
        "schema_hash": bound("schema", b"GtocExactInput/v1").hex(),
        "carrier_hash": carrier_hash.hex(),
        "certificate_status": "Verified",
        "authority_ceiling": "BoundaryChecked",
    }
    return DomainEvidenceBinding(carrier_hash=carrier_hash, packet_args=packet_args)


def validate_primitive_difference(
    domain: Sequence[Any],
    declared_carrier_hash: bytes,
) -> PrimitiveDifferenceReceipt:
    """Minimal finite PD receipt (full laws live in Rust)."""
    if not domain:
        raise PrimitiveDifferenceReceiptError("EmptyDomain")
    if not declared_carrier_hash or all(b == 0 for b in declared_carrier_hash):
        raise PrimitiveDifferenceReceiptError("MissingCarrierManifestHash")
    # Distinct representatives as a coarse quotient census (shadow only).
    classes = {repr(x) for x in domain}
    return PrimitiveDifferenceReceipt(
        declared_carrier_hash=declared_carrier_hash,
        domain_len=len(domain),
        quotient_class_count=len(classes),
    )


def evaluate_exact(inp: GtocExactInput) -> GtocGtlaEvaluation:
    """
    Python shadow of ``evaluate_exact``.

    Does **not** reimplement the full exact Phi1/Gamma2 rail. It binds domain
    evidence and returns an evidence-only Open residual so callers exercise the
    same typed seams. Production exact evaluation is the Rust path.
    """
    binding = bind_domain_evidence(
        inp.namespace, inp.carrier_manifest, inp.evidence_manifest
    )
    replay = _domain_hash(
        inp.namespace, "replay", binding.carrier_hash, inp.evidence_manifest
    )
    return GtocGtlaEvaluation(
        diagnostic_class="Open",
        replay_hex=replay.hex(),
        authority_effect="None",
        details={
            "packet_args": binding.packet_args,
            "note": "python_shadow_not_exact_rail",
        },
    )


__all__ = [
    "PrimitiveDifferenceReceipt",
    "PrimitiveDifferenceReceiptError",
    "DomainEvidenceBinding",
    "DomainEvidenceBindingError",
    "GtocExactInput",
    "GtocGtlaEvaluation",
    "GtocGtlaEvaluationError",
    "bind_domain_evidence",
    "validate_primitive_difference",
    "evaluate_exact",
]
