"""
proof.py

Proof-grade witness infrastructure for numeric linear algebra.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any, Optional


class ProofError(Exception):
    """Base error for proof infrastructure."""


class InvalidProvenanceMode(ProofError):
    """Raised when a provenance record has incompatible fields for its mode."""


class InvalidIdentifier(ProofError):
    """Raised when a proof identifier is malformed."""


@dataclass(frozen=True)
class CertificateId:
    value: str

    def __post_init__(self) -> None:
        if not self.value.strip():
            raise InvalidIdentifier("empty certificate ID")


@dataclass(frozen=True)
class ReplayHash:
    digest: bytes

    def __post_init__(self) -> None:
        if len(self.digest) != 32:
            raise InvalidIdentifier("ReplayHash must be 32 bytes")


@dataclass(frozen=True)
class TheoremId:
    value: str

    def __post_init__(self) -> None:
        if not self.value.strip():
            raise InvalidIdentifier("empty theorem ID")


@dataclass(frozen=True)
class BoundaryId:
    value: str

    def __post_init__(self) -> None:
        if not self.value.strip():
            raise InvalidIdentifier("empty theorem-boundary ID")


@dataclass(frozen=True)
class ReviewerId:
    value: str

    def __post_init__(self) -> None:
        if not self.value.strip():
            raise InvalidIdentifier("empty reviewer ID")


class TheoremBoundaryRisk(Enum):
    Low = "Low"
    Medium = "Medium"
    High = "High"
    Critical = "Critical"


class ProvenanceKind(Enum):
    VerifiedByComputation = "VerifiedByComputation"
    DerivedFromFiniteVerification = "DerivedFromFiniteVerification"
    TheoremBoundary = "TheoremBoundary"
    FOUNDATION = "FOUNDATION"
    LEMMA = "LEMMA"
    COROLLARY = "COROLLARY"
    CONJECTURE = "CONJECTURE"


@dataclass(frozen=True)
class TheoremProvenance:
    """Records the justification for issuing a witness."""
    kind: ProvenanceKind
    theorem_id: TheoremId
    certificate_id: Optional[CertificateId] = None
    replay_hash: Optional[ReplayHash] = None
    boundary_id: Optional[BoundaryId] = None
    reviewer: Optional[ReviewerId] = None
    risk: Optional[TheoremBoundaryRisk] = None

    def __post_init__(self) -> None:
        if not isinstance(self.kind, ProvenanceKind):
            raise TypeError("kind must be a ProvenanceKind")
        if not isinstance(self.theorem_id, TheoremId):
            raise TypeError("theorem_id must be a TheoremId")
        if self.certificate_id is not None and not isinstance(self.certificate_id, CertificateId):
            raise TypeError("certificate_id must be a CertificateId")
        if self.replay_hash is not None and not isinstance(self.replay_hash, ReplayHash):
            raise TypeError("replay_hash must be a ReplayHash")
        if self.boundary_id is not None and not isinstance(self.boundary_id, BoundaryId):
            raise TypeError("boundary_id must be a BoundaryId")
        if self.reviewer is not None and not isinstance(self.reviewer, ReviewerId):
            raise TypeError("reviewer must be a ReviewerId")
        if self.risk is not None and not isinstance(self.risk, TheoremBoundaryRisk):
            raise TypeError("risk must be a TheoremBoundaryRisk")

        if self.kind == ProvenanceKind.VerifiedByComputation:
            if not (self.certificate_id and self.replay_hash):
                raise InvalidProvenanceMode("VerifiedByComputation requires certificate_id and replay_hash")
        elif self.kind == ProvenanceKind.DerivedFromFiniteVerification:
            if not self.replay_hash:
                raise InvalidProvenanceMode("DerivedFromFiniteVerification requires replay_hash")
        elif self.kind == ProvenanceKind.TheoremBoundary:
            if not (self.boundary_id and self.reviewer and self.risk):
                raise InvalidProvenanceMode("TheoremBoundary requires boundary_id, reviewer, and risk")

    @classmethod
    def verified_by_computation(
        cls,
        theorem_id: TheoremId,
        certificate_id: CertificateId,
        replay_hash: ReplayHash,
    ) -> "TheoremProvenance":
        return cls(
            kind=ProvenanceKind.VerifiedByComputation,
            theorem_id=theorem_id,
            certificate_id=certificate_id,
            replay_hash=replay_hash,
        )

    @classmethod
    def derived_from_finite_verification(
        cls,
        theorem_id: TheoremId,
        replay: ReplayHash,
    ) -> "TheoremProvenance":
        return cls(
            kind=ProvenanceKind.DerivedFromFiniteVerification,
            theorem_id=theorem_id,
            replay_hash=replay,
        )

    @classmethod
    def theorem_boundary(
        cls,
        theorem_id: TheoremId,
        boundary_id: BoundaryId,
        reviewer: ReviewerId,
        risk: TheoremBoundaryRisk,
    ) -> "TheoremProvenance":
        return cls(
            kind=ProvenanceKind.TheoremBoundary,
            theorem_id=theorem_id,
            boundary_id=boundary_id,
            reviewer=reviewer,
            risk=risk,
        )

    def to_dict(self) -> dict[str, Any]:
        d = {"kind": self.kind.value, "theorem_id": self.theorem_id.value}
        if self.certificate_id:
            d["certificate_id"] = self.certificate_id.value
        if self.replay_hash:
            d["replay_hash"] = self.replay_hash.digest.hex()
        if self.boundary_id:
            d["boundary_id"] = self.boundary_id.value
        if self.reviewer:
            d["reviewer"] = self.reviewer.value
        if self.risk:
            d["risk"] = self.risk.value
        return d


__all__ = [
    "ProofError",
    "InvalidProvenanceMode",
    "InvalidIdentifier",
    "CertificateId",
    "ReplayHash",
    "TheoremId",
    "BoundaryId",
    "ReviewerId",
    "TheoremBoundaryRisk",
    "ProvenanceKind",
    "TheoremProvenance",
]
