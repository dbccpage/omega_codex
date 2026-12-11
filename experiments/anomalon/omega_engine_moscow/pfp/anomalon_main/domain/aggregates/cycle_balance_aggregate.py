"""Cycle Balance Quartet Aggregate Root.

AuthorityEffect: None.
Governing standard: Proposal Fidelity Protocol (PFP v0.2), Four-Object Lifecycle.
Clean Architecture Domain-Driven Design (DDD).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Optional

from ..entities.cycle_balance import (
    CandidateEntity,
    ProblemEntity,
    ReceiptEntity,
    VerifierEntity,
)
from ..shared_kernel.result import DomainError, RefusalCode, Result
from ..value_objects.identifiers import Sha256Digest
from .base import AggregateRoot


@dataclass
class CycleBalanceQuartetAggregate(AggregateRoot):
    """Aggregate Root enforcing cryptographic link binding across the four-object lifecycle.

    Encapsulates the four domain entities:
    1. ProblemEntity (P)
    2. CandidateEntity (P')
    3. VerifierEntity (V)
    4. ReceiptEntity (R)

    Invariants:
    1. INV_CB_01: Candidate binds to problem (candidate_problem_digest == problem_digest).
    2. INV_CB_02: Receipt binds to candidate (receipt_candidate_digest == candidate_digest).
    3. INV_CB_03: Receipt binds to verifier (receipt.verifier_digest == verifier_digest).
    4. INV_CB_04: Receipt binds to problem (receipt.problem_digest == problem_digest).
    5. INV_CB_05: Verified status requires attached receipt or receipt digest.
    """

    problem: Optional[ProblemEntity] = None
    candidate: Optional[CandidateEntity] = None
    verifier: Optional[VerifierEntity] = None
    receipt: Optional[ReceiptEntity] = None

    problem_digest: Optional[Sha256Digest] = None
    candidate_digest: Optional[Sha256Digest] = None
    candidate_problem_digest: Optional[Sha256Digest] = None
    verifier_digest: Optional[Sha256Digest] = None
    receipt_candidate_digest: Optional[Sha256Digest] = None
    is_verified: bool = False

    def __post_init__(self) -> None:
        self._sync_entities_to_digests()
        self.validate_invariants()
        object.__setattr__(self, "_initialized", True)

    def _sync_entities_to_digests(self) -> None:
        """Synchronize digests from underlying entities when entities are provided."""
        if self.problem is not None:
            self.problem_digest = self.problem.compute_digest()

        if self.candidate is not None:
            self.candidate_digest = self.candidate.compute_digest()
            self.candidate_problem_digest = self.candidate.problem_digest

        if self.verifier is not None:
            self.verifier_digest = self.verifier.compute_digest()

        if self.receipt is not None:
            self.receipt_candidate_digest = self.receipt.candidate_digest
            self.is_verified = self.receipt.verification_status.is_verified

    def validate_invariants(self) -> None:
        """Validate aggregate consistency boundaries and cryptographic linkage."""
        # INV_CB_01: Candidate problem digest must match problem digest
        if self.candidate_problem_digest is not None and self.problem_digest is not None:
            if self.candidate_problem_digest != self.problem_digest:
                raise ValueError(
                    f"INV_CB_01 violation: Candidate problem digest ({self.candidate_problem_digest}) "
                    f"does not match problem digest ({self.problem_digest})"
                )

        # INV_CB_02: If receipt exists, it must bind to candidate digest
        if self.receipt_candidate_digest is not None and self.candidate_digest is not None:
            if self.receipt_candidate_digest != self.candidate_digest:
                raise ValueError(
                    f"INV_CB_02 violation: Receipt candidate digest ({self.receipt_candidate_digest}) "
                    f"does not match candidate digest ({self.candidate_digest})"
                )

        # INV_CB_03 & INV_CB_04: If receipt entity is present, verify full binding
        if self.receipt is not None:
            if self.verifier is not None and self.receipt.verifier_digest != self.verifier_digest:
                raise ValueError(
                    f"INV_CB_03 violation: Receipt verifier digest ({self.receipt.verifier_digest}) "
                    f"does not match verifier digest ({self.verifier_digest})"
                )
            if self.problem is not None and self.receipt.problem_digest != self.problem_digest:
                raise ValueError(
                    f"INV_CB_04 violation: Receipt problem digest ({self.receipt.problem_digest}) "
                    f"does not match problem digest ({self.problem_digest})"
                )

        # INV_CB_05: Verified status requires attached receipt or receipt digest
        if self.is_verified:
            if self.receipt is None and self.receipt_candidate_digest is None:
                raise ValueError(
                    "INV_CB_05 violation: Aggregate cannot be marked verified without an attached receipt or receipt candidate digest"
                )
            if self.receipt is not None and not self.receipt.verification_status.is_verified:
                raise ValueError(
                    "INV_CB_05 violation: Aggregate marked verified but attached receipt verification_status is not verified"
                )

    def __setattr__(self, name: str, value: Any) -> None:
        if not getattr(self, "_initialized", False):
            object.__setattr__(self, name, value)
            return

        snapshot = dict(self.__dict__)
        try:
            if name == "candidate":
                if value is not None and not isinstance(value, CandidateEntity):
                    raise TypeError(f"Expected CandidateEntity, got {type(value).__name__}")
                if value is None:
                    object.__setattr__(self, "candidate", None)
                    object.__setattr__(self, "candidate_digest", None)
                    object.__setattr__(self, "candidate_problem_digest", None)
                    object.__setattr__(self, "receipt", None)
                    object.__setattr__(self, "receipt_candidate_digest", None)
                    object.__setattr__(self, "is_verified", False)
                else:
                    new_digest = value.compute_digest()
                    if (
                        getattr(self, "candidate_digest", None) != new_digest
                        or getattr(self, "candidate", None) != value
                    ):
                        object.__setattr__(self, "receipt", None)
                        object.__setattr__(self, "receipt_candidate_digest", None)
                        object.__setattr__(self, "is_verified", False)
                    object.__setattr__(self, "candidate", value)
                    object.__setattr__(self, "candidate_digest", new_digest)
                    object.__setattr__(self, "candidate_problem_digest", value.problem_digest)

            elif name == "verifier":
                if value is not None and not isinstance(value, VerifierEntity):
                    raise TypeError(f"Expected VerifierEntity, got {type(value).__name__}")
                if value is None:
                    object.__setattr__(self, "verifier", None)
                    object.__setattr__(self, "verifier_digest", None)
                    object.__setattr__(self, "receipt", None)
                    object.__setattr__(self, "receipt_candidate_digest", None)
                    object.__setattr__(self, "is_verified", False)
                else:
                    new_digest = value.compute_digest()
                    if (
                        getattr(self, "verifier_digest", None) != new_digest
                        or getattr(self, "verifier", None) != value
                    ):
                        object.__setattr__(self, "receipt", None)
                        object.__setattr__(self, "receipt_candidate_digest", None)
                        object.__setattr__(self, "is_verified", False)
                    object.__setattr__(self, "verifier", value)
                    object.__setattr__(self, "verifier_digest", new_digest)

            elif name == "problem":
                if value is not None and not isinstance(value, ProblemEntity):
                    raise TypeError(f"Expected ProblemEntity, got {type(value).__name__}")
                if value is None:
                    object.__setattr__(self, "problem", None)
                    object.__setattr__(self, "problem_digest", None)
                    object.__setattr__(self, "receipt", None)
                    object.__setattr__(self, "receipt_candidate_digest", None)
                    object.__setattr__(self, "is_verified", False)
                else:
                    new_digest = value.compute_digest()
                    if (
                        getattr(self, "problem_digest", None) != new_digest
                        or getattr(self, "problem", None) != value
                    ):
                        object.__setattr__(self, "receipt", None)
                        object.__setattr__(self, "receipt_candidate_digest", None)
                        object.__setattr__(self, "is_verified", False)
                    object.__setattr__(self, "problem", value)
                    object.__setattr__(self, "problem_digest", new_digest)

            elif name == "receipt":
                if value is not None and not isinstance(value, ReceiptEntity):
                    raise TypeError(f"Expected ReceiptEntity, got {type(value).__name__}")
                if value is None:
                    object.__setattr__(self, "receipt", None)
                    object.__setattr__(self, "receipt_candidate_digest", None)
                    object.__setattr__(self, "is_verified", False)
                else:
                    object.__setattr__(self, "receipt", value)
                    object.__setattr__(self, "receipt_candidate_digest", value.candidate_digest)
                    object.__setattr__(self, "is_verified", value.verification_status.is_verified)

            else:
                object.__setattr__(self, name, value)

            self.validate_invariants()
        except Exception:
            for k in list(self.__dict__.keys()):
                if k not in snapshot:
                    object.__delattr__(self, k)
            for k, v in snapshot.items():
                object.__setattr__(self, k, v)
            raise

    def submit_candidate(self, candidate: CandidateEntity) -> Result[None, DomainError]:
        """Attach a candidate proposal to this problem aggregate, enforcing INV_CB_01."""
        if not isinstance(candidate, CandidateEntity):
            return Result.err(
                DomainError(
                    code=RefusalCode.TYPING_VIOLATION,
                    message=f"Expected CandidateEntity, got {type(candidate).__name__}",
                )
            )

        if self.problem is not None:
            if not candidate.binds_to_problem(self.problem):
                return Result.err(
                    DomainError(
                        code=RefusalCode.CRYPTOGRAPHIC_BINDING_FAILURE,
                        message=f"INV_CB_01 violation: candidate problem_digest {candidate.problem_digest} does not bind to problem {self.problem_digest}",
                    )
                )

        new_candidate_digest = candidate.compute_digest()
        candidate_changed = (
            self.candidate != candidate or self.candidate_digest != new_candidate_digest
        )

        object.__setattr__(self, "_initialized", False)
        try:
            if candidate_changed:
                self.receipt = None
                self.receipt_candidate_digest = None
                self.is_verified = False

            self.candidate = candidate
            self.candidate_digest = new_candidate_digest
            self.candidate_problem_digest = candidate.problem_digest
            self.validate_invariants()
        finally:
            object.__setattr__(self, "_initialized", True)

        return Result.ok(None)

    def bind_verifier(self, verifier: VerifierEntity) -> Result[None, DomainError]:
        """Attach a verifier contract to this problem aggregate."""
        if not isinstance(verifier, VerifierEntity):
            return Result.err(
                DomainError(
                    code=RefusalCode.TYPING_VIOLATION,
                    message=f"Expected VerifierEntity, got {type(verifier).__name__}",
                )
            )

        if self.problem is not None:
            if not verifier.binds_to_problem(self.problem):
                return Result.err(
                    DomainError(
                        code=RefusalCode.CRYPTOGRAPHIC_BINDING_FAILURE,
                        message=f"Verifier problem_digest {verifier.problem_digest} does not bind to problem {self.problem_digest}",
                    )
                )

        new_verifier_digest = verifier.compute_digest()
        verifier_changed = (
            self.verifier != verifier or self.verifier_digest != new_verifier_digest
        )

        object.__setattr__(self, "_initialized", False)
        try:
            if verifier_changed:
                self.receipt = None
                self.receipt_candidate_digest = None
                self.is_verified = False

            self.verifier = verifier
            self.verifier_digest = new_verifier_digest
            self.validate_invariants()
        finally:
            object.__setattr__(self, "_initialized", True)

        return Result.ok(None)

    def record_receipt(self, receipt: ReceiptEntity) -> Result[None, DomainError]:
        """Record an immutable verification receipt, enforcing INV_CB_02, INV_CB_03, and INV_CB_04."""
        if not isinstance(receipt, ReceiptEntity):
            return Result.err(
                DomainError(
                    code=RefusalCode.TYPING_VIOLATION,
                    message=f"Expected ReceiptEntity, got {type(receipt).__name__}",
                )
            )

        if self.candidate is not None:
            if not receipt.binds_to_candidate(self.candidate):
                return Result.err(
                    DomainError(
                        code=RefusalCode.CRYPTOGRAPHIC_BINDING_FAILURE,
                        message=f"INV_CB_02 violation: receipt candidate_digest {receipt.candidate_digest} does not match candidate {self.candidate_digest}",
                    )
                )

        if self.verifier is not None:
            if not receipt.binds_to_verifier(self.verifier):
                return Result.err(
                    DomainError(
                        code=RefusalCode.CRYPTOGRAPHIC_BINDING_FAILURE,
                        message=f"INV_CB_03 violation: receipt verifier_digest {receipt.verifier_digest} does not match verifier {self.verifier_digest}",
                    )
                )

        if self.problem is not None:
            if not receipt.binds_to_problem(self.problem):
                return Result.err(
                    DomainError(
                        code=RefusalCode.CRYPTOGRAPHIC_BINDING_FAILURE,
                        message=f"INV_CB_04 violation: receipt problem_digest {receipt.problem_digest} does not match problem {self.problem_digest}",
                    )
                )

        object.__setattr__(self, "_initialized", False)
        try:
            self.receipt = receipt
            self.receipt_candidate_digest = receipt.candidate_digest
            self.is_verified = receipt.verification_status.is_verified
            self.validate_invariants()
        finally:
            object.__setattr__(self, "_initialized", True)

        return Result.ok(None)

    def is_complete(self) -> bool:
        """Check if all four objects are attached and verification succeeded."""
        return (
            self.problem is not None
            and self.candidate is not None
            and self.verifier is not None
            and self.receipt is not None
            and self.is_verified
        )
