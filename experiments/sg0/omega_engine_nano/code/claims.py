"""Deterministic claim-state machine for cumulative research custody (R08).

Prevents superseded claims from silently reappearing as accepted conclusions
in later synthesis steps without an explicit new revision and justification.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum

from .ledger import sha256_text


class ClaimState(str, Enum):
    PROPOSED = "proposed"
    CHALLENGED = "challenged"
    REPAIRED = "repaired"
    CHECKED = "checked"
    ELIGIBLE = "eligible"
    SUPERSEDED = "superseded"


class ClaimResurrectionError(ValueError):
    """Raised when a superseded claim is re-asserted as active without explicit revision."""


def _normalize_statement(text: str) -> str:
    return " ".join(text.strip().lower().split())


@dataclass(frozen=True)
class ClaimRecord:
    claim_id: str
    revision: int
    statement: str
    source_round: str
    state: ClaimState
    verification_scope: str = "unverified"
    objections: tuple[str, ...] = ()
    supersedes: str | None = None
    superseded_by: str | None = None
    repair_evidence: str | None = None
    obligations: tuple[str, ...] = ()

    @property
    def statement_sha256(self) -> str:
        return sha256_text(_normalize_statement(self.statement))


@dataclass
class ClaimLedger:
    """In-memory deterministic ledger tracking claim revisions and supersession."""

    records: dict[str, ClaimRecord] = field(default_factory=dict)
    _superseded_hashes: dict[str, str] = field(default_factory=dict)

    def propose(
        self,
        claim_id: str,
        statement: str,
        source_round: str,
        *,
        verification_scope: str = "unverified",
        obligations: tuple[str, ...] = (),
        revision: int = 1,
        new_justification: str | None = None,
    ) -> ClaimRecord:
        if claim_id in self.records:
            raise ValueError(f"claim {claim_id} already exists")
        digest = sha256_text(_normalize_statement(statement))
        if digest in self._superseded_hashes and not new_justification:
            prior = self._superseded_hashes[digest]
            raise ClaimResurrectionError(
                f"claim {claim_id} ({source_round}) resurrects superseded claim {prior} "
                "without explicit new justification"
            )
        record = ClaimRecord(
            claim_id=claim_id,
            revision=revision,
            statement=statement,
            source_round=source_round,
            state=ClaimState.PROPOSED,
            verification_scope=verification_scope,
            obligations=obligations,
        )
        self.records[claim_id] = record
        return record

    def challenge(self, claim_id: str, objection: str, source_round: str) -> ClaimRecord:
        rec = self._require_active(claim_id)
        updated = ClaimRecord(
            **{
                **rec.__dict__,
                "state": ClaimState.CHALLENGED,
                "objections": rec.objections + (f"[{source_round}] {objection}",),
            }
        )
        self.records[claim_id] = updated
        return updated

    def supersede(
        self,
        old_claim_id: str,
        new_claim_id: str,
        new_statement: str,
        source_round: str,
        *,
        repair_evidence: str,
        verification_scope: str = "unverified",
        obligations: tuple[str, ...] = (),
    ) -> tuple[ClaimRecord, ClaimRecord]:
        old = self._require_active(old_claim_id)
        if new_claim_id in self.records:
            raise ValueError(f"claim {new_claim_id} already exists")
        retired = ClaimRecord(
            **{
                **old.__dict__,
                "state": ClaimState.SUPERSEDED,
                "superseded_by": new_claim_id,
            }
        )
        repaired = ClaimRecord(
            claim_id=new_claim_id,
            revision=old.revision + 1,
            statement=new_statement,
            source_round=source_round,
            state=ClaimState.REPAIRED,
            verification_scope=verification_scope,
            supersedes=old_claim_id,
            repair_evidence=repair_evidence,
            obligations=obligations,
        )
        self.records[old_claim_id] = retired
        self.records[new_claim_id] = repaired
        self._superseded_hashes[old.statement_sha256] = old_claim_id
        return retired, repaired

    def mark_checked(self, claim_id: str, verification_scope: str) -> ClaimRecord:
        rec = self._require_active(claim_id)
        if not verification_scope.strip():
            raise ValueError("checked state requires a non-empty verification scope")
        updated = ClaimRecord(
            **{**rec.__dict__, "state": ClaimState.CHECKED, "verification_scope": verification_scope}
        )
        self.records[claim_id] = updated
        return updated

    def mark_eligible(self, claim_id: str) -> ClaimRecord:
        rec = self._require_active(claim_id)
        if rec.state != ClaimState.CHECKED:
            raise ValueError(f"claim {claim_id} must be checked before becoming eligible")
        if rec.obligations:
            raise ValueError(f"claim {claim_id} has unresolved obligations: {rec.obligations}")
        updated = ClaimRecord(**{**rec.__dict__, "state": ClaimState.ELIGIBLE})
        self.records[claim_id] = updated
        return updated

    def active_claims(self) -> list[ClaimRecord]:
        return [r for r in self.records.values() if r.state != ClaimState.SUPERSEDED]

    def superseded_claims(self) -> list[ClaimRecord]:
        return [r for r in self.records.values() if r.state == ClaimState.SUPERSEDED]

    def assert_synthesis_consistent(self, asserted_statements: list[str], source_round: str) -> None:
        """Refuse any synthesis that re-asserts a superseded claim verbatim."""
        for stmt in asserted_statements:
            digest = sha256_text(_normalize_statement(stmt))
            if digest in self._superseded_hashes:
                prior = self._superseded_hashes[digest]
                raise ClaimResurrectionError(
                    f"synthesis at {source_round} re-asserts superseded claim {prior}"
                )

    def _require_active(self, claim_id: str) -> ClaimRecord:
        rec = self.records[claim_id]
        if rec.state == ClaimState.SUPERSEDED:
            raise ClaimResurrectionError(
                f"claim {claim_id} is superseded by {rec.superseded_by} and cannot be mutated"
            )
        return rec
