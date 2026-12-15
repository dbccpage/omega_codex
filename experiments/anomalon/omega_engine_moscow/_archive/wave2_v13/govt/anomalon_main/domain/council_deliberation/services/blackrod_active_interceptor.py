"""Bounded pre-ratification predicates, without canonical Prime coverage.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass
from fractions import Fraction

from ...shared_kernel.value_objects.domain_invariant_error import DomainInvariantError
from ..decision import STANDARD_POLICY, canonical_bytes
from ..deliberation_session import DeliberationSession

FORBIDDEN_TERMS = (
    "proves", "guarantees", "mathematically verifies", "fundamentally",
    "flawless", "perfectly", "impossible", "weaponized",
)
_TERMS = re.compile(r"\b(?:" + "|".join(f"({re.escape(term)})" for term in FORBIDDEN_TERMS) + r")\b", re.IGNORECASE)
_PRIME_IDS = tuple(f"PRIME_{index:02d}" for index in range(10))
_FIELDS = {
    "FROZEN_DECISION_QUORUM": {
        "source", "session_id", "context_digest", "decision_receipt_digest", "policy_id",
        "participating_weight", "electorate_weight", "outcome",
    },
    "LEGACY_VOTE_COUNT": {"source", "session_id", "vote_count", "min_quorum"},
    "FORBIDDEN_TERM_SCREEN": {"decree_digest", "matcher_version", "span_units", "matches"},
    "PRIOR_VETO_ABSENCE": {"session_id", "prior_veto_reason"},
}


def _require(condition: bool, code: str = "INVALID_BLACKROD_PREDICATE") -> None:
    if not condition:
        raise DomainInvariantError(code)


def _digest(value: object) -> bool:
    return type(value) is str and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def _identifier(value: object) -> bool:
    return type(value) is str and re.fullmatch(r"[a-zA-Z0-9_\-.:/]{1,256}", value) is not None


def _weight(value: object) -> Fraction:
    _require(type(value) is list and len(value) == 2)
    _require(all(type(part) is int for part in value) and value[0] >= 0 and value[1] > 0)
    return Fraction(*value)


def _quorum_violation(evidence: dict) -> bool:
    _require(evidence["source"] == "FROZEN_DECISION" and evidence["policy_id"] == STANDARD_POLICY)
    _require(_digest(evidence["context_digest"]) and _digest(evidence["decision_receipt_digest"]))
    participating = _weight(evidence["participating_weight"])
    electorate = _weight(evidence["electorate_weight"])
    _require(0 <= participating <= electorate and electorate > 0)
    _require(evidence["outcome"] in ("NO_QUORUM", "REJECTED", "SUPPORTED_PROPOSAL"))
    violation = 2 * participating <= electorate
    _require((evidence["outcome"] == "NO_QUORUM") == violation)
    return violation


def _lexical_violation(evidence: dict) -> bool:
    _require(_digest(evidence["decree_digest"]))
    _require(evidence["matcher_version"] == "blackrod-forbidden-terms-v1")
    _require(evidence["span_units"] == "UNICODE_CODE_POINTS" and type(evidence["matches"]) is list)
    previous_end = 0
    for match in evidence["matches"]:
        _require(type(match) is dict and set(match) == {"term", "text", "start", "end"})
        _require(type(match["term"]) is str and match["term"] in FORBIDDEN_TERMS and type(match["text"]) is str)
        _require(type(match["start"]) is int and type(match["end"]) is int)
        _require(previous_end <= match["start"] < match["end"] and match["end"] - match["start"] == len(match["text"]))
        _require(re.fullmatch(re.escape(match["term"]), match["text"], re.IGNORECASE) is not None)
        previous_end = match["end"]
    return bool(evidence["matches"])


def _violation(predicate_id: str, evidence: dict) -> bool:
    if predicate_id == "FORBIDDEN_TERM_SCREEN":
        return _lexical_violation(evidence)
    _require(_identifier(evidence["session_id"]))
    if predicate_id == "FROZEN_DECISION_QUORUM":
        return _quorum_violation(evidence)
    if predicate_id == "LEGACY_VOTE_COUNT":
        _require(evidence["source"] == "UNAUTHENTICATED_LEGACY_VOTE_COUNT")
        _require(type(evidence["vote_count"]) is int and evidence["vote_count"] >= 0)
        _require(type(evidence["min_quorum"]) is int and 1 <= evidence["min_quorum"] <= 100000)
        return evidence["vote_count"] < evidence["min_quorum"]
    _require(evidence["prior_veto_reason"] is None or type(evidence["prior_veto_reason"]) is str)
    return evidence["prior_veto_reason"] is not None


@dataclass(frozen=True, slots=True)
class BlackrodPredicateCheck:
    """Immutable local evidence; construction does not authenticate its source."""

    predicate_id: str
    status: str
    evidence_json: str
    veto_reason: str | None = None

    def __post_init__(self) -> None:
        _require(type(self.predicate_id) is str and self.predicate_id in _FIELDS)
        _require(type(self.evidence_json) is str)
        try:
            evidence = json.loads(self.evidence_json)
        except (ValueError, RecursionError) as exc:
            raise DomainInvariantError("INVALID_BLACKROD_PREDICATE") from exc
        _require(type(evidence) is dict and set(evidence) == _FIELDS[self.predicate_id])
        _require(canonical_bytes(evidence).decode() == self.evidence_json)
        violation = _violation(self.predicate_id, evidence)
        _require(type(self.status) is str and self.status == ("VIOLATION" if violation else "CLEAR"))
        _require((type(self.veto_reason) is str and bool(self.veto_reason.strip())) if violation else self.veto_reason is None)

    def to_payload(self) -> dict:
        return {"predicate_id": self.predicate_id, "status": self.status,
                "evidence": json.loads(self.evidence_json), "veto_reason": self.veto_reason}


@dataclass(frozen=True, slots=True)
class BlackrodRuleCoverage:
    rule_id: str
    status: str = "NOT_CHECKED"
    reason: str = "NO_ADMITTED_PREDICATE_MAPPING"

    def __post_init__(self) -> None:
        _require(type(self.rule_id) is str and self.rule_id in _PRIME_IDS
                 and type(self.status) is str and self.status == "NOT_CHECKED"
                 and type(self.reason) is str and self.reason == "NO_ADMITTED_PREDICATE_MAPPING",
                 "INVALID_BLACKROD_RULE_COVERAGE")

    def to_payload(self) -> dict:
        return {"rule_id": self.rule_id, "status": self.status, "reason": self.reason}


@dataclass(frozen=True, slots=True)
class BlackrodAuditResult:
    """All three predicates, including evidence after the first refusal."""

    session_id: str
    decree_digest: str
    predicate_checks: tuple[BlackrodPredicateCheck, ...]

    def __post_init__(self) -> None:
        _require(_identifier(self.session_id) and _digest(self.decree_digest), "INVALID_BLACKROD_AUDIT")
        _require(type(self.predicate_checks) is tuple and len(self.predicate_checks) == 3, "INVALID_BLACKROD_AUDIT")
        _require(all(type(check) is BlackrodPredicateCheck for check in self.predicate_checks), "INVALID_BLACKROD_AUDIT")
        identifiers = tuple(check.predicate_id for check in self.predicate_checks)
        _require(identifiers[0] in ("FROZEN_DECISION_QUORUM", "LEGACY_VOTE_COUNT")
                 and identifiers[1:] == ("FORBIDDEN_TERM_SCREEN", "PRIOR_VETO_ABSENCE"), "INVALID_BLACKROD_AUDIT")
        for check in self.predicate_checks:
            check.__post_init__()
            evidence = check.to_payload()["evidence"]
            field = "decree_digest" if check.predicate_id == "FORBIDDEN_TERM_SCREEN" else "session_id"
            _require(evidence[field] == getattr(self, field), "INVALID_BLACKROD_AUDIT")

    @property
    def approved(self) -> bool:
        return all(check.status == "CLEAR" for check in self.predicate_checks)

    @property
    def veto_reason(self) -> str | None:
        return next((check.veto_reason for check in self.predicate_checks if check.status == "VIOLATION"), None)

    @property
    def prime_rules_checked(self) -> tuple[str, ...]:
        return ()

    @property
    def rule_checks(self) -> tuple[BlackrodRuleCoverage, ...]:
        return tuple(BlackrodRuleCoverage(rule_id) for rule_id in _PRIME_IDS)

    def to_payload(self) -> dict:
        return {"schema": "oegov-blackrod-predicate-audit-v1", "session_id": self.session_id,
                "decree_digest": self.decree_digest,
                "predicate_checks": [check.to_payload() for check in self.predicate_checks],
                "rule_checks": [check.to_payload() for check in self.rule_checks],
                "prime_rules_checked": [], "approved": self.approved, "veto_reason": self.veto_reason,
                "scope": "THREE_BOUNDED_PREDICATES_ONLY", "canonical_prime_mapping": "NOT_ESTABLISHED",
                "authority_effect": "None"}


def _check(predicate_id: str, evidence: dict, reason: str | None) -> BlackrodPredicateCheck:
    return BlackrodPredicateCheck(predicate_id, "CLEAR" if reason is None else "VIOLATION",
                                  canonical_bytes(evidence).decode(), reason)


class BlackrodActiveInterceptor:
    """Quorum, literal term screening and prior veto checks before ratification."""

    FORBIDDEN_HYPE_WORDS = FORBIDDEN_TERMS

    def __init__(self, min_quorum: int = 3) -> None:
        _require(type(min_quorum) is int and 1 <= min_quorum <= 100000, "INVALID_BLACKROD_MIN_QUORUM")
        self.min_quorum = min_quorum

    def _quorum_check(self, session: DeliberationSession) -> BlackrodPredicateCheck:
        decision = session.decision
        if decision is not None:
            participating, electorate = decision.participating_weight, decision.context.electorate_weight
            evidence = {"source": "FROZEN_DECISION", "session_id": session.id.value,
                        "context_digest": decision.context.digest.value,
                        "decision_receipt_digest": decision.receipt_digest(session.id.value).value,
                        "policy_id": decision.context.policy_id,
                        "participating_weight": [participating.numerator, participating.denominator],
                        "electorate_weight": [electorate.numerator, electorate.denominator],
                        "outcome": decision.outcome}
            return _check("FROZEN_DECISION_QUORUM", evidence, "QUORUM_BREACH" if decision.outcome == "NO_QUORUM" else None)
        count = len(session.votes)
        reason = f"QUORUM_BREACH: Session has {count} votes, minimum quorum is {self.min_quorum}" if count < self.min_quorum else None
        return _check("LEGACY_VOTE_COUNT", {"source": "UNAUTHENTICATED_LEGACY_VOTE_COUNT",
                      "session_id": session.id.value, "vote_count": count, "min_quorum": self.min_quorum}, reason)

    def audit_session_for_ratification(self, session: DeliberationSession, proposed_decree_text: str) -> BlackrodAuditResult:
        _require(type(proposed_decree_text) is str, "INVALID_BLACKROD_DECREE_TEXT")
        try:
            decree_digest = hashlib.sha256(proposed_decree_text.encode("utf-8")).hexdigest()
        except UnicodeEncodeError as exc:
            raise DomainInvariantError("INVALID_BLACKROD_DECREE_TEXT") from exc
        matches = [{"term": FORBIDDEN_TERMS[match.lastindex - 1], "text": match.group(),
                    "start": match.start(), "end": match.end()} for match in _TERMS.finditer(proposed_decree_text)]
        lexical_reason = f"CLAIM_DISCIPLINE_BREACH: Forbidden term '{matches[0]['term']}' in decree text" if matches else None
        prior_reason = (f"PRIOR_VETO_ACTIVE: Session previously vetoed with reason: {session.blackrod_veto_reason}"
                        if session.blackrod_veto_reason is not None else None)
        return BlackrodAuditResult(session.id.value, decree_digest, (
            self._quorum_check(session),
            _check("FORBIDDEN_TERM_SCREEN", {"decree_digest": decree_digest,
                   "matcher_version": "blackrod-forbidden-terms-v1", "span_units": "UNICODE_CODE_POINTS",
                   "matches": matches}, lexical_reason),
            _check("PRIOR_VETO_ABSENCE", {"session_id": session.id.value,
                   "prior_veto_reason": session.blackrod_veto_reason}, prior_reason),
        ))
