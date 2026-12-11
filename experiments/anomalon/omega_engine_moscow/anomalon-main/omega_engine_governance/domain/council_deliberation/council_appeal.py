"""A new proceeding on retained decision evidence, without overruling its source. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass

from omega_engine_governance.domain.council_deliberation.appeal_source import AppealSourceSnapshot
from omega_engine_governance.domain.council_deliberation.council_profile import CouncilProfile
from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilDecision,
    DecisionContext,
    canonical_bytes,
    content_digest,
    require_identifier,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

SCHEMA = "oegov-council-appeal-v1"
MAX_APPEAL_BYTES = 4 * 1024 * 1024
MAX_APPEAL_DEPTH = 8


def _digest(value: Digest) -> None:
    if type(value) is not Digest or value != Digest.sha256(value):
        raise DomainInvariantError("INVALID_APPEAL_DIGEST")


def _text(value: str, limit: int) -> None:
    if type(value) is not str or not value.strip() or len(value.encode("utf-8")) > limit:
        raise DomainInvariantError("INVALID_APPEAL_TEXT")


@dataclass(frozen=True, slots=True)
class CouncilAppealCommand:
    child_session_id: str
    request_id: str
    expected_source_revision: int
    source_context_digest: Digest
    source_receipt_digest: Digest
    profile_id: str
    profile_digest: Digest
    route_kind: str
    motion_id: str
    topic: str
    reason: str
    new_evidence_text: str

    def __post_init__(self) -> None:
        for value in (self.child_session_id, self.request_id, self.profile_id, self.motion_id):
            require_identifier(value)
        for value in (self.source_context_digest, self.source_receipt_digest, self.profile_digest):
            _digest(value)
        if type(self.expected_source_revision) is not int or not 1 <= self.expected_source_revision < (1 << 63):
            raise DomainInvariantError("INVALID_SESSION_REVISION")
        if type(self.route_kind) is not str or self.route_kind not in ("ESCALATION", "PEER_REVIEW"):
            raise DomainInvariantError("APPEAL_ROUTE_REFUSED")
        try:
            for value, limit in ((self.topic, 1024), (self.reason, 8192), (self.new_evidence_text, 65536)):
                _text(value, limit)
        except UnicodeError as exc:
            raise DomainInvariantError("INVALID_APPEAL_TEXT") from exc

    def to_payload(self) -> dict:
        return {"child_session_id": self.child_session_id, "request_id": self.request_id,
                "expected_source_revision": self.expected_source_revision,
                "source_context_digest": self.source_context_digest.value,
                "source_receipt_digest": self.source_receipt_digest.value,
                "profile_id": self.profile_id, "profile_digest": self.profile_digest.value,
                "route_kind": self.route_kind, "motion_id": self.motion_id, "topic": self.topic,
                "reason": self.reason, "new_evidence_text": self.new_evidence_text}

    @classmethod
    def from_payload(cls, payload: dict) -> CouncilAppealCommand:
        try:
            if type(payload) is not dict:
                raise ValueError("Invalid appeal command")
            fields = dict(payload)
            for name in ("source_context_digest", "source_receipt_digest", "profile_digest"):
                if type(fields[name]) is not str:
                    raise ValueError("Invalid appeal command digest")
                fields[name] = Digest.sha256(fields[name])
            result = cls(**fields)
            if canonical_bytes(result.to_payload()) != canonical_bytes(payload):
                raise ValueError("Noncanonical appeal command")
            return result
        except (ValueError, TypeError, KeyError, AttributeError) as exc:
            raise DomainInvariantError("INVALID_APPEAL_COMMAND") from exc

    def digest(self, source_session_id: str) -> Digest:
        self.__post_init__()
        require_identifier(source_session_id)
        return content_digest(canonical_bytes({"schema": "oegov-appeal-command-v1",
            "source_session_id": source_session_id, **self.to_payload()}))

    @property
    def new_evidence_digest(self) -> Digest:
        return content_digest(self.new_evidence_text.encode("utf-8"))


def require_appeal_route(source: DecisionContext, target: DecisionContext, route_kind: str) -> None:
    jurisdiction = source.jurisdiction
    if (jurisdiction is None or target.jurisdiction != jurisdiction
            or source.council_id == target.council_id
            or (source.contract_digest, source.policy_id) != (target.contract_digest, target.policy_id)):
        raise DomainInvariantError("APPEAL_ROUTE_REFUSED")
    if not any(route.source_council_id == source.council_id and route.target_council_id == target.council_id
               and route.kind == route_kind for route in jurisdiction.routes):
        raise DomainInvariantError("APPEAL_ROUTE_REFUSED")
    try:
        target.require_decision_scope()
    except DomainInvariantError as exc:
        raise DomainInvariantError("APPEAL_TARGET_SCOPE_REFUSED") from exc


def source_principals(source: AppealSourceSnapshot) -> set[str]:
    principals: set[str] = set()
    for _ in range(MAX_APPEAL_DEPTH):
        principals.update(ballot.principal_id for ballot in source.decision.ballots)
        if source.prior_appeal is None:
            return principals
        source = source.prior_appeal.source
    raise DomainInvariantError("APPEAL_DEPTH_EXCEEDED")


def _source_session_ids(source: AppealSourceSnapshot) -> set[str]:
    identifiers: set[str] = set()
    for _ in range(MAX_APPEAL_DEPTH):
        identifiers.add(source.session_id)
        if source.prior_appeal is None:
            return identifiers
        source = source.prior_appeal.source
    raise DomainInvariantError("APPEAL_DEPTH_EXCEEDED")


@dataclass(frozen=True, slots=True)
class CouncilAppealLink:
    command: CouncilAppealCommand
    source: AppealSourceSnapshot
    child_context_digest: Digest
    command_digest: Digest
    link_digest: Digest

    def __post_init__(self) -> None:
        if type(self.command) is not CouncilAppealCommand or type(self.source) is not AppealSourceSnapshot:
            raise DomainInvariantError("INVALID_APPEAL_LINK")
        self.command.__post_init__()
        source_principals(self.source)
        self.source.__post_init__()
        for value in (self.child_context_digest, self.command_digest, self.link_digest):
            _digest(value)

    @property
    def binding_digest(self) -> Digest:
        return content_digest(canonical_bytes({"schema": "oegov-appeal-binding-v1",
            "source_snapshot_digest": self.source.digest.value, "command_digest": self.command_digest.value}))

    @property
    def evidence_digest(self) -> Digest:
        return content_digest(self.evidence_text.encode("utf-8"))

    @property
    def evidence_text(self) -> str:
        return canonical_bytes({"schema": "oegov-appeal-evidence-v1",
            "source_snapshot_digest": self.source.digest.value,
            "new_evidence_digest": self.command.new_evidence_digest.value}).decode()

    @property
    def motion_text(self) -> str:
        return canonical_bytes({"schema": "oegov-appeal-motion-v1", "source_session_id": self.source.session_id,
            "source_context_digest": self.source.decision.context.digest.value,
            "source_receipt_digest": self.source.receipt_digest.value,
            "source_snapshot_digest": self.source.digest.value,
            "profile_id": self.command.profile_id, "profile_digest": self.command.profile_digest.value,
            "route_kind": self.command.route_kind, "reason": self.command.reason,
            "new_evidence_digest": self.command.new_evidence_digest.value, "authority_effect": "None"}).decode()

    def to_payload(self) -> dict:
        return {"schema": SCHEMA, "command": self.command.to_payload(), "command_digest": self.command_digest.value,
                "source": self.source.to_payload(), "source_snapshot_digest": self.source.digest.value,
                "evidence_text": self.evidence_text,
                "child_context_digest": self.child_context_digest.value,
                "link_digest": self.link_digest.value, "authority_effect": "None"}

    def _digest(self) -> Digest:
        payload = self.to_payload()
        del payload["link_digest"]
        raw = canonical_bytes(payload)
        if len(raw) > MAX_APPEAL_BYTES:
            raise DomainInvariantError("APPEAL_EVIDENCE_TOO_LARGE")
        return content_digest(raw)

    @classmethod
    def for_command(cls, command: CouncilAppealCommand, source: AppealSourceSnapshot,
                    profile: CouncilProfile) -> tuple[CouncilAppealLink, DecisionContext]:
        placeholder = Digest.sha256("0" * 64)
        draft = cls(command, source, placeholder, command.digest(source.session_id), placeholder)
        context = profile.context_for(command.motion_id, 1, draft.motion_text, draft.evidence_digest,
                                      appeal_binding=draft.binding_digest)
        bound = cls(command, source, context.digest, draft.command_digest, placeholder)
        link = cls(command, source, context.digest, draft.command_digest, bound._digest())
        link.validate_for(command.child_session_id, CouncilDecision(context), command.topic, link.motion_text)
        return link, context

    def validate_for(self, child_session_id: str, decision: CouncilDecision, topic: str, motion_text: str) -> None:
        self.__post_init__()
        command, source = self.command, self.source
        if (child_session_id != command.child_session_id or child_session_id in _source_session_ids(source)
                or command.expected_source_revision != source.storage_revision
                or command.source_context_digest != source.decision.context.digest
                or command.source_receipt_digest != source.receipt_digest
                or command.new_evidence_digest == source.decision.context.evidence_digest
                or command.digest(source.session_id) != self.command_digest or self._digest() != self.link_digest):
            raise DomainInvariantError("INVALID_APPEAL_LINK")
        self._validate_child(decision, topic, motion_text)

    def _validate_child(self, decision: CouncilDecision, topic: str, motion_text: str) -> None:
        if type(decision) is not CouncilDecision:
            raise DomainInvariantError("INVALID_APPEAL_LINK")
        context = decision.context
        context.__post_init__()
        decision.__post_init__()
        profile = CouncilProfile(self.command.profile_id, context.council_id, context.roster_revision,
            context.seats, context.contract_digest, context.policy_id, context.jurisdiction)
        if (profile.digest != self.command.profile_digest or context.digest != self.child_context_digest
                or context != profile.context_for(self.command.motion_id, 1, self.motion_text, self.evidence_digest,
                                                  appeal_binding=self.binding_digest)
                or topic != self.command.topic or motion_text != self.motion_text):
            raise DomainInvariantError("INVALID_APPEAL_LINK")
        require_appeal_route(self.source.decision.context, context, self.command.route_kind)
        if any(ballot.session_id != self.command.child_session_id for ballot in decision.ballots):
            raise DomainInvariantError("INVALID_APPEAL_LINK")
        if any(ballot.principal_id in source_principals(self.source) for ballot in decision.ballots):
            raise DomainInvariantError("APPEAL_PRINCIPAL_CONFLICT")
