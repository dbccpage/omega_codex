"""Finite regex rule maintenance: emit records without retiring either candidate.

AuthorityEffect: None. GenesisEffect: None.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
import re

from .self_panel import SelfPanel, canonical_sha256, require_digest, require_text


@dataclass(frozen=True, slots=True)
class ClonalCandidate:
    rule_id: str
    target_epitope: str
    match_pattern: str
    parent_id: str | None = None

    def __post_init__(self) -> None:
        for name in ("rule_id", "target_epitope", "match_pattern"):
            require_text(getattr(self, name), name)
        if self.parent_id is not None:
            require_text(self.parent_id, "parent_id")

    @property
    def digest(self) -> str:
        return canonical_sha256(asdict(self))


@dataclass(frozen=True, slots=True)
class KillConditionRefusal:
    clone_id: str
    parent_id: str
    match_pattern: str
    reason: str
    code: str = "INVALID_MATCH_PATTERN"
    authority_effect: str = "None"
    genesis_effect: str = "None"

    def __post_init__(self) -> None:
        for name in ("clone_id", "parent_id", "match_pattern", "reason"):
            require_text(getattr(self, name), name)
        if type(self.code) is not str or self.code != "INVALID_MATCH_PATTERN":
            raise ValueError("invalid refusal code")
        require_text(self.authority_effect, "authority_effect")
        require_text(self.genesis_effect, "genesis_effect")
        if self.authority_effect != "None" or self.genesis_effect != "None":
            raise ValueError("effects must be None")


@dataclass(frozen=True, slots=True)
class KillConditionReceipt:
    receipt_id: str
    clone_id: str
    parent_id: str
    violating_sample_id: str
    violating_sample_digest: str
    clone_digest: str
    parent_digest: str
    self_panel_digest: str
    canonical_hash: str
    # Historical status vocabulary; this function emits a record, not a purge.
    status: str = "PURGED_SELF_REACTIVE"
    authority_effect: str = "None"
    genesis_effect: str = "None"

    def __post_init__(self) -> None:
        for name in ("receipt_id", "clone_id", "parent_id", "violating_sample_id"):
            require_text(getattr(self, name), name)
        for name in ("violating_sample_digest", "clone_digest", "parent_digest",
                     "self_panel_digest", "canonical_hash"):
            require_digest(getattr(self, name), name)
        if type(self.status) is not str or self.status != "PURGED_SELF_REACTIVE":
            raise ValueError("invalid status")
        require_text(self.authority_effect, "authority_effect")
        require_text(self.genesis_effect, "genesis_effect")
        if self.authority_effect != "None" or self.genesis_effect != "None":
            raise ValueError("effects must be None")
        body = asdict(self)
        body.pop("canonical_hash")
        if canonical_sha256(body) != self.canonical_hash:
            raise ValueError("RECEIPT_DIGEST_MISMATCH")

    def matches_inputs(self, clone: ClonalCandidate, parent: ClonalCandidate,
                       panel: SelfPanel) -> bool:
        """Check custody bindings only; recomputable hashes do not authenticate a verdict."""
        if (type(clone) is not ClonalCandidate or type(parent) is not ClonalCandidate
                or type(panel) is not SelfPanel):
            return False
        return (
            self.clone_id == clone.rule_id and self.parent_id == parent.rule_id
            and self.clone_digest == clone.digest and self.parent_digest == parent.digest
            and self.self_panel_digest == panel.sealed_sha256
            and any(e.entry_id == self.violating_sample_id
                    and e.content_sha256 == self.violating_sample_digest for e in panel.entries)
        )


def check_kill_condition(clone: ClonalCandidate, parent: ClonalCandidate,
                         self_panel: SelfPanel) -> tuple[bool, KillConditionReceipt | KillConditionRefusal | None]:
    """Return a typed syntax refusal, first finite-panel match record, or no match.

    Patterns use the pinned source's re.IGNORECASE behavior. Caller-supplied
    patterns/fixtures are the finite replay terms, not a bounded regex service.
    """
    if type(clone) is not ClonalCandidate or type(parent) is not ClonalCandidate:
        raise TypeError("clone and parent must be exact ClonalCandidate values")
    if type(self_panel) is not SelfPanel:
        raise TypeError("self_panel must be an exact SelfPanel")
    if clone.parent_id != parent.rule_id or clone.rule_id == parent.rule_id:
        raise ValueError("PARENT_BINDING_MISMATCH")
    try:
        pattern = re.compile(clone.match_pattern, re.IGNORECASE)
    except (re.error, ValueError, OverflowError) as error:
        return False, KillConditionRefusal(
            clone.rule_id, parent.rule_id, clone.match_pattern,
            f"Invalid regular expression syntax: {error}",
        )
    for entry in self_panel.entries:
        if pattern.search(entry.content):
            body = {
                "clone_id": clone.rule_id, "parent_id": parent.rule_id,
                "violating_sample_id": entry.entry_id,
                "violating_sample_digest": entry.content_sha256,
                "clone_digest": clone.digest, "parent_digest": parent.digest,
                "self_panel_digest": self_panel.sealed_sha256,
                "status": "PURGED_SELF_REACTIVE",
                "authority_effect": "None", "genesis_effect": "None",
            }
            body["receipt_id"] = "KILL-" + canonical_sha256(body)[:12]
            return True, KillConditionReceipt(**body, canonical_hash=canonical_sha256(body))
    return False, None
