"""TransitionRecord — GTLA-shaped host transition (doctrine §7.2).

Default authority_effect = None. Composition of None preserves grade None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Optional, Sequence
from uuid import uuid4

from .kinds import (
    AuthorityKind,
    Grade,
    TransitionEffect,
    effect_default,
    grade_default,
)
from .levels import kind_allowed_at_level


@dataclass(frozen=True)
class RoleIds:
    proposer: str = "unset"
    evaluator: str = "unset"
    authorizer: Optional[str] = None

    def pairwise_distinct_high_assurance(self) -> bool:
        """High-assurance RolePolicy specialization (GTLA2-C13 style)."""
        if self.authorizer is None:
            return False
        return len({self.proposer, self.evaluator, self.authorizer}) == 3


@dataclass(frozen=True)
class TransitionRecord:
    """One morphism on representations at a declared level."""

    level_id: str
    system_id: str
    kind: AuthorityKind
    scope: str
    effect: TransitionEffect = field(default_factory=effect_default)
    grade: Grade = field(default_factory=grade_default)
    obligations_in: tuple[str, ...] = ()
    obligations_out: tuple[str, ...] = ()
    witness_ids: tuple[str, ...] = ()
    residual_digest: str = ""
    role_ids: RoleIds = field(default_factory=RoleIds)
    certificate_id: Optional[str] = None
    refuse_reason: Optional[str] = None
    narrative_ref: Optional[str] = None
    transition_id: str = field(default_factory=lambda: uuid4().hex[:12])

    def __post_init__(self) -> None:
        # frozen dataclass: use object.__setattr__ only if we need validation raises
        if self.effect is TransitionEffect.PROMOTE and not self.certificate_id:
            raise ValueError("Promote effect requires certificate_id")
        if self.effect is TransitionEffect.NONE and self.grade is Grade.PROMOTED:
            raise ValueError("effect None cannot carry grade Promoted")
        if self.effect is TransitionEffect.PROMOTE and self.grade is not Grade.PROMOTED:
            raise ValueError("Promote effect requires grade Promoted")

    @staticmethod
    def none(
        *,
        level_id: str,
        system_id: str,
        kind: AuthorityKind,
        scope: str,
        witness_ids: Sequence[str] = (),
        residual_digest: str = "",
        role_ids: Optional[RoleIds] = None,
        obligations_in: Sequence[str] = (),
        obligations_out: Sequence[str] = (),
    ) -> "TransitionRecord":
        """Factory: default fail-closed transition (AuthorityEffect None)."""
        return TransitionRecord(
            level_id=level_id,
            system_id=system_id,
            kind=kind,
            scope=scope,
            effect=TransitionEffect.NONE,
            grade=Grade.NONE,
            witness_ids=tuple(witness_ids),
            residual_digest=residual_digest,
            role_ids=role_ids or RoleIds(),
            obligations_in=tuple(obligations_in),
            obligations_out=tuple(obligations_out),
        )

    def check_level_kind(self) -> None:
        """Refuse kinds not admitted at this level (registry)."""
        if not kind_allowed_at_level(self.level_id, self.kind):
            raise PermissionError(
                f"kind {self.kind.value} not admitted at level {self.level_id}"
            )

    def check_high_assurance_promote(self) -> None:
        if self.effect is not TransitionEffect.PROMOTE:
            return
        if not self.role_ids.pairwise_distinct_high_assurance():
            raise PermissionError(
                "high-assurance Promote requires pairwise-distinct "
                "proposer, evaluator, authorizer"
            )


class ComposeError(ValueError):
    pass


def compose_none(t1: TransitionRecord, t2: TransitionRecord) -> TransitionRecord:
    """Compose two effect-None transitions (Part I no-creation sketch).

    Preserves grade None. Merges witness and obligation vectors.
    Same system and compatible scope required.
    """
    if t1.effect is not TransitionEffect.NONE or t2.effect is not TransitionEffect.NONE:
        raise ComposeError("compose_none only accepts effect=None transitions")
    if t1.grade is not Grade.NONE or t2.grade is not Grade.NONE:
        raise ComposeError("compose_none requires grade None on both")
    if t1.system_id != t2.system_id:
        raise ComposeError("compose_none requires same system_id (fixed S)")
    # obligations: out of t1 should match in of t2 in a full monoid; prototype merges
    return TransitionRecord(
        level_id=t2.level_id,
        system_id=t1.system_id,
        kind=t2.kind,
        scope=t2.scope if t2.scope else t1.scope,
        effect=TransitionEffect.NONE,
        grade=Grade.NONE,
        obligations_in=t1.obligations_in + t2.obligations_in,
        obligations_out=t1.obligations_out + t2.obligations_out,
        witness_ids=t1.witness_ids + t2.witness_ids,
        residual_digest=t2.residual_digest or t1.residual_digest,
        role_ids=t2.role_ids,
        narrative_ref=t2.narrative_ref or t1.narrative_ref,
    )
