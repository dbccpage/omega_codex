"""Minimal OmegaEnginePipeline (Python prototype, item 5a seed)."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Sequence

from .interfaces import IOperator, IRepresentation
from .kinds import AuthorityKind, TransitionEffect
from .transition import TransitionRecord, compose_none


@dataclass
class SimpleRepresentation:
    """Toy IRepresentation for tests / prompt path seeds."""

    rep_id: str
    level: str = "OMEGA_HOST"
    payload: str = ""

    def representation_id(self) -> str:
        return self.rep_id

    def level_id(self) -> str:
        return self.level


# Satisfy interface structurally for type checkers that care
IRepresentation.register(SimpleRepresentation)  # type: ignore[attr-defined]


@dataclass
class IdentityOperator:
    """No-op Evaluate operator with effect None."""

    op_name: str = "identity"
    op_kind: AuthorityKind = AuthorityKind.EVALUATE

    def name(self) -> str:
        return self.op_name

    def kind(self) -> AuthorityKind:
        return self.op_kind

    def apply(
        self,
        source: IRepresentation,
        *,
        system_id: str,
        scope: str,
    ) -> tuple[IRepresentation, TransitionRecord]:
        rec = TransitionRecord.none(
            level_id=source.level_id(),
            system_id=system_id,
            kind=self.op_kind,
            scope=scope,
            witness_ids=(f"id:{source.representation_id()}",),
            residual_digest="",
        )
        rec.check_level_kind()
        return source, rec


IOperator.register(IdentityOperator)  # type: ignore[attr-defined]


@dataclass
class OmegaEnginePipeline:
    """Compose operators; all default effect None; no silent Promote."""

    operators: Sequence[IOperator] = field(default_factory=list)

    def steps(self) -> Sequence[IOperator]:
        return self.operators

    def run(
        self,
        source: IRepresentation,
        *,
        system_id: str,
        scope: str,
    ) -> tuple[IRepresentation, Sequence[TransitionRecord]]:
        current = source
        records: list[TransitionRecord] = []
        composed: TransitionRecord | None = None
        for op in self.operators:
            current, rec = op.apply(current, system_id=system_id, scope=scope)
            if rec.effect is not TransitionEffect.NONE:
                raise PermissionError(
                    f"pipeline refuses non-None effect without certificate path: "
                    f"{op.name()} effect={rec.effect}"
                )
            records.append(rec)
            composed = rec if composed is None else compose_none(composed, rec)
        return current, records
