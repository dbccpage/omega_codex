"""Claim ledger: names must resolve; grades must not inflate."""

from __future__ import annotations

from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Mapping

from .grades import Grade, supports


@dataclass(frozen=True)
class Claim:
    id: str
    grade: Grade
    statement: str
    classification: str
    evidence: tuple[str, ...]
    falsifier: str
    extra: Mapping[str, str] = field(default_factory=dict)

    def __post_init__(self) -> None:
        object.__setattr__(self, "extra", MappingProxyType(dict(self.extra)))


class Ledger:
    def __init__(self, known_names: frozenset[str] | None = None) -> None:
        self._claims: dict[str, Claim] = {}
        self._known: set[str] = set(known_names or ())
        self._evidence_grade: dict[str, Grade] = {}

    def add_name(self, name: str, evidence_grade: Grade) -> None:
        self._known.add(name)
        self._evidence_grade[name] = evidence_grade

    def add(self, claim: Claim) -> None:
        if type(claim.grade) is not Grade:
            raise TypeError(
                f"claim {claim.id} grade must be a Grade, got {type(claim.grade).__name__}"
            )
        if claim.id in self._claims:
            raise ValueError(f"duplicate claim id {claim.id}")
        self._claims[claim.id] = claim

    def check_evidence_resolves(self) -> list[str]:
        bad: list[str] = []
        for cid, claim in self._claims.items():
            for name in claim.evidence:
                if name not in self._known:
                    bad.append(f"{cid}:{name}")
        return bad

    def check_grades(self) -> list[str]:
        bad: list[str] = []
        for cid, claim in self._claims.items():
            if not claim.evidence:
                bad.append(cid)
                continue
            # Strongest named evidence must support the claimed grade.
            # A representation receipt listed beside a theorem does not
            # downgrade the theorem; a claim with only representation
            # names cannot be a Derivation.
            strongest: Grade | None = None
            missing = False
            for name in claim.evidence:
                eg = self._evidence_grade.get(name)
                if eg is None:
                    missing = True
                    break
                if strongest is None or int(eg) > int(strongest):
                    strongest = eg
            if missing or strongest is None or not supports(strongest, claim.grade):
                bad.append(cid)
        return bad

    def claims(self) -> tuple[Claim, ...]:
        return tuple(self._claims[k] for k in sorted(self._claims))
