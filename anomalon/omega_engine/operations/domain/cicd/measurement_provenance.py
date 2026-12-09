"""Typed measurement provenance domain logic (STORY-034-002).

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/domain/cicd (STORY-034-002)
Claim: urn:omega:operations:cicd:measurement_provenance:v1
Scope fence: Pure domain provenance evaluation over measured facts; creates no execution authority.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from enum import Enum, auto
from typing import Any


class Provenance(Enum):
    MEASURED = auto()
    INJECTED = auto()
    NOT_MEASURED = auto()


@dataclass(frozen=True, slots=True)
class MeasuredFact:
    name: str
    value: Any
    provenance: Provenance


def evaluate_admission_provenance(
    facts: Sequence[MeasuredFact],
    strict_mode: bool = False,
    required_facts: Sequence[str] | None = None,
) -> tuple[bool, str]:
    """Evaluate whether measured facts satisfy provenance requirements."""
    if required_facts is None:
        required_facts = ["worktree_clean"]

    fact_map = {f.name: f for f in facts}

    for req in required_facts:
        if req not in fact_map:
            return False, f"PROVENANCE_REFUSED_MISSING_REQUIRED_FACT:{req}"

        fact = fact_map[req]
        if strict_mode and fact.provenance != Provenance.MEASURED:
            return False, f"PROVENANCE_REFUSED_UNTRUSTED_PROVENANCE:{req}:{fact.provenance.name}"

    return True, "PROVENANCE_PASS"
