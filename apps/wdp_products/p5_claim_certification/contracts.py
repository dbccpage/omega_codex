"""P5 continuous claim-ledger certification: typed skeleton.

Statuses are WDP Chapter 20's status algebra; evidence pointers are the eight
of Appendix D.3; propagation follows the 21.11 dependency-aware audit.
A missing pointer is unknown, never a pass. AuthorityEffect: None.
"""

from __future__ import annotations

from enum import Enum
from typing import Literal, Protocol

from pydantic import Field, model_validator

from omega_engine_applications.wdp_products.base import FrozenModel
from omega_engine_applications.wdp_products.kernel.contracts import TypedRefusal


class Status(str, Enum):
    PROVED = "Proved"
    REFUTED = "Refuted"
    UNDETERMINED = "Undetermined"
    OUTSIDE_PROFILE = "OutsideProfile"
    REFUSED = "Refused"


class EvidencePointers(FrozenModel):
    """The eight D.3 pointers. ``None`` means unknown."""

    prose_statement: str | None = None
    claim_ledger_row: str | None = None
    implementation: str | None = None
    tests: str | None = None
    formal_theorem: str | None = None
    axiom_or_import_report: str | None = None
    source_revision_and_hash: str | None = None
    release_artifact: str | None = None

    def missing(self) -> tuple[str, ...]:
        return tuple(name for name, value in self.model_dump().items() if value is None)


class ClaimNode(FrozenModel):
    claim_id: str = Field(min_length=1)
    status: Status
    evidence: EvidencePointers
    depends_on: tuple[str, ...] = ()
    authority_effect: Literal["None"] = "None"

    @model_validator(mode="after")
    def _no_self_dependency(self) -> ClaimNode:
        if self.claim_id in self.depends_on:
            raise ValueError("a claim cannot depend on itself")
        return self


class CertificationService(Protocol):
    """Recomputes statuses after a change and reports which claims moved."""

    def certify(
        self, ledger: tuple[ClaimNode, ...], changed: tuple[str, ...]
    ) -> tuple[ClaimNode, ...] | TypedRefusal: ...


for _model in (EvidencePointers, ClaimNode):
    _model.model_rebuild()
