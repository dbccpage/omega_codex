"""P2 provenance-gated output layer: typed validator skeleton.

The twelve steps follow the order of WDP Appendix G.5 (observation and
measurement validator). A gate emits a claim only with a receipt and an empty
failure list. AuthorityEffect: None.
"""

from __future__ import annotations

from enum import Enum
from typing import Literal, Protocol

from pydantic import Field, model_validator

from omega_engine_applications.wdp_products.base import FrozenModel
from omega_engine_applications.wdp_products.kernel.contracts import ReceiptRecord, TypedRefusal


class G5Step(str, Enum):
    IDS = "interaction_and_registration_ids"
    RAW_RECORD_HASH = "raw_record_hash"
    WITNESS_SEMANTICS = "witness_semantics_names_target_and_context"
    RE_ACCESS = "re_access"
    LADDER_ACCEPT = "ladder_predicates_reproduce_accept"
    MEASURAND = "measurand_distinct_and_types_match"
    UNIT_SCALE = "unit_and_scale"
    CALIBRATION_RANGE = "calibration_covers_range"
    UNCERTAINTY = "uncertainty_and_error_procedures_named"
    PROVENANCE_CHAIN = "provenance_chain_complete"
    TRACEABILITY = "traceability_verifies_when_claimed"
    AUTHORITY_SEPARATE = "authority_decision_stored_separately"


class ValidationFailure(FrozenModel):
    step: G5Step
    detail: str = Field(min_length=1)


class ValidationReport(FrozenModel):
    """Structured failure list, as G.5 requires.

    A pass is an empty list plus a receipt; a fail is a nonempty list and no receipt.
    No third state exists.
    """

    claim_id: str = Field(min_length=1)
    failures: tuple[ValidationFailure, ...] = ()
    receipt: ReceiptRecord | None = None
    authority_effect: Literal["None"] = "None"

    @property
    def emitted(self) -> bool:
        return not self.failures

    @model_validator(mode="after")
    def _receipt_iff_pass(self) -> ValidationReport:
        if self.failures and self.receipt is not None:
            raise ValueError("a failing report carries no receipt")
        if not self.failures and self.receipt is None:
            raise ValueError("a passing report carries the receipt that binds the claim")
        if self.receipt is not None and self.claim_id not in self.receipt.claim_ids:
            raise ValueError("receipt must name the gated claim")
        return self


class OutputGate(Protocol):
    """Validates a candidate output and either emits it with a receipt or refuses."""

    def gate(self, claim_id: str, record: object) -> ValidationReport | TypedRefusal: ...


for _model in (ValidationFailure, ValidationReport):
    _model.model_rebuild()
