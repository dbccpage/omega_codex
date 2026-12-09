"""P4 Observation-Budget Planner Use Case (PROD-P4).

Zero infrastructure imports; depends strictly on cognitive_operations domain
Result and Refusal contracts. Plans least-cost instrument suites separating
target distinctions (PROD-P4-NEXT-1, PROD-P4-KILL) and least-cost adaptive
procedures preserving enabled future operations (REV-SMRM-P4-FUTURE).

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Mapping, Protocol

from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Result


@dataclass(frozen=True, slots=True)
class ActionObservationRequest:
    """Versioned finite action-set request; zero instruments are admissible."""

    payload: Mapping[str, object]


@dataclass(frozen=True, slots=True)
class ObservationBudgetRequest:
    outcome_map: Mapping[str, Mapping[str, str]]
    instrument_prices: Mapping[str, str]
    pairs_to_separate: tuple[tuple[str, str], ...]
    preserve_future_operations: bool = True


class ObservationBudgetPlannerPort(Protocol):
    """Port for exact observation-budget planning and future-operation preservation."""

    def plan_and_verify(
        self, request: ObservationBudgetRequest | ActionObservationRequest
    ) -> Result[dict[str, object], Refusal]: ...


def plan_observation_budget(
    request: ObservationBudgetRequest | ActionObservationRequest,
    planner: ObservationBudgetPlannerPort,
) -> Result[dict[str, object], Refusal]:
    """Run the P4 observation-budget planner and verify the resulting suite."""
    if isinstance(request, ActionObservationRequest):
        if not isinstance(request.payload, Mapping):
            return Err(Refusal(RefusalCode.UNSUPPORTED_SUBJECT, "action payload must be a mapping"))
        return planner.plan_and_verify(request)
    if not request.instrument_prices or not request.pairs_to_separate:
        return Err(
            Refusal(
                RefusalCode.SUBJECT_MISSING,
                "instrument_prices and pairs_to_separate must be non-empty",
            )
        )
    return planner.plan_and_verify(request)
