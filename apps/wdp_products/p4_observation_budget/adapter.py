"""P4 observation-budget planner.

``omega_wdp::observation_cost`` and ``omega_wdp::distinct_image_completion``
own the priced-suite and WDP-DIM-1 jobs. No host action calls them, so this
legacy pair adapter refuses instead of solving in Python. The distinct v2
action-set path calls the native action_observation owner. AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Mapping

from omega_engine_applications.wdp_products.kernel.contracts import TypedRefusal
from omega_engine_applications.wdp_products.p4_observation_budget.contracts import (
    CompletionTarget,
    Instrument,
    ObservationPlanner,
    SuiteVerdict,
)

OBSERVATION_COST_SOLVE_OWNER = "omega_wdp::observation_cost::solve"
OBSERVATION_COST_VERIFY_OWNER = "omega_wdp::observation_cost::verify_certificate_json"
DISTINCT_IMAGE_SHELF_OWNER = "omega_wdp::distinct_image_completion::produce_shelf"
DISTINCT_IMAGE_COMPLETION_OWNER = "omega_wdp::distinct_image_completion::produce_completion"


def _unexposed(owner: str) -> TypedRefusal:
    return TypedRefusal(
        code="native_owner_unexposed",
        reason=f"no host action calls {owner}; authority_effect=None",
        authority_effect="None",
    )


def _invalid(reason: str) -> TypedRefusal:
    return TypedRefusal(code="invalid_input", reason=reason, authority_effect="None")


class WdpObservationPlanner:
    """Legacy pair/query contract plus independently checked native action-set v2."""

    def plan_actions(self, request: dict, *, native_host=None):
        """Version-2 action-set path; legacy pair/query contracts remain unchanged."""
        from .action_native import NativeActionHost
        return (native_host or NativeActionHost()).plan_and_verify(request)

    def __init__(
        self,
        outcome_map: Mapping[str, Mapping[str, str]] | None = None,
        *,
        visible_map: Mapping[str, str] | None = None,
        query_map: Mapping[str, str] | None = None,
    ) -> None:
        self.outcome_map: dict[str, dict[str, str]] = (
            {k: dict(v) for k, v in outcome_map.items()} if outcome_map is not None else {}
        )
        self.visible_map: dict[str, str] = dict(visible_map) if visible_map is not None else {}
        self.query_map: dict[str, str] = dict(query_map) if query_map is not None else {}

    def plan(
        self, instruments: tuple[Instrument, ...], target: CompletionTarget
    ) -> SuiteVerdict | TypedRefusal:
        refusal = self._structural(instruments, target)
        if refusal is not None:
            return refusal
        return _unexposed(OBSERVATION_COST_SOLVE_OWNER)

    def verify(
        self,
        instruments: tuple[Instrument, ...],
        target: CompletionTarget,
        verdict: SuiteVerdict,
    ) -> TypedRefusal:
        if not isinstance(verdict, SuiteVerdict):
            return _invalid("verdict must be a SuiteVerdict")
        refusal = self._structural(instruments, target)
        if refusal is not None:
            return refusal
        return _unexposed(OBSERVATION_COST_VERIFY_OWNER)

    def _structural(
        self, instruments: tuple[Instrument, ...], target: CompletionTarget
    ) -> TypedRefusal | None:
        if not isinstance(instruments, tuple) or any(
            not isinstance(inst, Instrument) for inst in instruments
        ):
            return _invalid("instruments must be a tuple of Instrument instances")
        if not isinstance(target, CompletionTarget):
            return _invalid("target must be a CompletionTarget instance")
        if not instruments:
            return _invalid("instruments menu must be non-empty")

        inst_ids = [inst.instrument_id for inst in instruments]
        if len(set(inst_ids)) != len(inst_ids):
            return TypedRefusal(
                code="duplicate_instrument",
                reason="instrument_id values must be unique",
                authority_effect="None",
            )

        states: list[str] = []
        for pair in target.pairs_to_separate:
            if (
                not isinstance(pair, tuple)
                or len(pair) != 2
                or not isinstance(pair[0], str)
                or not isinstance(pair[1], str)
                or not pair[0]
                or not pair[1]
                or pair[0] == pair[1]
            ):
                return TypedRefusal(
                    code="invalid_pair",
                    reason=f"pairs_to_separate requires distinct non-empty state labels, got {pair!r}",
                    authority_effect="None",
                )
            for label in pair:
                if label not in states:
                    states.append(label)

        for inst in instruments:
            price = Fraction(inst.price)
            if price <= 0:
                return TypedRefusal(
                    code="invalid_price",
                    reason=f"observation_cost requires positive instrument prices, got {inst.price!r}",
                    authority_effect="None",
                )
            state_outcomes = self.outcome_map.get(inst.instrument_id)
            if state_outcomes is None:
                return TypedRefusal(
                    code="unknown_instrument",
                    reason=f"no outcome table registered for instrument {inst.instrument_id!r}",
                    authority_effect="None",
                )
            for label in states:
                if label not in state_outcomes:
                    return TypedRefusal(
                        code="missing_state_outcome",
                        reason=f"instrument {inst.instrument_id!r} missing outcome for state {label!r}",
                        authority_effect="None",
                    )
        return None


def plan_distinct_image_shelf(
    source: object,
    repair: object,
    observer: object,
    instruments: tuple[Instrument, ...],
    shelf_rows: tuple[object, ...],
    target: CompletionTarget,
) -> SuiteVerdict | TypedRefusal:
    """Name ``produce_shelf``. Linear algebra stays in ``omega_wdp``."""
    if (
        not isinstance(instruments, tuple)
        or any(not isinstance(inst, Instrument) for inst in instruments)
        or not isinstance(shelf_rows, tuple)
        or not isinstance(target, CompletionTarget)
    ):
        return _invalid("shelf inputs must be Instrument tuples, a row tuple, and a CompletionTarget")
    if len(instruments) != len(shelf_rows):
        return _invalid("instruments and shelf_rows must have identical length")
    if source is None or repair is None or observer is None:
        return _invalid("source, repair, and observer are required")
    return _unexposed(DISTINCT_IMAGE_SHELF_OWNER)


def map_completion_target_to_distinct_image(
    source: object,
    repair: object,
    observer: object,
    target: CompletionTarget,
) -> dict[str, object] | TypedRefusal:
    """Name ``produce_completion``. This function does not return a minimum dimension."""
    if not isinstance(target, CompletionTarget):
        return _invalid("target must be a CompletionTarget instance")
    if source is None or repair is None or observer is None:
        return _invalid("source, repair, and observer are required")
    return _unexposed(DISTINCT_IMAGE_COMPLETION_OWNER)


_check_protocol: ObservationPlanner = WdpObservationPlanner()
