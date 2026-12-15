"""
--- yaml
title: oears_evaluator_adapter
file_name: oears_evaluator.py
file_location: omega_engine_py/omega_factory_interfaces/adapters
status: Goo
invariance_level: Tier 3
logic_system: EPIC-ORT-OEARS-SCALE-004 / S1 evaluator adapter (host gates)
substrate: Python
---

Bind FactoryEvaluator to host-owned measurement surfaces.

Default judge: stage_5 on-demand skip residual honesty (diagnostic only).
Optional pure callable for pytest/hash gates. Never LLM promotion.
AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any, Mapping, Optional, Sequence

from omega_factory_interfaces.evaluator import (
    INTERFACE_ID,
    CallableEvaluator,
    EvaluatorReport,
    EvaluatorRequest,
    HostJudgeFn,
)
from omega_factory_interfaces.types import (
    InterfaceReceipt,
)


def stage5_skip_judge(request: EvaluatorRequest) -> tuple[str, str, Mapping[str, Any]]:
    """Host judge using stage5_on_demand.skip_stage5_on_demand (default automation)."""
    from oears_host.stage5_on_demand import skip_stage5_on_demand

    receipt = skip_stage5_on_demand(
        note=f"factory evaluator gate={request.gate_id} target={request.target_id}"
    )
    payload = (
        receipt.to_dict() if hasattr(receipt, "to_dict") else {"raw": str(receipt)}
    )
    # SKIP is the honest default for stage_5 on-demand automation.
    return (
        "SKIP",
        "stage_5 on-demand default skip (diagnostic; not promotion)",
        {
            "stage5_receipt": payload,
            "gate_id": request.gate_id,
            "target_id": request.target_id,
        },
    )


class OearsEvaluatorAdapter:
    """FactoryEvaluator over host measurement helpers (not LLM)."""

    def __init__(
        self,
        judge: Optional[HostJudgeFn] = None,
        *,
        extra_residuals: Sequence[str] = (),
    ) -> None:
        residuals = tuple(extra_residuals) + (
            "OEARS-SCALE-004-EVALUATOR-HOST-JUDGE-ONLY",
        )
        self._inner = CallableEvaluator(
            judge or stage5_skip_judge,
            surface="OearsEvaluatorAdapter",
            extra_residuals=residuals,
        )

    def evaluate(self, request: EvaluatorRequest) -> EvaluatorReport:
        return self._inner.evaluate(request)

    def describe(self) -> InterfaceReceipt:
        base = self._inner.describe()
        return InterfaceReceipt(
            interface_id=INTERFACE_ID,
            surface="OearsEvaluatorAdapter",
            status=base.status,
            residual_open_ids=base.residual_open_ids,
            notes=base.notes
            + (
                "Default judge: skip_stage5_on_demand",
                "Not LLM promotion",
            ),
            payload={
                "bind": "oears_host.stage5_on_demand.skip_stage5_on_demand",
                "or": "injectable HostJudgeFn",
            },
        )


def default_oears_evaluator() -> OearsEvaluatorAdapter:
    return OearsEvaluatorAdapter()
