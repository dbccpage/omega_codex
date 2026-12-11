from __future__ import annotations

from dataclasses import dataclass
from .value_objects import EvidenceTraceReport, ExecutionRunRecord, OperadOperation


@dataclass(frozen=True)
class ExecutionPlan:
    operation: OperadOperation
    inputs: tuple[str, ...]
    agent_id: str | None
    output_hint: str | None
    status: str = "DRY_RUN_PLAN"
    authority_effect: str = "None"
