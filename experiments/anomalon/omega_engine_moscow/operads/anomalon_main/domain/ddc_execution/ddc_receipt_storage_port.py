from __future__ import annotations

from typing import Any, Protocol, Sequence
from omega_engine_operations.domain.rop.result import Result
from .errors import OperadDomainError
from .execution import EvaluationOutcome
from .tape import OperadCompositionReceipt
from .value_objects import EvidenceTraceReport, ExecutionRunRecord, OperadOperation


class DdcReceiptStoragePort(Protocol):
    def destination(self, run_id: str, explicit: str | None, vault: str | None) -> str: ...

    def persist(
        self, receipt: OperadCompositionReceipt, path: str
    ) -> Result[str, OperadDomainError]: ...
