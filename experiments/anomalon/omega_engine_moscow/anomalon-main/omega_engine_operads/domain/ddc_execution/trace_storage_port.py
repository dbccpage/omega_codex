"""Typed trace lifecycle; callers never recreate history implicitly."""

from typing import Protocol
from omega_engine_operations.domain.rop.result import Result
from .evidence_trace_report import EvidenceTraceReport
from .execution_grant_port import ExecutionGrantPort
from .execution_run_record import ExecutionRunRecord
from .trace_error import TraceError
from .trace_request import TraceRequest
from .trace_reservation import TraceReservation
from .trace_status import TraceStatus


class TraceStoragePort(Protocol):
    def load_trace(self, skill_id: str) -> Result[EvidenceTraceReport, TraceError]: ...
    def register_trace(
        self, skill_id: str, signature: str, source_digest: str
    ) -> Result[str, TraceError]: ...
    def repair_provisioning(
        self,
        skill_id: str,
        trace_id: str,
        expected_index_digest: str,
        expected_issuance_digest: str | None,
        expected_control_digest: str | None,
        explanation: str,
    ) -> Result[str, TraceError]: ...
    def initialize_trace(self, skill_id: str, trace_id: str) -> Result[TraceStatus, TraceError]: ...
    def adopt_trace(
        self, skill_id: str, signature: str, source_digest: str, expected_report_digest: str
    ) -> Result[TraceStatus, TraceError]: ...
    def reserve(self, request: TraceRequest) -> Result[TraceReservation, TraceError]: ...
    def append_run(
        self, grant: ExecutionGrantPort, record: ExecutionRunRecord
    ) -> Result[TraceStatus, TraceError]: ...
    def record_refusal(
        self, grant: ExecutionGrantPort, error: object
    ) -> Result[TraceStatus, TraceError]: ...
    def status(
        self, skill_id: str, trace_id: str | None = None, operation_id: str | None = None
    ) -> Result[TraceStatus, TraceError]: ...
    def recover(self, skill_id: str) -> Result[TraceStatus, TraceError]: ...
    def close_unknown(
        self,
        skill_id: str,
        trace_id: str,
        operation_id: str,
        request_digest: str,
        expected_control_digest: str,
        explanation: str,
    ) -> Result[TraceStatus, TraceError]: ...
