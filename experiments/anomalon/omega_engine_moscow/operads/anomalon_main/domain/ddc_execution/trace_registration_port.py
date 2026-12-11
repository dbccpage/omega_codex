"""Explicit issuance; absence alone never authorizes trace initialization."""

from typing import Mapping, Protocol
from omega_engine_operations.domain.rop.result import Result
from .trace_error import TraceError
from .trace_registration import TraceRegistration


class TraceRegistrationPort(Protocol):
    def establish_cutover(self, sources: Mapping[str, str]) -> Result[None, TraceError]: ...

    def issue(
        self, skill_id: str, signature: str, source_digest: str, mode: str
    ) -> Result[TraceRegistration, TraceError]: ...

    def read(self, skill_id: str) -> Result[TraceRegistration, TraceError]: ...

    def activate(self, skill_id: str, trace_id: str) -> Result[None, TraceError]: ...

    def repair_issuance(
        self,
        skill_id: str,
        trace_id: str,
        expected_index_digest: str,
        expected_issuance_digest: str | None,
        previous_control: bytes | None,
        explanation: str,
    ) -> Result[TraceRegistration, TraceError]: ...
