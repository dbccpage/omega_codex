"""A fresh reservation's process-local, one-use execution permission."""

from typing import Protocol
from omega_engine_operations.domain.rop.result import Result
from .trace_error import TraceError
from .trace_request import TraceRequest


class ExecutionGrantPort(Protocol):
    request: TraceRequest
    request_digest: str
    secret_digest: str

    def consume(self) -> Result[None, TraceError]: ...

    def verify_completion(self) -> Result[None, TraceError]: ...
