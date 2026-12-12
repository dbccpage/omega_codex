"""Inward ports for documentation-integrity application orchestration."""

from __future__ import annotations

from typing import Any, Protocol

from omega_engine_pfp.domain.shared_kernel.result import Result

from .models import ExecutionReceipt, FindingLedger, IntegrityRefusal, IntegrityRequest


class ClockPort(Protocol):
    def now(self) -> str: ...


class DocumentationIntegrityGatewayPort(Protocol):
    def execute(
        self, request: IntegrityRequest, started_at: str
    ) -> Result[ExecutionReceipt, IntegrityRefusal]: ...


class FindingOutputPort(Protocol):
    def emit(self, findings: FindingLedger) -> None: ...
    def info(self, message: str) -> None: ...


class FileSystemPort(Protocol):
    def read_text(self, path: Any) -> str: ...
    def write_text_atomic(self, path: Any, text: str) -> None: ...
    def is_file(self, path: Any) -> bool: ...


class ProcessPort(Protocol):
    def run(
        self, argv: tuple[str, ...], cwd: Any, input_bytes: bytes | None = None
    ) -> tuple[int, bytes, bytes]: ...
