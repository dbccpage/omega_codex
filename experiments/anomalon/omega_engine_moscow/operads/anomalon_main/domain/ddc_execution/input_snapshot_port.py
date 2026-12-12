"""Infrastructure prepares immutable evaluator inputs before reservation."""

from typing import Protocol, Sequence
from omega_engine_operations.domain.rop.result import Result
from .evaluator_descriptor import EvaluatorDescriptor
from .input_snapshot import InputSnapshot
from .trace_error import TraceError


class InputSnapshotPort(Protocol):
    def prepare(
        self, inputs: Sequence[str], descriptor: EvaluatorDescriptor
    ) -> Result[tuple[InputSnapshot, ...], TraceError]: ...
