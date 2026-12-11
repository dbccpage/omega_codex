"""The exact request reserved before evaluator entry."""

from dataclasses import dataclass

from .evaluator_descriptor import EvaluatorDescriptor
from .input_snapshot import InputSnapshot


@dataclass(frozen=True)
class TraceRequest:
    trace_id: str
    operation_id: str
    skill_id: str
    agent_id: str
    signature: str
    evaluator: EvaluatorDescriptor
    inputs: tuple[InputSnapshot, ...]
    output_hint: str | None = None
    expected_report_digest: str | None = None

    def to_dict(self) -> dict:
        return {
            "trace_id": self.trace_id,
            "operation_id": self.operation_id,
            "skill_id": self.skill_id,
            "agent_id": self.agent_id,
            "signature": self.signature,
            "evaluator": self.evaluator.to_dict(),
            "inputs": [item.to_dict() for item in self.inputs],
            "output_hint": self.output_hint,
            "expected_report_digest": self.expected_report_digest,
        }
