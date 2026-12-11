from __future__ import annotations

from dataclasses import dataclass
from .execution_run_record import ExecutionRunRecord


@dataclass(frozen=True)
class EvidenceTraceReport:
    """Immutable aggregate evidence trace ledger state."""

    schema: str
    skill_name: str
    signature: str
    total_runs: int
    contractive_runs: int
    required_contractive_runs: int
    residual_evidence_bar_satisfied: bool
    authority_effect: str
    runs: tuple[ExecutionRunRecord, ...]

    def __post_init__(self) -> None:
        if not isinstance(self.runs, tuple):
            object.__setattr__(self, "runs", tuple(self.runs))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        assert isinstance(other, EvidenceTraceReport)
        return (
            self.schema == other.schema
            and self.skill_name == other.skill_name
            and (self.signature == other.signature)
            and (self.total_runs == other.total_runs)
            and (self.contractive_runs == other.contractive_runs)
            and (self.required_contractive_runs == other.required_contractive_runs)
            and (self.residual_evidence_bar_satisfied == other.residual_evidence_bar_satisfied)
            and (self.authority_effect == other.authority_effect)
            and (self.runs == other.runs)
        )

    def __hash__(self) -> int:
        return hash(
            (
                type(self),
                self.schema,
                self.skill_name,
                self.signature,
                self.total_runs,
                self.contractive_runs,
                self.required_contractive_runs,
                self.residual_evidence_bar_satisfied,
                self.authority_effect,
                self.runs,
            )
        )
