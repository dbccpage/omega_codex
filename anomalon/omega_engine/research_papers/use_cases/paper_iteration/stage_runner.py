"""6-Stage OEARS pipeline stage runner (Clean Architecture Use Case)."""

from __future__ import annotations

from dataclasses import dataclass
from typing import List


@dataclass(frozen=True)
class StageResult:
    stage_number: int
    stage_name: str
    status: str
    output_message: str
    evidence_eligible: bool = False

    def __post_init__(self) -> None:
        if (
            type(self.stage_number) is not int
            or self.stage_number < 0
            or type(self.stage_name) is not str
            or not self.stage_name
            or type(self.output_message) is not str
            or type(self.status) is not str
            or self.status != "NOT_ATTEMPTED"
            or self.evidence_eligible is not False
        ):
            raise ValueError("STAGE_RESULT_IS_NOT_EXECUTION_EVIDENCE")


class StageRunnerUseCase:
    """Orchestrates sequential 6-stage OEARS execution protocol."""

    STAGES: List[str] = [
        "Stage 0: Pre-flight Audit & Unicode Hygiene",
        "Stage 1: Lean 4 Proof Obligations & Hyp Ledger Check",
        "Stage 2: Python Replay Shape Projection",
        "Stage 3: Hardline Soviet Test Quality Audit",
        "Stage 4: Public Object Build & Pandoc PDF Compilation",
        "Stage 5: OMC Red-Team Adversarial Audit",
    ]

    def execute_all_stages(self, paper_path_str: str, dev_only: bool = False) -> List[StageResult]:
        results: List[StageResult] = []
        for i, name in enumerate(self.STAGES):
            if dev_only and i >= 4:
                results.append(
                    StageResult(
                        stage_number=i,
                        stage_name=name,
                        status="NOT_ATTEMPTED",
                        output_message=(
                            f"Skipped in dev-only mode (fast iterative loop); {name} bypassed "
                            f"for {paper_path_str}"
                        ),
                    )
                )
            else:
                results.append(
                    StageResult(
                        stage_number=i,
                        stage_name=name,
                        status="NOT_ATTEMPTED",
                        output_message=(
                            f"Eligibility projection only; {name} was not executed "
                            f"for {paper_path_str}"
                        ),
                    )
                )
        return results
