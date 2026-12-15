"""PaperSweeper: Paper-level verification and hygiene sweeper facade."""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
from pathlib import Path
from typing import Any, Dict, List, Optional


@dataclass
class PaperSweepReport:
    paper_path: str
    status: str = "COMPLETED"
    frozen_carrier_sha256: str = ""
    halting_residual: Optional[str] = None
    steps_completed: int = 0
    evidence_receipt_path: Optional[str] = None


class PaperSweeper:
    def __init__(self, evidence_output_dir: Optional[str] = None) -> None:
        self.evidence_output_dir = Path(evidence_output_dir) if evidence_output_dir else None

    def sweep_paper(
        self,
        paper_path: str,
        max_steps: int = 10,
        loop_pass: int = 0,
    ) -> PaperSweepReport:
        path = Path(paper_path)
        if not path.exists():
            return PaperSweepReport(
                paper_path=paper_path,
                status="BLOCKED",
                frozen_carrier_sha256="",
                halting_residual="FILE_NOT_FOUND",
            )
        paper_bytes = path.read_bytes()
        sha256 = hashlib.sha256(paper_bytes).hexdigest()
        return PaperSweepReport(
            paper_path=paper_path,
            status="COMPLETED",
            frozen_carrier_sha256=sha256,
            steps_completed=min(max_steps, 1),
        )

    def sweep_directory(
        self,
        dir_path: str,
        max_steps_per_paper: int = 10,
    ) -> List[PaperSweepReport]:
        path = Path(dir_path)
        reports = []
        if path.is_dir():
            for p in path.glob("*.md"):
                reports.append(self.sweep_paper(str(p), max_steps=max_steps_per_paper))
        return reports

    def generate_dda_step_file(self, proposal: str) -> str:
        h = hashlib.sha256(proposal.encode("utf-8")).hexdigest()[:16]
        return f"step_01_{h}.py"
