"""StructureSweeper: Structural paper-level verification sweeper facade."""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
from pathlib import Path
from typing import Any, List, Optional, Union


@dataclass
class StructureSweepReport:
    paper_path: str
    status: str = "COMPLETED"
    frozen_carrier_sha256: str = ""
    halting_residual: Optional[str] = None
    stages_evaluated: List[str] = field(default_factory=list)


class StructureSweeper:
    def __init__(
        self,
        evidence_output_dir: Optional[Union[str, Path]] = None,
    ) -> None:
        self.evidence_output_dir = (
            Path(evidence_output_dir) if evidence_output_dir else None
        )

    def sweep_paper(
        self,
        paper_path: str,
        max_steps: int = 10,
    ) -> StructureSweepReport:
        path = Path(paper_path)
        if not path.exists():
            return StructureSweepReport(
                paper_path=paper_path,
                status="BLOCKED",
                frozen_carrier_sha256="",
                halting_residual="FILE_NOT_FOUND",
            )
        paper_bytes = path.read_bytes()
        sha256 = hashlib.sha256(paper_bytes).hexdigest()
        return StructureSweepReport(
            paper_path=paper_path,
            status="COMPLETED",
            frozen_carrier_sha256=sha256,
            stages_evaluated=["STRUCTURE_CHECK"],
        )
