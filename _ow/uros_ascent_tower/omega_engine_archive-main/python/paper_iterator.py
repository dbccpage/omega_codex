"""Compatibility paper-iterator facade for research programs.

Canonical public name: ``OmegaResearchIterationPipeline``
(``omega_pipelines.research_iteration``).

This module retains ``omega_engine_research_paper_iterator`` as a documented
compatibility shim. Prefer the typed pipeline for proposal envelopes, papers,
and multi-paper programmes. Legacy SweepMode paths remain here so existing
tests and callers keep working without stringly-typed breakage.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
import hashlib
from pathlib import Path
from typing import Any, Dict, List, Optional, Union

from omega_agent_registry.swarm import CategoricalSwarm, CategoricalSwarmReport
from omega_facade import (
    CompositionRecord,
    EpkMetrics,
    TraceLedger,
    TraceRecord,
    calculate_metrics,
)
from omega_paper_hygiene.paper_sweeper import PaperSweepReport, PaperSweeper
from omega_paper_hygiene.structure_sweeper import StructureSweepReport, StructureSweeper

from .corpus import freeze_corpus
from .paper_sweep_coordinator import PaperSweepBundleReport, PaperSweepCoordinator


class SweepMode(str, Enum):
    ALIGNMENT_GATES = "ALIGNMENT_GATES"
    STRUCTURE_SWEEP = "STRUCTURE_SWEEP"
    FULL_PROTOCOL = "FULL_PROTOCOL"
    CATEGORICAL_SWARM = "CATEGORICAL_SWARM"


@dataclass
class PaperIteratorResult:
    """Individual paper result with bound trace record."""

    paper_path: str
    paper_name: str
    status: str
    frozen_carrier_sha256: str
    sweep_report: Union[
        PaperSweepReport,
        StructureSweepReport,
        CategoricalSwarmReport,
        PaperSweepBundleReport,
        Any,
    ]
    trace_record: TraceRecord
    halting_residual: Optional[str] = None


@dataclass
class ResearchProgramSweepReport:
    """Aggregate sweep report for a research program directory or paper set."""

    program_path: str
    total_papers: int
    completed_papers: int
    blocked_papers: int
    status: str
    corpus_sha256: str
    sweep_mode: SweepMode = SweepMode.ALIGNMENT_GATES
    paper_results: List[PaperIteratorResult] = field(default_factory=list)
    epk_metrics: Optional[EpkMetrics] = None

    def summary_dict(self) -> Dict[str, str | int | float | None]:
        return {
            "program_path": self.program_path,
            "total_papers": self.total_papers,
            "completed_papers": self.completed_papers,
            "blocked_papers": self.blocked_papers,
            "status": self.status,
            "sweep_mode": self.sweep_mode.value,
            "corpus_sha256": self.corpus_sha256,
            "gpr": self.epk_metrics.gpr if self.epk_metrics else None,
            "lpr": self.epk_metrics.lpr if self.epk_metrics else None,
            "ngd": self.epk_metrics.ngd if self.epk_metrics else None,
        }


def omega_engine_research_paper_iterator(
    target_path: Union[str, Path],
    max_steps_per_paper: int = 3,
    loop_pass: int = 1,
    sweep_mode: SweepMode = SweepMode.ALIGNMENT_GATES,
    evidence_output_dir: Optional[Union[str, Path]] = None,
) -> ResearchProgramSweepReport:
    """Compatibility shim for research paper/program iteration.

    Prefer ``OmegaResearchIterationPipeline`` for new callers. This function
    preserves historical SweepMode behaviour and report shapes.

    Args:
        target_path: Path to a single research paper (.md) or research program directory.
        max_steps_per_paper: Maximum sweep steps per paper (default: 3).
        loop_pass: Loop pass index (default: 1).
        sweep_mode: Mode of sweep (ALIGNMENT_GATES, STRUCTURE_SWEEP, FULL_PROTOCOL, CATEGORICAL_SWARM).
        evidence_output_dir: Directory to persist evidence receipts (optional).

    Returns:
        ResearchProgramSweepReport containing per-paper results, trace ledgers, and EPK metrics.
    """
    target = Path(target_path).resolve()
    if not target.exists():
        raise FileNotFoundError(f"Target path does not exist: {target}")

    evidence_dir = Path(evidence_output_dir).resolve() if evidence_output_dir else None

    if target.is_file():
        paper_files = [target]
        program_path = str(target.parent)
        # Sole-file freeze: only the requested paper, never its siblings.
        corpus_source = target
    elif target.is_dir():
        paper_files = sorted(
            p for p in target.iterdir() if p.is_file() and p.name.endswith(".md")
        )
        program_path = str(target)
        corpus_source = target
    else:
        raise ValueError(f"Invalid target path type: {target}")

    if not paper_files:
        raise ValueError(f"No markdown research papers found at: {target}")

    corpus = freeze_corpus(corpus_source)

    # FULL_PROTOCOL routes through the PaperSweepCoordinator (sole-input pilot).
    # StructureSweeper is removed from this path.
    if sweep_mode == SweepMode.FULL_PROTOCOL:
        if len(paper_files) != 1:
            raise ValueError(
                "FULL_PROTOCOL currently accepts exactly one paper file "
                f"(got {len(paper_files)})"
            )
        coordinator = PaperSweepCoordinator(
            output_root=Path(evidence_dir) if evidence_dir else None,
            max_repairs=max_steps_per_paper,
        )
        # When output_root is None, coordinator uses the durable runs/ tree.
        # When evidence_dir is set (tests), nest under that root.
        if evidence_dir is not None:
            coordinator.output_root = (
                Path(evidence_dir)
                / "009_gtoc_ground_up_iteration"
                / paper_files[0].stem
            )
        bundle = coordinator.run(paper_files[0])
        paper_hash = bundle.source_sha256
        rec = TraceRecord(
            trace_id=f"trace_full_{paper_files[0].stem}",
            task_id=f"task_full_{paper_files[0].stem}",
            stage="paper_sweep_full_protocol",
            parent_trace_id=None,
            input_hash=paper_hash,
            output_hash=bundle.candidate_sha256,
            cost=1.0,
            residual_risk=1.0,
            evaluator_pass=False,
        )
        return ResearchProgramSweepReport(
            program_path=program_path,
            total_papers=1,
            completed_papers=0,
            blocked_papers=1,
            status=bundle.workflow_state,
            corpus_sha256=corpus.corpus_sha256,
            sweep_mode=sweep_mode,
            paper_results=[
                PaperIteratorResult(
                    paper_path=str(paper_files[0]),
                    paper_name=paper_files[0].name,
                    status=bundle.workflow_state,
                    frozen_carrier_sha256=paper_hash,
                    sweep_report=bundle,  # type: ignore[arg-type]
                    trace_record=rec,
                    halting_residual=bundle.workflow_terminal,
                )
            ],
            epk_metrics=None,
        )

    if sweep_mode == SweepMode.CATEGORICAL_SWARM:
        swarm = CategoricalSwarm()
        swarm_report = swarm.execute_swarm(target)
        ledger = TraceLedger()
        results: List[PaperIteratorResult] = []
        for idx, pf in enumerate(paper_files):
            rec = TraceRecord(
                trace_id=f"trace_swarm_{pf.stem}",
                task_id=f"task_swarm_{pf.stem}",
                stage="categorical_swarm",
                parent_trace_id=None,
                input_hash=hashlib.sha256(pf.read_bytes()).hexdigest(),
                output_hash=hashlib.sha256(pf.read_bytes()).hexdigest(),
                cost=1.0,
                residual_risk=0.0,
                evaluator_pass=True,
            )
            ledger.insert(rec)
            results.append(
                PaperIteratorResult(
                    paper_path=str(pf),
                    paper_name=pf.name,
                    status="COMPLETED",
                    frozen_carrier_sha256=rec.input_hash,
                    sweep_report=swarm_report,
                    trace_record=rec,
                    halting_residual=None,
                )
            )
        return ResearchProgramSweepReport(
            program_path=program_path,
            total_papers=len(paper_files),
            completed_papers=len(paper_files),
            blocked_papers=0,
            status="COMPLETED",
            corpus_sha256=corpus.corpus_sha256,
            sweep_mode=sweep_mode,
            paper_results=results,
            epk_metrics=swarm_report.epk_metrics,
        )

    paper_sweeper = PaperSweeper(
        evidence_output_dir=str(evidence_dir) if evidence_dir else None
    )
    structure_sweeper = StructureSweeper(evidence_output_dir=evidence_dir)

    ledger = TraceLedger()
    results: List[PaperIteratorResult] = []
    compositions: List[CompositionRecord] = []
    completed_count = 0
    blocked_count = 0

    for idx, paper_file in enumerate(paper_files):
        paper_bytes = paper_file.read_bytes()
        paper_hash = hashlib.sha256(paper_bytes).hexdigest()

        if sweep_mode == SweepMode.ALIGNMENT_GATES:
            # Fail-closed PaperSweeper remains the compatibility facade.
            sweep_report = paper_sweeper.sweep_paper(
                paper_path=str(paper_file),
                max_steps=max_steps_per_paper,
                loop_pass=loop_pass,
            )
            is_passed = sweep_report.status == "COMPLETED"
            halting_res = sweep_report.halting_residual
            out_hash = sweep_report.frozen_carrier_sha256
            status_str = sweep_report.status
        elif sweep_mode == SweepMode.STRUCTURE_SWEEP:
            # Compatibility StructureSweeper is fail-closed (INCONCLUSIVE stages;
            # never COMPLETED). Product path: omega-ops fast / omega-sweeper-fast.
            struct_report = structure_sweeper.sweep_structure(paper_file)
            sweep_report = struct_report
            is_passed = False
            halting_res = struct_report.status
            out_hash = struct_report.paper_sha256
            status_str = struct_report.status
            if getattr(struct_report, "status", "") == "COMPLETED":
                raise RuntimeError(
                    "STRUCTURE_SWEEP must not report COMPLETED from the Python "
                    "compatibility facade; use Rust omega-ops fast"
                )
        else:
            raise ValueError(f"unsupported sweep_mode: {sweep_mode}")

        if is_passed:
            completed_count += 1
        else:
            blocked_count += 1

        trace_id = f"trace_{paper_file.stem}_{idx}"
        record = TraceRecord(
            trace_id=trace_id,
            task_id=f"task_{paper_file.stem}",
            stage="paper_sweep",
            parent_trace_id=None,
            input_hash=paper_hash,
            output_hash=out_hash,
            cost=1.0,
            residual_risk=0.0 if is_passed else 1.0,
            evaluator_pass=is_passed,
        )
        ledger.insert(record)

        if idx > 0:
            prev_result = results[idx - 1]
            comp_id = f"comp_{idx}"
            comp = CompositionRecord.new(
                composed_trace_id=comp_id,
                left_trace_id=prev_result.trace_record.trace_id,
                right_trace_id=record.trace_id,
                local_left_pass=prev_result.trace_record.evaluator_pass,
                local_right_pass=record.evaluator_pass,
                global_pass=prev_result.trace_record.evaluator_pass
                and record.evaluator_pass,
                composed_cost=2.0,
            )
            compositions.append(comp)

        iterator_result = PaperIteratorResult(
            paper_path=str(paper_file),
            paper_name=paper_file.name,
            status=status_str,
            frozen_carrier_sha256=paper_hash,
            sweep_report=sweep_report,
            trace_record=record,
            halting_residual=halting_res,
        )
        results.append(iterator_result)

    metrics: Optional[EpkMetrics] = None
    if compositions:
        metrics = calculate_metrics(comps=compositions, ledger=ledger)

    overall_status = "COMPLETED" if blocked_count == 0 else "BLOCKED"

    return ResearchProgramSweepReport(
        program_path=program_path,
        total_papers=len(paper_files),
        completed_papers=completed_count,
        blocked_papers=blocked_count,
        status=overall_status,
        corpus_sha256=corpus.corpus_sha256,
        sweep_mode=sweep_mode,
        paper_results=results,
        epk_metrics=metrics,
    )


__all__ = [
    "SweepMode",
    "PaperIteratorResult",
    "PaperSweepBundleReport",
    "ResearchProgramSweepReport",
    "omega_engine_research_paper_iterator",
]
