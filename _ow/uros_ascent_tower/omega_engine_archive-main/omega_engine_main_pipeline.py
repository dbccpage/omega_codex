"""Unified top-level entry point module for omega_engine_py.

Exposes high-level execution pipelines:
- OmegaEnginePipeline (barn-style multi-mode execution pipeline)
- OmegaResearchIterationPipeline (canonical research iteration)
- omega_engine_research_paper_iterator() (compatibility shim)
- SweepMode
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any, Optional

from omega_pipelines import (
    PaperIteratorResult,
    PaperSweepCoordinator,
    ResearchProgramSweepReport,
    SweepMode,
    omega_engine_research_paper_iterator,
    verify_paper_sweep_bundle,
)
from omega_pipelines.research_iteration import (
    OmegaResearchIterationPipeline,
    IterationOutcome,
)
from omega_pipelines.symbol_game_solve_pipeline import solve as solve_symbol_game


class OmegaEnginePipeline:
    """Barn-style unified Omega Engine pipeline dispatcher.

    Orchestrates execution across research paper iterations, symbol game solve
    pipelines, multi-pass program sweeps, and bundle verification.
    """

    def __init__(self, repo_root: Optional[Path] = None) -> None:
        self.repo_root = repo_root or Path(__file__).resolve().parents[1]
        self.research_iteration = OmegaResearchIterationPipeline()

    def run_solve(
        self,
        prompt: str,
        mode: str = "proofer",
        provider: str = "mock",
    ) -> Any:
        """Run the symbol game solve pipeline."""
        return solve_symbol_game(prompt=prompt, mode=mode, provider=provider)

    def run_paper_iterator(
        self,
        paper_path: Path,
        mode: SweepMode = SweepMode.ALIGNMENT_GATES,
        max_iterations: int = 1,
        evidence_output_dir: Optional[Path] = None,
    ) -> ResearchProgramSweepReport:
        """Run the compatibility research paper iterator pipeline."""
        return omega_engine_research_paper_iterator(
            target_path=paper_path,
            sweep_mode=mode,
            max_steps_per_paper=max_iterations,
            evidence_output_dir=evidence_output_dir,
        )

    def run_research_iteration_paper(
        self,
        paper_path: Path,
        *,
        evidence_dir: Optional[Path] = None,
        use_full_protocol: bool = False,
    ) -> IterationOutcome:
        """Canonical typed paper iteration."""
        return self.research_iteration.run_paper(
            paper_path,
            output_root=evidence_dir,
            use_full_protocol=use_full_protocol,
        )

    def run_program_sweep(
        self,
        program_dir: Path,
        evidence_dir: Path,
        *,
        mode: SweepMode = SweepMode.ALIGNMENT_GATES,
        max_steps_per_paper: int = 3,
    ) -> ResearchProgramSweepReport:
        """Run a research program via the compatibility iterator.

        PaperSweepCoordinator remains a single-paper FULL_PROTOCOL pilot;
        multi-paper programmes use the iterator (or OmegaResearchIterationPipeline).
        """
        return omega_engine_research_paper_iterator(
            target_path=program_dir,
            max_steps_per_paper=max_steps_per_paper,
            sweep_mode=mode,
            evidence_output_dir=evidence_dir,
        )

    def run_single_paper_full_protocol(
        self,
        paper_path: Path,
        evidence_dir: Optional[Path] = None,
        *,
        expected_sha256: Optional[str] = None,
        run_id: Optional[str] = None,
    ) -> Any:
        """Run the Constitutive Succession / generic FULL_PROTOCOL coordinator."""
        coordinator = PaperSweepCoordinator(
            output_root=evidence_dir,
            expected_sha256=expected_sha256,
        )
        return coordinator.run(paper_path, run_id=run_id)

    def run_audit(self, bundle_dir: Path) -> Any:
        """Run paper sweep bundle verification audit."""
        return verify_paper_sweep_bundle(bundle_dir)


def main() -> None:
    """CLI entry point for omega_engine_py."""
    parser = argparse.ArgumentParser(
        description="Unified Barn-Style Omega Engine Pipeline"
    )
    subparsers = parser.add_subparsers(dest="command", required=True)

    solve_parser = subparsers.add_parser("solve", help="Run symbol game solve pipeline")
    solve_parser.add_argument(
        "--prompt", required=True, help="Input prompt or problem statement"
    )
    solve_parser.add_argument(
        "--mode",
        default="proofer",
        help="Execution mode (proofer, operator, candidate_ideas)",
    )
    solve_parser.add_argument(
        "--provider", default="mock", help="LLM provider (mock, anthropic, gemini)"
    )

    sweep_parser = subparsers.add_parser("sweep", help="Run research program sweep")
    sweep_parser.add_argument(
        "--program-dir", required=True, type=Path, help="Directory of research program"
    )
    sweep_parser.add_argument(
        "--evidence-dir", required=True, type=Path, help="Evidence output directory"
    )

    paper_parser = subparsers.add_parser(
        "paper-iterator", help="Run research paper iterator (compat)"
    )
    paper_parser.add_argument(
        "--paper-path", required=True, type=Path, help="Path to target research paper"
    )
    paper_parser.add_argument(
        "--mode",
        default="ALIGNMENT_GATES",
        choices=[
            "ALIGNMENT_GATES",
            "STRUCTURE_SWEEP",
            "FULL_PROTOCOL",
            "CATEGORICAL_SWARM",
        ],
    )
    paper_parser.add_argument("--max-iterations", type=int, default=1)

    iterate_parser = subparsers.add_parser(
        "iterate",
        help="Canonical OmegaResearchIterationPipeline intake",
    )
    iterate_group = iterate_parser.add_mutually_exclusive_group(required=True)
    iterate_group.add_argument("--paper", type=Path, help="Single Markdown paper")
    iterate_group.add_argument(
        "--program", type=Path, help="Programme directory or manifest"
    )
    iterate_parser.add_argument("--evidence-dir", type=Path, default=None)
    iterate_parser.add_argument(
        "--full-protocol",
        action="store_true",
        help="Use FULL_PROTOCOL (single paper only in Step 1)",
    )

    audit_parser = subparsers.add_parser(
        "audit", help="Run paper sweep bundle verification audit"
    )
    audit_parser.add_argument(
        "--bundle-dir",
        required=True,
        type=Path,
        help="Path to paper sweep bundle directory",
    )

    args = parser.parse_args()
    pipeline = OmegaEnginePipeline()

    if args.command == "solve":
        result = pipeline.run_solve(
            prompt=args.prompt, mode=args.mode, provider=args.provider
        )
        print(f"Solve status: {result.terminal_status}, solved={result.solved}")
    elif args.command == "sweep":
        report = pipeline.run_program_sweep(
            program_dir=args.program_dir,
            evidence_dir=args.evidence_dir,
        )
        print(
            json.dumps(
                {
                    "program_path": report.program_path,
                    "total_papers": report.total_papers,
                    "status": report.status,
                    "corpus_sha256": report.corpus_sha256,
                },
                indent=2,
                sort_keys=True,
            )
        )
    elif args.command == "paper-iterator":
        mode_enum = SweepMode(args.mode)
        result = pipeline.run_paper_iterator(
            paper_path=args.paper_path,
            mode=mode_enum,
            max_iterations=args.max_iterations,
        )
        print(
            json.dumps(
                {
                    "total_papers": result.total_papers,
                    "status": result.status,
                    "corpus_sha256": result.corpus_sha256,
                },
                indent=2,
                sort_keys=True,
            )
        )
    elif args.command == "iterate":
        if args.paper is not None:
            outcome = pipeline.research_iteration.run_paper(
                args.paper,
                output_root=args.evidence_dir,
                use_full_protocol=args.full_protocol,
            )
        else:
            outcome = pipeline.research_iteration.run_program(
                args.program,
                output_root=args.evidence_dir,
                use_full_protocol=args.full_protocol,
            )
        print(json.dumps(outcome.summary_dict(), indent=2, sort_keys=True))
    elif args.command == "audit":
        audit_res = pipeline.run_audit(bundle_dir=args.bundle_dir)
        print(f"Audit verification result: {audit_res}")


__all__ = [
    "OmegaEnginePipeline",
    "OmegaResearchIterationPipeline",
    "PaperIteratorResult",
    "ResearchProgramSweepReport",
    "SweepMode",
    "omega_engine_research_paper_iterator",
]

if __name__ == "__main__":
    main()
