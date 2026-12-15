#!/usr/bin/env python3
"""Unified Anomalon Kernel CLI.

Single entry point for all Anomalon CLI commands.

Usage:
    ak woland crystallize --sprint 158
    ak woland unleash --targets src/*.py
    ak sprint run --dir .anomalon/sprints/160
    ak sprint construct --sprint 032
    ak pipeline god "Similar Triangles" --dry-run
    ak stress 001

Phase 3 of Kernel Boundary Crystallization.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path


def _add_woland_commands(subparsers: argparse._SubParsersAction) -> None:
    """Add Woland subcommands (crystallize, unleash)."""
    woland_parser = subparsers.add_parser(
        "woland",
        help="Woland's Diamond Press and Retinue Engine",
        description="Project:WOLAND - Story Engine and Live Adversarial Audit",
    )
    woland_sub = woland_parser.add_subparsers(dest="woland_cmd")

    # crystallize
    cryst = woland_sub.add_parser(
        "crystallize",
        help="Generate novella + ElevenLabs script from Goo inventory",
    )
    cryst.add_argument("-S", "--sprint", type=str, help="Sprint ID (optional)")
    cryst.add_argument("--audio", action="store_true", help="Synthesize and play audio")

    # unleash
    unleash = woland_sub.add_parser(
        "unleash",
        help="Live adversarial code audit with LLM-powered characters",
    )
    unleash.add_argument("-p", "--prompt", type=str, help="Master query prompt")
    unleash.add_argument("--targets", nargs="+", help="Files to audit (default: GOO_INVENTORY)")
    unleash.add_argument("-C", "--cast", type=int, choices=[1, 3, 4, 6], help="Cast size preset")
    unleash.add_argument("--scenario", type=str, help="Specific novel scene scenario")
    unleash.add_argument("--audio", action="store_true", help="Synthesize dialogue audio")
    unleash.add_argument("--novella-only", action="store_true", help="Skip audio, just produce novella")


def _add_sprint_commands(subparsers: argparse._SubParsersAction) -> None:
    """Add Sprint subcommands (run, construct, resume, monitor, metrics, watch)."""
    sprint_parser = subparsers.add_parser(
        "sprint",
        help="Sprint orchestration and construction",
        description="LOGOS Sprint Orchestrator - Construction and execution workflows",
    )
    sprint_sub = sprint_parser.add_subparsers(dest="sprint_cmd")

    # run (from run_sprint_from_plan.py)
    run_parser = sprint_sub.add_parser("run", help="Run sprint from plan file")
    run_parser.add_argument("--dir", "-d", required=True, help="Sprint directory path")
    run_parser.add_argument("--plan", "-p", help="Plan file name (default: plan.md)")
    run_parser.add_argument("--dry-run", action="store_true", help="Parse plan only, don't execute")

    # construct
    construct = sprint_sub.add_parser("construct", help="Start new sprint construction")
    construct.add_argument("--sprint", "-s", required=True, help="Sprint code (e.g., 032)")
    construct.add_argument("--output", "-o", help="Output directory")
    construct.add_argument("--backlog", "-b", help="Backlog directory")

    # resume
    resume = sprint_sub.add_parser("resume", help="Resume interrupted construction")
    resume.add_argument("--sprint", "-s", required=True, help="Sprint code to resume")
    resume.add_argument("--output", "-o", help="Output directory with saved state")

    # monitor
    monitor = sprint_sub.add_parser("monitor", help="Monitor ongoing construction (read-only)")
    monitor.add_argument("--sprint", "-s", required=True, help="Sprint code to monitor")
    monitor.add_argument("--output", "-o", help="Output directory to monitor")

    # metrics
    metrics = sprint_sub.add_parser("metrics", help="Display construction metrics")
    metrics.add_argument("--sprint", "-s", required=True, help="Sprint code")
    metrics.add_argument("--output", "-o", help="Output directory")
    metrics.add_argument("--format", "-f", choices=["json", "md"], default="md", help="Output format")

    # watch
    watch = sprint_sub.add_parser("watch", help="Watch and execute pending workflow commands")
    watch.add_argument("--sprint", "-s", required=True, help="Sprint code to watch")
    watch.add_argument("--interval", "-i", type=int, default=30, help="Poll interval in seconds")
    watch.add_argument("--verbose", "-v", action="store_true", help="Verbose output")


def _add_pipeline_commands(subparsers: argparse._SubParsersAction) -> None:
    """Add Pipeline subcommands (god, diamond)."""
    pipeline_parser = subparsers.add_parser(
        "pipeline",
        help="Content generation pipelines",
        description="Educational content generation and hardening pipelines",
    )
    pipeline_sub = pipeline_parser.add_subparsers(dest="pipeline_cmd")

    # god
    god = pipeline_sub.add_parser("god", help="Run the God Pipeline for educational content")
    god.add_argument("topic", help="Lesson topic (e.g., 'Similar Triangles')")
    god.add_argument("--dry-run", action="store_true", help="Execute stages 1-6, skip PUBLISH")
    god.add_argument("--verbose", "-v", action="store_true", help="Enable verbose logging")

    # diamond
    diamond = pipeline_sub.add_parser("diamond", help="Run Diamond Press code hardening")
    diamond.add_argument("task", help="Task description for code generation")
    diamond.add_argument("--iterations", type=int, default=3, help="Max iterations")
    diamond.add_argument("--threshold", type=float, default=0.8, help="Quality threshold")


def _add_stress_commands(subparsers: argparse._SubParsersAction) -> None:
    """Add Stress test subcommand."""
    stress_parser = subparsers.add_parser(
        "stress",
        help="Run stress tests",
        description="Execute stress test scenarios",
    )
    stress_parser.add_argument("scenario", help="Stress test scenario ID (e.g., 001)")
    stress_parser.add_argument("--dry-run", action="store_true", help="Parse only, don't execute")


def _add_saga_commands(subparsers: argparse._SubParsersAction) -> None:
    """Add SAGA recursion subcommands."""
    saga_parser = subparsers.add_parser(
        "saga",
        help="SAGA recursive meta-prompting",
        description="Hyper Meta-Prompts and self-evolution",
    )
    saga_sub = saga_parser.add_subparsers(dest="saga_cmd")

    # run
    run = saga_sub.add_parser("run", help="Run SAGA evolution cycle")
    run.add_argument("--max-rounds", type=int, default=3, help="Maximum recursion rounds")
    run.add_argument("--target", help="Target module or file for evolution")


def _run_woland(args: argparse.Namespace) -> int:
    """Execute Woland commands by delegating to existing woland_cli."""
    # Import woland_cli functions on demand to avoid circular imports
    from anomalon_kernel.frontend.ui.cli_presenter import CliPresenter

    from anomalon_kernel.infrastructure.logging.configure import configure_logging
    from anomalon_kernel.infrastructure.logging.structlog_adapter import StructLogService

    configure_logging(json_output=False, log_level="INFO")
    logger = StructLogService("ak_woland")
    presenter = CliPresenter(logger)

    if args.woland_cmd == "crystallize":
        from anomalon_kernel.frontend.ui.woland_cli import _run_crystallize

        _run_crystallize(presenter, audio=args.audio)
        return 0

    elif args.woland_cmd == "unleash":
        from anomalon_kernel.frontend.ui.woland_cli import _run_unleash

        _run_unleash(
            presenter,
            args.targets,
            args.cast,
            args.scenario,
            prompt=args.prompt,
            audio=args.audio,
            novella_only=args.novella_only,
        )
        return 0

    else:
        print("Usage: ak woland [crystallize|unleash] [options]", file=sys.stderr)
        return 1


def _run_sprint(args: argparse.Namespace) -> int:
    """Execute Sprint commands by delegating to existing orchestrator."""
    if args.sprint_cmd == "run":
        # Import and run from run_sprint_from_plan
        try:
            from scripts.run_sprint_from_plan import run_sprint

            return run_sprint(
                sprint_dir=Path(args.dir),
                plan_file=args.plan,
                dry_run=args.dry_run,
            )
        except ImportError:
            print("Error: run_sprint_from_plan not available", file=sys.stderr)
            return 1

    elif args.sprint_cmd in ("construct", "resume", "monitor", "metrics", "watch"):
        # Delegate to existing sprint_orchestrator
        from cli.sprint_orchestrator import (
            run_construction,
            run_metrics,
            run_monitor,
            run_resume,
            run_watch,
        )

        cmd_map = {
            "construct": run_construction,
            "resume": run_resume,
            "monitor": run_monitor,
            "metrics": run_metrics,
            "watch": run_watch,
        }
        return cmd_map[args.sprint_cmd](args)

    else:
        print("Usage: ak sprint [run|construct|resume|monitor|metrics|watch] [options]", file=sys.stderr)
        return 1


def _run_pipeline(args: argparse.Namespace) -> int:
    """Execute Pipeline commands."""
    import asyncio

    if args.pipeline_cmd == "god":
        from backend.cli.run_pipeline import run

        return asyncio.run(run(args))

    elif args.pipeline_cmd == "diamond":
        from anomalon_kernel.application.services.service_base import EngineInput
        from anomalon_kernel.application.services.diamond_press import DiamondPressConfig, DiamondPressEngine

        config = DiamondPressConfig(
            task_description=args.task,
            max_iterations=args.iterations,
            quality_threshold=args.threshold,
        )
        engine = DiamondPressEngine(config=config)
        inp = EngineInput.create(content={"task": args.task})
        result = asyncio.run(engine.process(inp))

        if result.success:
            print(f"Quality: {result.epistemic_score:.2f}")
            print(f"Iterations: {result.metadata.get('iterations', 0)}")
            return 0
        else:
            print(f"Error: {result.error}", file=sys.stderr)
            return 1

    else:
        print("Usage: ak pipeline [god|diamond] [options]", file=sys.stderr)
        return 1


def _run_stress(args: argparse.Namespace) -> int:
    """Execute Stress test commands."""
    try:
        from scripts.run_stress_test import run_stress_test

        return run_stress_test(args.scenario, dry_run=args.dry_run)
    except ImportError:
        print(f"Error: Stress test {args.scenario} not found", file=sys.stderr)
        return 1


def _run_saga(args: argparse.Namespace) -> int:
    """Execute SAGA commands."""
    if args.saga_cmd == "run":
        try:
            from anomalon_kernel.application.services.evolution.hyper_meta_prompts.driver import run_saga

            return run_saga(max_rounds=args.max_rounds, target=args.target)
        except ImportError:
            print("Error: SAGA driver not available", file=sys.stderr)
            return 1

    else:
        print("Usage: ak saga [run] [options]", file=sys.stderr)
        return 1


def build_parser() -> argparse.ArgumentParser:
    """Build the main argument parser."""
    parser = argparse.ArgumentParser(
        prog="ak",
        description="Anomalon Kernel - Unified CLI",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""
Commands:
  ak woland crystallize       Generate novella from Goo inventory
  ak woland unleash           Live adversarial code audit
  ak sprint run --dir DIR     Run sprint from plan
  ak sprint construct -s 032  Start new sprint construction
  ak pipeline god "Topic"     Run God Pipeline
  ak pipeline diamond "Task"  Run Diamond Press
  ak stress 001               Run stress test scenario
  ak saga run                 Run SAGA evolution cycle

Examples:
  ak woland crystallize --audio
  ak sprint run --dir .anomalon/sprints/160 --dry-run
  ak pipeline god "Similar Triangles" --dry-run
  ak stress 001 --dry-run
        """,
    )

    subparsers = parser.add_subparsers(dest="command", help="Available commands")

    _add_woland_commands(subparsers)
    _add_sprint_commands(subparsers)
    _add_pipeline_commands(subparsers)
    _add_stress_commands(subparsers)
    _add_saga_commands(subparsers)

    return parser


def main() -> int:
    """Main entry point for the unified CLI."""
    parser = build_parser()
    args = parser.parse_args()

    if not args.command:
        parser.print_help()
        return 0

    # Route to appropriate handler
    handlers = {
        "woland": _run_woland,
        "sprint": _run_sprint,
        "pipeline": _run_pipeline,
        "stress": _run_stress,
        "saga": _run_saga,
    }

    handler = handlers.get(args.command)
    if handler:
        return handler(args)
    else:
        parser.print_help()
        return 1


if __name__ == "__main__":
    sys.exit(main())
