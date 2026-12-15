"""
--- yaml
title: anomalon_cli
file_name: main.py
file_location: anomalon_kernel/interfaces/cli/
status: Tier 1 (Interface)
invariance_level: Sovereign
logic_system: Command Line Interface
substrate: Python
description: The Unified CLI for the Anomalon Kernel.
---

THE SOVEREIGN CONSOLE (Kernel-Native)
=====================================

This CLI lives INSIDE the Kernel -> interfaces -> cli.
It routes commands to the internal engines.

Commands:
- woland: Invoke the Retinue (Code Generation, Audit, Gym, Primus Stove).
- translate: Invoke Koroviev (Python -> Rust translation).
- audit: Invoke Azazello (Security Audit & Penetration Test).
- clean: Invoke Hella (Hygiene & Cleanup).
- evolve: Invoke Autoskill (Self-Improvement / Skill Generation).
- sprint: Manage Sprints (Legacy).
"""

import argparse
from pathlib import Path

from anomalon_kernel.infrastructure.logging.configure import configure_logging
from anomalon_kernel.infrastructure.logging.structlog_adapter import StructLogService

# Use legacy sprint orchestrator but from new kernel location
from anomalon_kernel.frontend.cli.sprint import run_construction, run_monitor

# --- KERNEL SUBCOMMANDS ---
import asyncio
from anomalon_kernel.omega_py.omega_engine.python.behemoth import BehemothEngine
from anomalon_kernel.frontend.cli.woland import (
    _run_crystallize,
    _run_governance,
    _run_unleash,
)
from anomalon_kernel.frontend.ui.cli_presenter import CliPresenter
from anomalon_kernel.frontend.cli.omega import _run_classify, _run_perceive


def main():
    configure_logging(json_output=False, log_level="INFO")
    logger = StructLogService("anomalon_kernel_cli")
    presenter = CliPresenter(logger)

    parser = argparse.ArgumentParser(
        description="Anomalon Kernel Sovereign Interface",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="Manuscripts don't burn."
    )

    subparsers = parser.add_subparsers(dest="command", help="Kernel Commands")

    # --- 1. WOLAND (Retinue & Governance) ---
    woland_parser = subparsers.add_parser("woland", help="Invoke the Retinue, Governance, or Primus Stove")
    woland_parser.add_argument("-p", "--prompt", type=str, help="Query for the Retinue")
    woland_parser.add_argument("--unleash", action="store_true", help="Live Code Audit")
    woland_parser.add_argument("--crystallize", action="store_true", help="Story/Code Synthesis")
    woland_parser.add_argument("--character", type=str, help="Invoke specific character")
    woland_parser.add_argument("--governance", action="store_true", help="Run Omega Hunter")
    woland_parser.add_argument("--burn", nargs="+", help="The Primus Stove: Incinerate 'Goo'")
    woland_parser.add_argument("--targets", nargs="+", help="Target files")

    # --- 2. TRANSLATE (Koroviev) ---
    translate_parser = subparsers.add_parser("translate", help="Koroviev: Translate Python to Rust")
    translate_parser.add_argument("source", type=str, help="Python source file to translate")
    translate_parser.add_argument("--module", "-m", type=str, help="Target Rust module name (default: filename)")
    translate_parser.add_argument("--mode", choices=["scaffold", "faithful", "idiomatic"], default="scaffold",
                                  help="Translation mode (default: scaffold)")
    translate_parser.add_argument("--output", "-o", type=str, help="Output .rs file path")
    translate_parser.add_argument("--bindings", action="store_true", default=True,
                                  help="Generate PyO3 bindings (default: True)")
    translate_parser.add_argument("--no-bindings", action="store_false", dest="bindings",
                                  help="Skip PyO3 binding generation")

    # --- 3. AUDIT (Azazello) ---
    audit_parser = subparsers.add_parser("audit", help="Azazello: Security Audit")
    audit_parser.add_argument("target", type=str, help="Target file or directory to audit")
    audit_parser.add_argument("--level", choices=["static", "fuzz", "intrusive"], default="static",
                              help="Audit intensity level")

    # --- 4. CLEAN (Hella) ---
    clean_parser = subparsers.add_parser("clean", help="Hella: Hygiene and Formatting")
    clean_parser.add_argument("target", type=str, help="Target file or directory to clean")
    clean_parser.add_argument("--fix", action="store_true", help="Apply fixes (simulate)")
    clean_parser.add_argument("--verbose", action="store_true", help="Verbose output")

    # --- 5. EVOLVE (Autoskill) ---
    evolve_parser = subparsers.add_parser("evolve", help="Autoskill: Create new capabilities")
    evolve_parser.add_argument("name", type=str, help="Name of the new skill (snake_case)")
    evolve_parser.add_argument("description", type=str, help="Description of what the skill does")
    evolve_parser.add_argument("--require", "-r", dest="requirements", action="append", help="Technical requirements")
    evolve_parser.add_argument("--output", "-o", type=str, help="Output directory")

    # --- 6. SPRINT (Legacy) ---
    sprint_parser = subparsers.add_parser("sprint", help="Sprint Management")
    sprint_subparsers = sprint_parser.add_subparsers(dest="sprint_command", help="Sprint Actions")

    const_parser = sprint_subparsers.add_parser("construct", help="Start new sprint construction")
    const_parser.add_argument("--sprint", "-s", required=True, help="Sprint code (e.g., 032)")
    const_parser.set_defaults(func=run_construction)

    mon_parser = sprint_subparsers.add_parser("monitor", help="Monitor sprint")
    mon_parser.add_argument("--sprint", "-s", required=True, help="Sprint code")
    mon_parser.set_defaults(func=run_monitor)

    # --- 7. OMEGA (Perceive/Classify) ---
    perceive_parser = subparsers.add_parser("perceive", help="Omega: Perceive prompt geometry")
    perceive_parser.add_argument("prompt", nargs="?", help="Prompt text")
    perceive_parser.add_argument("--file", help="Path to prompt file")
    perceive_parser.add_argument("--json", action="store_true", help="JSON output")

    classify_parser = subparsers.add_parser("classify", help="Omega: Judge codebase")
    classify_parser.add_argument("--path", help="Path to classify", default=".")
    classify_parser.add_argument("--json", action="store_true", help="JSON output")

    args = parser.parse_args()

    if args.command == "woland":
        # Route to logic from woland.py (formerly woland_cli.py)
        if args.governance:
            _run_governance(presenter)
        elif args.burn:
            presenter.heading("The Primus Stove")
            behemoth = BehemothEngine()
            for target in args.burn:
                 path = Path(target)
                 if asyncio.run(behemoth.burn_goo(path)):
                     presenter.success(f"Incinerated: {target}")
                 else:
                     presenter.error(f"Failed to burn: {target}")
        elif args.unleash:
             _run_unleash(presenter, args.targets, None, None, prompt=args.prompt, character=args.character)
        elif args.crystallize:
             _run_crystallize(presenter)
        else:
             presenter.info("Woland awaits your command (--unleash, --crystallize, --governance, --burn).")

    elif args.command == "translate":
        _run_translate(presenter, args)

    elif args.command == "audit":
        from anomalon_kernel.frontend.cli.azazello import _run_audit
        _run_audit(presenter, args)

    elif args.command == "clean":
        from anomalon_kernel.frontend.cli.hella import _run_clean
        _run_clean(presenter, args)

    elif args.command == "evolve":
        from anomalon_kernel.frontend.cli.autoskill import _run_evolve
        _run_evolve(presenter, args)

    elif args.command == "sprint":
        if hasattr(args, 'func'):
            args.func(args)
        else:
            sprint_parser.print_help()

    elif args.command == "perceive":
        _run_perceive(presenter, args)

    elif args.command == "classify":
        _run_classify(presenter, args)

    else:
        parser.print_help()


def _run_translate(presenter: CliPresenter, args) -> None:
    """Run Koroviev translation."""
    from anomalon_kernel.omega_py.omega_engine.python.koroviev import (
        KorovievEngine,
        TranslationMode,
        TranslationRequest,
    )

    source_path = Path(args.source)
    if not source_path.exists():
        presenter.error(f"Source file not found: {source_path}")
        return

    mode_map = {
        "scaffold": TranslationMode.SCAFFOLD,
        "faithful": TranslationMode.FAITHFUL,
        "idiomatic": TranslationMode.IDIOMATIC,
    }

    source_code = source_path.read_text(encoding="utf-8")
    module_name = args.module or source_path.stem

    presenter.heading(f"Koroviev: Translating '{source_path.name}' -> Rust")

    engine = KorovievEngine()
    result = engine.translate(TranslationRequest(
        source_code=source_code,
        target_module=module_name,
        mode=mode_map[args.mode],
        create_bindings=args.bindings,
    ))

    if result.is_ok:
        artifact = result.unwrap()

        for w in artifact.warnings:
            presenter.warning(w)

        if args.output:
            out_path = Path(args.output)
            out_path.write_text(artifact.rust_code, encoding="utf-8")
            presenter.success(f"Rust code written to: {out_path}")

            if artifact.bindings_code:
                bindings_path = out_path.with_name(f"{out_path.stem}_bindings.rs")
                bindings_path.write_text(artifact.bindings_code, encoding="utf-8")
                presenter.success(f"PyO3 bindings written to: {bindings_path}")
        else:
            presenter.info("--- Generated Rust Code ---")
            print(artifact.rust_code)
            if artifact.bindings_code:
                presenter.info("--- PyO3 Bindings ---")
                print(artifact.bindings_code)

        presenter.success(
            f"Translation complete: {len(artifact.functions)} functions, "
            f"{len(artifact.structs)} structs"
        )
    else:
        presenter.error(f"Translation failed: {result.unwrap_err()}")


if __name__ == "__main__":
    main()
