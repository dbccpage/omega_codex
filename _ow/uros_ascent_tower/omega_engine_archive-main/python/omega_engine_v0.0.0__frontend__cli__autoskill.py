"""
--- yaml
id: CLI-006
title: autoskill_cli
file_name: autoskill.py
file_location: anomalon_kernel/interfaces/cli/
status: Tier 1
substrate: Python
---
Autoskill CLI Module.

Routes commands to the Autoskill Engine (T006).
"""

from pathlib import Path

from anomalon_kernel.omega_py.omega_engine.python.autoskill import AutoskillEngine, SkillRequest
from anomalon_kernel.frontend.ui.cli_presenter import CliPresenter


def _run_evolve(presenter: CliPresenter, args) -> None:
    """Run Autoskill evolution."""
    output_dir = Path("anomalon_kernel/application/skills/generated")
    if args.output:
        output_dir = Path(args.output)

    output_dir.mkdir(parents=True, exist_ok=True)

    presenter.heading("Autoskill: The Sovereign Inversion")
    presenter.info(f"Target: {args.name}")
    presenter.info(f"Description: {args.description}")

    engine = AutoskillEngine()

    request = SkillRequest(
        name=args.name,
        description=args.description,
        requirements=args.requirements or [],
    )

    result = engine.evolve(request, output_dir)

    if result.is_ok:
        artifact = result.unwrap()
        presenter.success(f"Evolution Complete: {artifact.name}")
        presenter.info(f"Path: {artifact.file_path}")
        presenter.info(f"Audit Score: {artifact.audit_score}")
        if artifact.is_safe:
            presenter.success("Status: DEPLOYED (Safe)")
        else:
            presenter.warning("Status: CAUTION (Audit Failed / Low Score)")
    else:
        presenter.error(f"Evolution Failed: {result.unwrap_err()}")
