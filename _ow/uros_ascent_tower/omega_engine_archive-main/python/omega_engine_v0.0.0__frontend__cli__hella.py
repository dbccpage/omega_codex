"""
--- yaml
id: CLI-005
title: hella_cli
file_name: hella.py
file_location: anomalon_kernel/interfaces/cli/
status: Tier 1
substrate: Python
---
Hella CLI Module.

Routes commands to the Hella Engine (T005).
"""

from pathlib import Path

from anomalon_kernel.omega_py.omega_engine.python.hella import HellaEngine
from anomalon_kernel.frontend.ui.cli_presenter import CliPresenter


def _run_clean(presenter: CliPresenter, args) -> None:
    """Run Hella hygiene check/clean."""
    target_path = Path(args.target)
    if not target_path.exists():
        presenter.error(f"Target not found: {target_path}")
        return

    engine = HellaEngine()

    if target_path.is_file():
        files = [target_path]
    else:
        # Recursive scan
        files = list(target_path.rglob("*.py"))

    presenter.heading(f"Hella: Tidying up {len(files)} files")

    total_issues = 0

    for f in files:
        if args.fix:
            result = engine.clean_file(f)
        else:
            result = engine.check_file(f)

        if result.is_ok:
            report = result.unwrap()
            if report.issues:
                presenter.warning(f"DIRTY: {f.name} ({len(report.issues)} issues)")
                for issue in report.issues:
                    presenter.info(f"  [{issue.issue_type}] {issue.description} (L{issue.line_number})")
                total_issues += len(report.issues)
            elif args.verbose:
                presenter.success(f"CLEAN: {f.name}")

    if total_issues == 0:
        presenter.success("All clean. No issues found.")
    else:
        if args.fix:
            presenter.success(f"Cleaned {total_issues} issues (Simulated).")
        else:
            presenter.error(f"Found {total_issues} hygiene issues. Run with --fix to clean.")
