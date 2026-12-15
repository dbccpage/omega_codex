"""
--- yaml
id: CLI-004
title: azazello_cli
file_name: azazello.py
file_location: anomalon_kernel/interfaces/cli/
status: Tier 1
substrate: Python
---
Azazello CLI Module.

Routes commands to the Azazello Engine (T004).
"""

import sys
from pathlib import Path

from anomalon_kernel.omega_py.omega_engine.python.azazello import AzazelloEngine
from anomalon_kernel.frontend.ui.cli_presenter import CliPresenter


def _run_audit(presenter: CliPresenter, args) -> None:
    """Run Azazello security audit."""
    target_path = Path(args.target)
    if not target_path.exists():
        presenter.error(f"Target not found: {target_path}")
        return

    engine = AzazelloEngine()

    if target_path.is_file():
        files = [target_path]
    else:
        # Recursive scan
        files = list(target_path.rglob("*.py")) + list(target_path.rglob("*.rs"))

    if args.level == "fuzz":
        _run_fuzz(presenter, args, engine, files)
    else:
        _run_static_audit(presenter, files, engine)


def _run_static_audit(presenter: CliPresenter, files: list[Path], engine: AzazelloEngine) -> None:
    """Run static analysis audit."""
    presenter.heading(f"Azazello: Initializing Hit on {len(files)} targets")

    total_issues = 0
    clean_score = 0.0

    for f in files:
        result = engine.audit_file(f)
        if result.is_ok:
            report = result.unwrap()
            if report.vulnerabilities:
                presenter.error(f"FAIL: {f.name} (Score: {report.score}%)")
                for v in report.vulnerabilities:
                    presenter.warning(f"  [{v.severity}] {v.description} (L{v.line_number})")
                total_issues += len(report.vulnerabilities)
            clean_score += report.score

    avg_score = clean_score / len(files) if files else 0.0

    if total_issues == 0:
        presenter.success(f"Audit Clean. Score: {avg_score:.1f}%")
    else:
        presenter.error(f"Audit Failed. Found {total_issues} issues. Score: {avg_score:.1f}%")


def _run_fuzz(presenter: CliPresenter, args, engine: AzazelloEngine, files: list[Path]) -> None:
    """Run aggressive fuzzing."""
    import importlib.util
    import inspect

    presenter.heading("Azazello: Fuzzing Protocols Engaged")

    for f in files:
        if f.suffix != ".py":
            continue

        try:
            # Dynamic import
            module_name = f.stem
            spec = importlib.util.spec_from_file_location(module_name, f)
            if not spec or not spec.loader:
                continue
            module = importlib.util.module_from_spec(spec)
            sys.modules[module_name] = module
            spec.loader.exec_module(module)

            # Find functions
            functions = inspect.getmembers(module, inspect.isfunction)

            for name, func in functions:
                if func.__module__ != module_name:
                    continue  # Skip imported functions

                presenter.info(f"Fuzzing: {name} in {f.name}")
                result = engine.fuzz_function(func, iterations=50) # default low for CLI

                report = result.unwrap()
                if report.failures > 0:
                    presenter.error(f"  CRASH: {name} failed {report.failures}/{report.iterations} times")
                    for crash in report.crashes[:3]: # limit output
                        presenter.warning(f"    {crash}")
                else:
                    presenter.success(f"  CLEAN: {name}")

        except Exception as e:
            presenter.error(f"Could not fuzz {f.name}: {e}")

