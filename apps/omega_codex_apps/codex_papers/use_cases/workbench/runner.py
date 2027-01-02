"""Deterministic finite demos for the Omega Engine and DDA source adapters.

Each demo uses fixed, local inputs and turns either an output or a bounded
failure into a report. The reports are implementation traces only; they do
not establish general mathematical, publication, deployment, or authority
claims.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Callable, Optional, Sequence

from omega_engine_applications.omega_codex_apps.codex_papers.domain.rop.result import Err, Ok, Refusal, Result

from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.boundary import VerifierExecution
from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.models import DemoReport, DemoRun
from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.ports import (
    ReceiptStorePort,
    SourceLoaderPort,
    VerifierPort,
)
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.workbench.receipt_store import FilesystemReceiptStore
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.workbench.verifier_runner import run_verifier
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.workbench.demos_field import (
    demo_context_exposure,
    demo_exact_repair,
    demo_residual_projection,
)
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.workbench.demos_gate import demo_terminalization, demo_typed_refusal
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.workbench.demos_omega import demo_omega
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.workbench.demos_trace import (
    demo_descent,
    demo_integration_tape,
    demo_structural_lift,
)
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.workbench.normalize import available_operations, normalize_operation

DemoBuilder = Callable[[Optional[SourceLoaderPort]], Result[DemoReport, Refusal]]

_DEMO_BUILDERS: dict[str, DemoBuilder] = {
    "omega": demo_omega,
    "E": demo_exact_repair,
    "R": demo_residual_projection,
    "C": demo_context_exposure,
    "I": demo_integration_tape,
    "Lambda": demo_structural_lift,
    "D": demo_descent,
    "M": demo_typed_refusal,
    "T": demo_terminalization,
}


def run_paper(
    paper_dir: Path,
    command: Optional[Sequence[str]] = None,
    timeout: float = 300.0,
    verifier: Optional[VerifierPort] = None,
) -> Result[VerifierExecution, Refusal]:
    """Execute a paper verifier through the infrastructure port."""

    port = run_verifier if verifier is None else verifier
    argv = None if command is None else tuple(command)
    return port(paper_dir, argv, timeout)


def run_operation(
    operation: str,
    loader: Optional[SourceLoaderPort] = None,
) -> Result[DemoRun, Refusal]:
    """Run one normalized demo or every deterministic finite demo."""

    normalized = normalize_operation(operation)
    if normalized.is_err:
        return Err(normalized.unwrap_err())
    name = normalized.unwrap()
    if name == "all":
        reports: list[DemoReport] = []
        for operation_name in available_operations():
            built = _DEMO_BUILDERS[operation_name](loader)
            if built.is_err:
                return Err(built.unwrap_err())
            reports.append(built.unwrap())
        return Ok(DemoRun(tuple(reports)))
    built = _DEMO_BUILDERS[name](loader)
    if built.is_err:
        return Err(built.unwrap_err())
    return Ok(DemoRun((built.unwrap(),)))


def write_run(
    run: DemoRun,
    output_dir: Path,
    store: Optional[ReceiptStorePort] = None,
) -> tuple[Path, Path]:
    """Write a canonical JSON receipt and a compact replay JSONL trace."""

    target = FilesystemReceiptStore() if store is None else store
    return target.write_run(run, output_dir)


def read_replay(path: Path, store: Optional[ReceiptStorePort] = None) -> object:
    """Read a receipt JSON document or a line-oriented trace without executing it."""

    target = FilesystemReceiptStore() if store is None else store
    return target.read_replay(path)


__all__ = [
    "available_operations",
    "normalize_operation",
    "read_replay",
    "run_operation",
    "run_paper",
    "write_run",
]
