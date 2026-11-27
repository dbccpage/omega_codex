"""Notebook Execution Entrypoint via nbclient/nbformat (ROP Result, zero raw exec).

AuthorityEffect: None.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import Callable, cast

from gr_l1.domain.result import DomainError, Err, Ok, Result


def default_notebook_path() -> Path:
    """Resolve the package-local reviewer notebook path."""
    exp_root = Path(__file__).resolve().parents[3]
    return exp_root / "jupyter_notebooks" / "reviewer_constraint_closure_l1.ipynb"


def execute_notebook(
    notebook_path: Path | None = None,
    timeout: int = 120,
) -> Result[Path, DomainError]:
    """Execute a Jupyter notebook through nbclient/nbformat with typed ROP refusals."""
    if isinstance(timeout, bool) or timeout <= 0:
        return Err(
            DomainError("INVALID_TIMEOUT", f"timeout must be positive int, got {timeout!r}"),
            refusal=True,
        )
    target = default_notebook_path() if notebook_path is None else Path(notebook_path)
    if not target.is_file():
        return Err(
            DomainError("MISSING_NOTEBOOK", f"Notebook path {target} does not exist"),
            refusal=True,
        )

    try:
        import nbformat
        from jupyter_client.kernelspec import NoSuchKernel
        from nbclient import NotebookClient
        from nbclient.exceptions import CellExecutionError
    except ImportError as exc:
        return Err(
            DomainError("MISSING_NOTEBOOK_RUNNER", f"notebook dependencies unavailable: {exc}"),
            refusal=True,
        )

    try:
        read_notebook = cast(Callable[..., nbformat.NotebookNode], nbformat.read)
        nb_node = read_notebook(target, as_version=4)
        client = NotebookClient(nb_node, timeout=timeout, kernel_name="python3")
        client.execute()
    except NoSuchKernel as exc:
        return Err(
            DomainError("MISSING_NOTEBOOK_KERNEL", f"Python notebook kernel unavailable: {exc}"),
            refusal=True,
        )
    except (CellExecutionError, TimeoutError, OSError, ValueError, RuntimeError) as exc:
        return Err(
            DomainError("NOTEBOOK_EXECUTION_FAILED", f"Notebook execution failed: {exc}"),
            refusal=True,
        )
    return Ok(target)


def main(notebook_path: Path | None = None) -> int:
    """CLI wrapper returning 0 on Ok and 1 on typed Err."""
    res = execute_notebook(notebook_path=notebook_path)
    if isinstance(res, Err):
        print(f"ERROR [{res.error.code}]: {res.error.message}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

__all__ = ["default_notebook_path", "execute_notebook", "main"]
