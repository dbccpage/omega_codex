"""Notebook Execution Entrypoint via nbclient/nbformat (ROP Result, zero raw exec).

AuthorityEffect: None.
"""

from __future__ import annotations

import asyncio
import importlib
import sys
from pathlib import Path
from typing import Any

from gr_l1.domain.result import DomainError, Err, Ok, Result


def default_notebook_path() -> Path:
    """Resolve the package-local reviewer notebook path."""
    exp_root = Path(__file__).resolve().parents[3]
    return exp_root / "jupyter_notebooks" / "reviewer_constraint_closure_l1.ipynb"


def _configure_windows_selector_loop() -> None:
    if sys.platform != "win32":
        return
    policy_cls: Any = getattr(asyncio, "WindowsSelectorEventLoopPolicy", None)
    if policy_cls is not None and not isinstance(asyncio.get_event_loop_policy(), policy_cls):
        asyncio.set_event_loop_policy(policy_cls())


def _load_notebook_modules() -> Result[tuple[Any, Any, Any, Any], DomainError]:
    try:
        nbformat_mod: Any = importlib.import_module("nbformat")
        nbclient_mod: Any = importlib.import_module("nbclient")
        nbclient_exc: Any = importlib.import_module("nbclient.exceptions")
        kernelspec_mod: Any = importlib.import_module("jupyter_client.kernelspec")
    except ImportError as exc:
        return Err(
            DomainError(
                "MISSING_NOTEBOOK_RUNNER",
                f"Notebook execution packages unavailable (install .[notebooks]): {exc}",
            ),
            refusal=True,
        )
    return Ok((nbformat_mod, nbclient_mod, nbclient_exc, kernelspec_mod))


def execute_notebook(
    notebook_path: Path | None = None,
    timeout: int = 120,
    kernel_name: str = "python3",
) -> Result[Path, DomainError]:
    """Execute a Jupyter notebook through nbclient/nbformat with typed ROP refusals."""
    if isinstance(timeout, bool) or timeout <= 0:
        return Err(
            DomainError("INVALID_TIMEOUT", f"timeout must be positive int, got {timeout!r}"),
            refusal=True,
        )
    if not kernel_name or not kernel_name.strip():
        return Err(
            DomainError("INVALID_KERNEL_NAME", "kernel_name must be a non-empty string"),
            refusal=True,
        )
    target = default_notebook_path() if notebook_path is None else Path(notebook_path)
    if not target.is_file():
        return Err(
            DomainError("MISSING_NOTEBOOK", f"Notebook path {target} does not exist"),
            refusal=True,
        )

    mods_res = _load_notebook_modules()
    if isinstance(mods_res, Err):
        return mods_res
    nbformat_mod, nbclient_mod, nbclient_exc, kernelspec_mod = mods_res.value
    no_such_kernel_cls: type[BaseException] = kernelspec_mod.NoSuchKernel
    cell_exec_err_cls: type[BaseException] = nbclient_exc.CellExecutionError
    dead_kernel_err_cls: type[BaseException] = nbclient_exc.DeadKernelError

    _configure_windows_selector_loop()
    try:
        kernelspec_mod.KernelSpecManager().get_kernel_spec(kernel_name)
        nb_node = nbformat_mod.read(target, as_version=4)
        client = nbclient_mod.NotebookClient(
            nb_node,
            timeout=timeout,
            startup_timeout=max(timeout, 120),
            kernel_name=kernel_name,
        )
        client.execute()
    except no_such_kernel_cls as exc:
        return Err(
            DomainError("MISSING_KERNEL", f"Jupyter kernel {kernel_name!r} not found: {exc}"),
            refusal=True,
        )
    except (
        cell_exec_err_cls,
        dead_kernel_err_cls,
        KeyError,
        RuntimeError,
        TimeoutError,
        OSError,
        ValueError,
    ) as exc:
        return Err(
            DomainError("NOTEBOOK_EXECUTION_FAILED", f"Notebook execution failed: {exc}"),
            refusal=True,
        )
    return Ok(target)


def main(notebook_path: Path | None = None, argv: list[str] | None = None) -> int:
    """CLI wrapper returning 0 on Ok and 1 on typed Err."""
    resolved_path = notebook_path
    if resolved_path is None and argv is not None and len(argv) > 0:
        resolved_path = Path(argv[0])
    res = execute_notebook(notebook_path=resolved_path)
    if isinstance(res, Err):
        print(f"ERROR [{res.error.code}]: {res.error.message}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(argv=sys.argv[1:]))

__all__ = ["default_notebook_path", "execute_notebook", "main"]
