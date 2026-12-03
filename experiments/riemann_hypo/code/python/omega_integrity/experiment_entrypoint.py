"""Route experiment command lines through the disk-authorized SPOE.

AuthorityEffect: None. This is cooperative entrypoint enforcement, not a sandbox
against arbitrary Python execution or alteration of the program. No environment
variable grants admission. Imports of numerical functions are inert with respect
to this command-line routing contract.
"""

from __future__ import annotations

import sys
from contextlib import contextmanager
from contextvars import ContextVar
from pathlib import Path
from typing import Iterator


_RUNNING_SCRIPT: ContextVar[Path | None] = ContextVar("rh_running_script", default=None)


@contextmanager
def authorized_script_context(script: Path) -> Iterator[None]:
    """Bind one script after rh_execute has checked its disk authority."""
    token = _RUNNING_SCRIPT.set(script.resolve())
    try:
        yield
    finally:
        _RUNNING_SCRIPT.reset(token)


def route_direct_entrypoint(script: str) -> None:
    """Return only inside this script's authorized SPOE invocation.

    Otherwise forward the command line to rh_execute, which requires an explicit
    packet and checks STOP, Active, disk allowlist, and resolved experiment locus
    before executing the script. Script-specific arguments follow ``--``.
    """
    resolved = Path(script).resolve()
    if _RUNNING_SCRIPT.get() == resolved:
        return
    from rh_execute import main

    raise SystemExit(main([str(resolved), *sys.argv[1:]]))
