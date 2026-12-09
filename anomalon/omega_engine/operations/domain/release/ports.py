"""Domain ports for the release bounded context.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Protocol


class IProcessExecutor(Protocol):
    """Run a command and return (returncode, stdout, stderr)."""

    def run_command(
        self, cmd: list[str], cwd: Path | None = None, timeout: int | None = None
    ) -> tuple[int, str, str]:
        """Execute ``cmd`` in ``cwd``."""
        ...


class IGitProvider(Protocol):
    """Read git metadata for the tree being measured."""

    def get_head_commit(self) -> str:
        """Return the current HEAD commit hash."""
        ...

    def get_commit_timestamp(self) -> str:
        """Return the ISO 8601 commit timestamp of HEAD."""
        ...


class IHeadCheckout(Protocol):
    """Materialize one detached checkout of HEAD and remove it afterwards."""

    def materialize(self) -> Path:
        """Return a directory whose files are HEAD."""
        ...

    def release(self, path: Path) -> None:
        """Remove a directory previously returned by ``materialize``."""
        ...


class ILggrHost(Protocol):
    """Confirm a gluing comparison against native ``lggr_classify``."""

    def confirm_classify(self, e1: bool, e2: bool, eg: bool) -> str | None:
        """Return None when the host agrees, otherwise an error string."""
        ...


@dataclass(frozen=True)
class MeasurementPorts:
    """The four dependencies the receipt generator is allowed to call."""

    executor: IProcessExecutor
    git: IGitProvider
    checkout: IHeadCheckout
    lggr_host: ILggrHost
