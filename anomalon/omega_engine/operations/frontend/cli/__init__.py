"""CLI frontend runners for anomalon.omega_engine.operations."""

from __future__ import annotations

from typing import Any


def __getattr__(name: str) -> Any:
    if name in ("CliView", "local_ci_main"):
        from anomalon.omega_engine.operations.frontend.cli.local_ci_cli import (
            CliView,
        )
        from anomalon.omega_engine.operations.frontend.cli.local_ci_cli import (
            main as local_ci_main,
        )

        return CliView if name == "CliView" else local_ci_main
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


__all__ = (
    "CliView",
    "local_ci_main",
)
