"""
--- yaml
title: cli_presenter
file_name: cli_presenter.py
file_location: ~/anomalon/anomalon_kernel/ui/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

import sys
from typing import Any, Final, Protocol

from anomalon_kernel.domain.metadata import ILogger


class ICliPresenter(Protocol):
    """Protocol for CLI presenters that dual-write to logs and stdout."""

    def heading(self, text: str, **kwargs: Any) -> None:
        pass

    def info(self, message: str, **kwargs: Any) -> None:
        pass

    def success(self, message: str, **kwargs: Any) -> None:
        pass

    def warning(self, message: str, **kwargs: Any) -> None:
        pass

    def error(self, message: str, **kwargs: Any) -> None:
        pass


class CliPresenter:
    """Default CLI presenter implementation.

    - Logs structured events to the injected ILogger (for Seq/structlog).
    - Writes human-readable lines to stdout for CLI users.
    """

    def __init__(self, log: ILogger) -> None:
        self._log: Final[ILogger] = log
        self._out: Any = sys.stdout

    def heading(self, text: str, **kwargs: Any) -> None:
        self._log.info("cli_heading", text=text, **kwargs)
        separator = "=" * len(text)
        self._out.write(f"\n{text}\n{separator}\n")
        self._out.flush()

    def info(self, message: str, **kwargs: Any) -> None:
        self._log.info("cli_info", message=message, **kwargs)
        self._out.write(f"{message}\n")
        self._out.flush()

    def success(self, message: str, **kwargs: Any) -> None:
        self._log.info("cli_success", message=message, **kwargs)
        self._out.write(f"[SUCCESS] {message}\n")
        self._out.flush()

    def warning(self, message: str, **kwargs: Any) -> None:
        self._log.warning("cli_warning", message=message, **kwargs)
        self._out.write(f"[WARN] {message}\n")
        self._out.flush()

    def error(self, message: str, **kwargs: Any) -> None:
        self._log.error("cli_error", message=message, **kwargs)
        self._out.write(f"[ERROR] {message}\n")
        self._out.flush()

