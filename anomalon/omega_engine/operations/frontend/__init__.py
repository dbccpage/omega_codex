"""Frontend presentation layer: CLI runners, API clients, and Web UI components."""

from __future__ import annotations

from typing import Any


def __getattr__(name: str) -> Any:
    if name in ("audit_library_provenance", "query_estate_search", "run_library_ingestion"):
        from anomalon.omega_engine.operations.frontend import api

        return getattr(api, name)
    if name in ("CliView", "local_ci_main", "python_dev_main"):
        from anomalon.omega_engine.operations.frontend import cli

        return getattr(cli, name)
    if name in ("ingest_main", "ingest_research_files"):
        from anomalon.omega_engine.operations.frontend.oelib_ingest_research_files import (
            ingest_research_files,
        )
        from anomalon.omega_engine.operations.frontend.oelib_ingest_research_files import (
            main as ingest_main,
        )

        return ingest_research_files if name == "ingest_research_files" else ingest_main
    if name == "render_dashboard_html":
        from anomalon.omega_engine.operations.frontend.web_ui import render_dashboard_html

        return render_dashboard_html
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


__all__ = (
    "CliView",
    "audit_library_provenance",
    "ingest_main",
    "ingest_research_files",
    "local_ci_main",
    "python_dev_main",
    "query_estate_search",
    "render_dashboard_html",
    "run_library_ingestion",
)
