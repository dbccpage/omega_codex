"""Port protocols for external tools (OpenAI, Chromium/Playwright, Inkscape, scripts)."""

from __future__ import annotations

from typing import Any, Protocol, Sequence

from ..rop import Refusal, Result


class OpenAIVectorStorePort(Protocol):
    """Protocol for optional OpenAI Vector Store lookups and batch uploads."""

    def fetch_store_metadata(self, api_key: str, store_ids: list[str]) -> list[dict[str, Any]]:
        ...

    def search_stores(
        self, api_key: str, query: str, store_ids: list[str], max_num_results: int
    ) -> list[dict[str, Any]]:
        ...

    def upload_and_attach_batch(
        self,
        api_key: str,
        store_id: str,
        items: Sequence[dict[str, Any]],
    ) -> Result[dict[str, Any], Refusal]:
        """Upload item payloads to /v1/files and attach them to `store_id` via file_batches."""
        ...


class BrowserExportPort(Protocol):
    """Protocol for exporting rendered SVG/TSV assets from reconstruction_map.html."""

    def export_downloads(
        self, html_path: Any, button_to_filename: dict[str, str], check_only: bool, atlas_dir: Any
    ) -> Result[list[str], Refusal]:
        ...


class SvgToPdfPort(Protocol):
    """Protocol for rendering an SVG XML byte stream to a PDF file."""

    def render_pdf(self, svg_bytes: bytes, pdf_path: Any) -> Result[None, Refusal]:
        ...


class ScriptRunnerPort(Protocol):
    """Protocol for running sibling Atlas orchestration sub-steps."""

    def run_python_script(
        self, script_name: str, args: list[str], extra_env: dict[str, str] | None = None
    ) -> Result[None, Refusal]:
        ...
