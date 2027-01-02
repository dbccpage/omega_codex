"""Inkscape CLI adapter implementing SvgToPdfPort."""

from __future__ import annotations

from pathlib import Path
import subprocess

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result


class InkscapePdfRendererAdapter:
    """Converts SVG XML bytes to vector PDF via `inkscape --pipe`."""

    def render_pdf(self, svg_bytes: bytes, pdf_path: Path) -> Result[None, Refusal]:
        try:
            subprocess.run(
                ["inkscape", "--pipe", "--export-area-page", "--export-filename=" + str(pdf_path)],
                input=svg_bytes,
                check=True,
            )
            return Ok(None)
        except (OSError, subprocess.CalledProcessError) as exc:
            return Err(Refusal(AtlasErrorCode.EXTERNAL_TOOL_FAILED, f"Inkscape PDF export failed for {pdf_path}: {exc}"))
