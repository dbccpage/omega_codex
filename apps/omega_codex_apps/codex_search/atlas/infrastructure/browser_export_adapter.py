"""Playwright Chromium adapter implementing BrowserExportPort."""

from __future__ import annotations

from pathlib import Path
import shutil
import tempfile

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result


class PlaywrightBrowserExportAdapter:
    """Exports SVG and TSV downloads directly from reconstruction_map.html via Chromium."""

    def export_downloads(
        self, html_path: Path, button_to_filename: dict[str, str], check_only: bool, atlas_dir: Path
    ) -> Result[list[str], Refusal]:
        from playwright.sync_api import sync_playwright

        html_path = Path(html_path)
        atlas_dir = Path(atlas_dir)
        exported: list[str] = []
        with tempfile.TemporaryDirectory(dir=atlas_dir) as temp, sync_playwright() as playwright:
            browser = playwright.chromium.launch(executable_path=shutil.which("chromium"))
            try:
                page = browser.new_page()
                url = "http://localhost/reconstruction_map.html"
                page.route(
                    url,
                    lambda route: route.fulfill(path=html_path, content_type="text/html; charset=utf-8"),
                )
                page.goto(url)
                page.wait_for_function("document.getElementById('scene').textContent !== 'Opening the reconstruction…'")
                if page.locator("#scene").inner_text() == "Could not open the snapshot":
                    return Err(Refusal(AtlasErrorCode.EXTERNAL_TOOL_FAILED, page.locator("#detail").inner_text()))
                for button, filename in button_to_filename.items():
                    with page.expect_download() as result:
                        page.locator("#" + button).click()
                    download = result.value
                    if download.suggested_filename != filename:
                        return Err(
                            Refusal(
                                AtlasErrorCode.VALIDATION_ERROR,
                                f"Unexpected filename for {button}: {download.suggested_filename}",
                            )
                        )
                    download.save_as(Path(temp) / filename)
            finally:
                browser.close()

            for filename in button_to_filename.values():
                generated = Path(temp) / filename
                target = atlas_dir / filename
                if check_only:
                    if not target.is_file() or target.read_bytes() != generated.read_bytes():
                        return Err(Refusal(AtlasErrorCode.STALE_CROSSWALK, f"Export differs from page: {filename}"))
                else:
                    generated.replace(target)
                exported.append(filename)
        return Ok(exported)
