"""Executable standalone-reader navigation and exact guide citation custody."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import threading
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import pytest
from playwright.sync_api import expect, sync_playwright

from omega_engine_applications.omega_codex_apps.codex_search.atlas.build_reader_site import _load_reading_guides
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import (
    build_thin_heatmap_model,
    render_thin_heatmap_html,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services.dag_v2_reader import Atlas25CustodyReport


GUIDED_STATEMENT = "No Boolean assignment satisfies a = b, b = c, and c ≠ a."
GUIDED_HASH = hashlib.sha256(GUIDED_STATEMENT.encode("utf-8")).hexdigest()
GUIDED_NODE = {"id": "DER-52", "statement": GUIDED_STATEMENT, "statement_sha256": GUIDED_HASH}


def _git(repo: Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def _commit(repo: Path) -> str:
    _git(repo, "add", "--all")
    _git(repo, "-c", "user.name=Reader fixture", "-c", "user.email=reader@example.invalid",
         "commit", "--no-gpg-sign", "-qm", "Committed reader fixture")
    return _git(repo, "rev-parse", "HEAD")


def _guide_repo(
    tmp_path: Path, *, before: bytes = b"First line\nSecond line\n",
    after: bytes | None = None, expected: bytes | None = None,
    span: tuple = (1, 2), source_revision: str | None = None,
) -> tuple[Path, str, str]:
    repo = tmp_path / "source"
    repo.mkdir()
    _git(repo, "init", "-q")
    source = repo / "dag/source.md"
    source.parent.mkdir()
    source.write_bytes(before)
    historical = _commit(repo)
    source.write_bytes(before if after is None else after)
    guide_dir = repo / "omega_engine_applications/omega_codex_apps/codex_search/atlas/reading_guides"
    guide_dir.mkdir(parents=True)
    guide = {
        "claim_id": "DER-52", "statement_sha256": GUIDED_HASH,
        "source_revision": historical if source_revision is None else source_revision,
        "sources": [{"path": "dag/source.md", "sha256": hashlib.sha256(
            source.read_bytes() if expected is None else expected).hexdigest(),
            "start_line": span[0], "end_line": span[1]}],
        "prose": {"title": "Fixture prose"}, "math": {"title": "Fixture math"},
    }
    (guide_dir / "der-52.json").write_text(json.dumps(guide), encoding="utf-8")
    return repo, historical, _commit(repo)


def test_guide_rejects_current_digest_attached_to_different_historical_bytes(tmp_path: Path) -> None:
    repo, historical, current = _guide_repo(tmp_path, after=b"Changed first line\nSecond line\n")
    assert _git(repo, "show", f"{historical}:dag/source.md") != _git(repo, "show", f"{current}:dag/source.md")
    assert _load_reading_guides(repo, current, [GUIDED_NODE]) == {}


def test_guide_also_rejects_stale_current_source_with_valid_historical_digest(tmp_path: Path) -> None:
    original = b"First line\nSecond line\n"
    repo, _, current = _guide_repo(tmp_path, after=b"New first line\nSecond line\n", expected=original)
    assert _load_reading_guides(repo, current, [GUIDED_NODE]) == {}


def test_guide_preserves_verified_prior_commit_and_span_when_current_bytes_match(tmp_path: Path) -> None:
    repo, historical, current = _guide_repo(tmp_path)
    guide = _load_reading_guides(repo, current, [GUIDED_NODE])["DER-52"]
    assert historical != current
    assert guide["sources"][0]["revision"] == historical
    assert (guide["sources"][0]["start_line"], guide["sources"][0]["end_line"]) == (1, 2)
    assert guide["prose"]["title"] == "Fixture prose"


def test_guide_rejects_changed_statement_with_unchanged_cached_digest(tmp_path: Path) -> None:
    repo, _, current = _guide_repo(tmp_path)
    assert "DER-52" in _load_reading_guides(repo, current, [GUIDED_NODE])
    changed = {**GUIDED_NODE, "statement": "Some Boolean assignment satisfies all three windows."}
    assert _load_reading_guides(repo, current, [changed]) == {}


@pytest.mark.parametrize("span", [(0, 1), (2, 1), (1, 3), (True, 2), (1, True), (1.0, 2), ("1", 2)])
def test_guide_rejects_invalid_or_noninteger_spans(tmp_path: Path, span: tuple) -> None:
    repo, _, current = _guide_repo(tmp_path, span=span)
    with pytest.raises(ValueError, match="Invalid source span"):
        _load_reading_guides(repo, current, [GUIDED_NODE])


@pytest.mark.parametrize("revision", ["HEAD", "a" * 40])
def test_guide_requires_an_available_immutable_commit(tmp_path: Path, revision: str) -> None:
    repo, _, current = _guide_repo(tmp_path, source_revision=revision)
    assert _load_reading_guides(repo, current, [GUIDED_NODE]) == {}


def _standalone_reader() -> str:
    nodes = {
        key: {"id": key, "title": title, "layer": "1_MINIMAL_CHAIN_CORE", "bucket": "OWED",
              "status_detail": "OPEN_PROOF_OBLIGATION", "gate_status": "LEGACY_UNATTESTED",
              "statement": f"Recorded statement for {key}", "holds_on": [], "artifacts": []}
        for key, title in [("DER-49", "First claim"), ("DER-52", "Connected result"), ("OWE-3665", "Reading context")]
    }
    edges = {
        "out": {"edge_id": "out", "from_id": "DER-49", "to_id": "DER-52", "kind": "derives",
                "is_deductive": True, "gate_status": "LEGACY_UNATTESTED", "note": "Recorded dependency"},
        "in": {"edge_id": "in", "from_id": "OWE-3665", "to_id": "DER-49", "kind": "motivates_bridge",
               "is_deductive": False, "gate_status": "LEGACY_UNATTESTED", "note": "Reading context only"},
    }
    model = build_thin_heatmap_model(
        edition_revision="a" * 40, atlas_base_href="./atlas/", nodes=nodes, edges=edges,
        atlas_inventory=Atlas25CustodyReport("a" * 40, 0, {}, ()),
    ).unwrap()
    return render_thin_heatmap_html(model)


@pytest.mark.parametrize("width", [1280, 390])
def test_standalone_connections_execute_and_follow_peers_on_localhost(tmp_path: Path, width: int) -> None:
    (tmp_path / "index.html").write_text(_standalone_reader(), encoding="utf-8")
    server = ThreadingHTTPServer(("127.0.0.1", 0), partial(SimpleHTTPRequestHandler, directory=str(tmp_path)))
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        with sync_playwright() as playwright:
            executable = os.environ.get("PLAYWRIGHT_CHROMIUM_EXECUTABLE")
            options = {"executable_path": executable} if executable else {}
            browser = playwright.chromium.launch(headless=True, **options)
            try:
                page = browser.new_page(viewport={"width": width, "height": 900})
                errors = []
                page.on("pageerror", lambda error: errors.append(str(error)))
                page.goto(f"http://127.0.0.1:{server.server_port}/index.html#DER-49")
                expect(page.locator("#detail-id")).to_have_text("DER-49")
                page.get_by_role("tab", name="Connections", exact=True).click()
                expect(page.get_by_role("heading", name="Incoming connections", exact=True)).to_be_visible()
                expect(page.get_by_role("heading", name="Outgoing connections", exact=True)).to_be_visible()
                expect(page.locator('#tab-pane a[data-peer-id="DER-52"]')).to_have_attribute("href", "#DER-52")
                page.get_by_text("Raw connection records", exact=True).click()
                expect(page.locator("#tab-pane pre")).to_contain_text("Reading context only")
                page.locator('#tab-pane a[data-peer-id="DER-52"]').click()
                expect(page.locator("#detail-id")).to_have_text("DER-52")
                expect(page.locator("#detail-title")).to_have_text("Connected result")
                page.get_by_role("tab", name="Connections", exact=True).click()
                page.locator('#tab-pane a[data-peer-id="DER-49"]').click()
                expect(page.locator("#detail-id")).to_have_text("DER-49")
                page.get_by_role("tab", name="Connections", exact=True).click()
                page.locator('#tab-pane a[data-peer-id="OWE-3665"]').click()
                expect(page.locator("#detail-id")).to_have_text("OWE-3665")
                assert errors == []
            finally:
                browser.close()
    finally:
        server.shutdown()
        thread.join(timeout=5)
        server.server_close()
