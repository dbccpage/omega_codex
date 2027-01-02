"""Reader-site links: original Atlas pages and pilot export anchors."""

from __future__ import annotations

import base64
import gzip
import http.client
import json
import os
import re
import shutil
import subprocess
import threading
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import quote, urljoin, urlsplit

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import render_thin_heatmap_html
from omega_engine_applications.omega_codex_apps.codex_search.atlas.pinned_sources import pilot_reader_links, pinned_github_blob_url
from omega_engine_applications.omega_codex_apps.codex_search.atlas.serve_reader_site import make_handler
from omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases.build_dag_v2_reader import resolve_atlas_25_dir
from omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases.render_pilot_pages import RenderPilotPagesUseCase
from http.server import ThreadingHTTPServer

REPO_ROOT = Path(__file__).resolve().parents[5]
COMMIT = "e4e6d035a04dbc508c031db4a27c4155b4bbac92"
DER52_PROSE = "dag/derivations/06_wdp/der_52_wdp_local_compatibility_and_overlap_frustration.md"


class _Anchors(HTMLParser):
    def __init__(self) -> None:
        super().__init__()
        self.links: list[tuple[str, str]] = []
        self._href: str | None = None
        self._text: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag != "a":
            return
        self._href = dict(attrs).get("href")
        self._text = []

    def handle_data(self, data: str) -> None:
        if self._href is not None:
            self._text.append(data)

    def handle_endtag(self, tag: str) -> None:
        if tag == "a" and self._href is not None:
            self.links.append((self._href, "".join(self._text)))
            self._href = None


def _anchors(html: str) -> list[tuple[str, str]]:
    parser = _Anchors()
    parser.feed(html)
    return parser.links


def _atlas_local_href(path: str) -> str:
    return "../" + "/".join(quote(part, safe="-_.!~*'()") for part in path.split("/"))


def _derivation_paths(html: str) -> list[str]:
    payload = re.search(r'id="files">([^<]+)', html)
    assert payload is not None
    rows = json.loads(gzip.decompress(base64.b64decode(payload.group(1))))
    return [row[0] for row in rows]


def _request(port: int, path: str) -> tuple[int, str, bytes]:
    connection = http.client.HTTPConnection("127.0.0.1", port, timeout=10)
    connection.request("GET", path)
    response = connection.getresponse()
    body = response.read()
    status = response.status
    location = response.getheader("Location") or ""
    connection.close()
    return status, location, body


def test_pinned_source_urls_match_the_vercel_helper() -> None:
    cases = [
        "dag/codex_spine.json",
        "dag/derivation_layout.tsv",
        DER52_PROSE,
        "lean-toolchain",
        "fm/lean/Math/WitnessedDifference/FiniteHostPrinciples.lean",
        "dag/a b.md",
        "dag/a(b).md",
        "dag/../secret",
        "code/main.rs",
        "",
    ]
    node = subprocess.run(
        [
            "node",
            "--input-type=module",
            "-e",
            (
                "import { pinnedSourceLocation } from './omega_engine_applications/omega_codex_apps/codex_search/atlas/pinned_source_location.mjs';"
                "const commit = process.env.PIN_COMMIT;"
                "const cases = JSON.parse(process.env.PIN_CASES);"
                "console.log(JSON.stringify(cases.map((item) => pinnedSourceLocation(commit, item))));"
            ),
        ],
        cwd=REPO_ROOT,
        check=True,
        capture_output=True,
        text=True,
        env={**os.environ, "PIN_COMMIT": COMMIT, "PIN_CASES": json.dumps(cases)},
    )
    javascript = json.loads(node.stdout)
    assert javascript == [pinned_github_blob_url(COMMIT, item) for item in cases]


def test_original_atlas_links_and_pilot_exports_resolve(tmp_path: Path) -> None:
    site = tmp_path / "site"
    atlas = site / "atlas"
    atlas.mkdir(parents=True)
    atlas_src = resolve_atlas_25_dir(REPO_ROOT / "atlas")
    shutil.copy2(atlas_src / "reconstruction_map.html", atlas / "reconstruction_map.html")
    shutil.copy2(atlas_src / "derivation_files.html", atlas / "derivation_files.html")
    (site / "edition.json").write_text(json.dumps({"commit": COMMIT}) + "\n", encoding="utf-8")

    map_html = (atlas / "reconstruction_map.html").read_text(encoding="utf-8")
    files_html = (atlas / "derivation_files.html").read_text(encoding="utf-8")
    assert "function repoLink(path,label=path)" in map_html
    assert "const local='<a href=\"../'+parts.map(encodeURIComponent).join('/')+'\"" in map_html
    assert "repoLink('dag/codex_spine.json','Spine')" in map_html
    assert DER52_PROSE in _derivation_paths(files_html)
    footer = next(href for href, _label in _anchors(files_html) if href.endswith("derivation_layout.tsv"))
    assert footer == "../dag/derivation_layout.tsv"

    rendered = RenderPilotPagesUseCase().execute(
        workspace_root=REPO_ROOT,
        manifest_path=REPO_ROOT / "apps" / "codex_search" / "atlas" / "pilot_manifests" / "pilot_source_manifest.json",
        out_root=site / "pilot",
        edition_label=COMMIT,
    )
    assert rendered.is_ok, rendered
    bundle = rendered.unwrap()
    pages = [pilot_reader_links(COMMIT, claim) for claim in bundle.pages]
    index = render_thin_heatmap_html(
        {
            "edition_revision": COMMIT,
            "atlas_base_href": "./atlas/",
            "pilot_pages": pages,
            "nodes": [],
            "edge_count": 0,
            "edge_gate_status_counts": {},
            "stages": [],
        }
    )
    (site / "index.html").write_text(index, encoding="utf-8")
    featured = _anchors(index)
    for claim, stem in (("DER-52", "der_52"), ("DER-49", "der_49"), ("OWE-3665", "owe_3665")):
        directory = f"./pilot/editions/{COMMIT}/"
        assert (f"{directory}{stem}.html", f"Read {claim}") in featured
        assert (f"{directory}{stem}.md", f"{claim} Markdown") in featured
        assert (f"{directory}{stem}.export.json", f"{claim} JSON") in featured
        assert (f"{directory}{stem}.bib", f"{claim} BibTeX") in featured
        page_html = (site / "pilot" / "editions" / COMMIT / f"{stem}.html").read_text(encoding="utf-8")
        page_links = _anchors(page_html)
        assert (f"{stem}.md", "Markdown") in page_links
        assert (f"{stem}.export.json", "JSON") in page_links
        assert (f"{stem}.bib", "BibTeX") in page_links

    server = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(site, COMMIT))
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    port = server.server_address[1]
    try:
        checks = {
            "/atlas/reconstruction_map.html": None,
            "/atlas/derivation_files.html": None,
            urljoin("/atlas/reconstruction_map.html", _atlas_local_href("dag/codex_spine.json")): "dag/codex_spine.json",
            urljoin("/atlas/derivation_files.html", footer): "dag/derivation_layout.tsv",
            urljoin("/atlas/derivation_files.html", _atlas_local_href(DER52_PROSE)): DER52_PROSE,
            "/not-a-published-reader-path": None,
            "/dag/%2e%2e/secret": None,
        }
        for path, repo_path in checks.items():
            status, location, _body = _request(port, path)
            if repo_path is None and path.endswith(".html"):
                assert status == 200, path
            elif repo_path is None:
                assert status == 404, path
                assert location == ""
            else:
                assert status == 302, path
                assert location == pinned_github_blob_url(COMMIT, repo_path)
        for href, label in featured:
            if label.endswith(("Markdown", "JSON", "BibTeX")) or label.startswith("Read "):
                status, _location, body = _request(port, urlsplit(urljoin("/index.html", href)).path)
                assert status == 200, href
                if label.endswith("Markdown"):
                    assert b"Page Status:" in body
                elif label.endswith("JSON"):
                    assert b"omega_codex.pilot_page_export/1" in body
                elif label.endswith("BibTeX"):
                    assert body.startswith(b"@misc{")
    finally:
        server.shutdown()
        thread.join(timeout=5)
        server.server_close()
