"""Serve a built reader and send original Atlas source links to the pinned commit."""

from __future__ import annotations

import argparse
import json
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import unquote, urlsplit

from omega_engine_applications.omega_codex_apps.codex_search.atlas.pinned_sources import pinned_github_blob_url


class ReaderSiteHandler(SimpleHTTPRequestHandler):
    """Serve published files. Redirect missing Atlas source links to GitHub."""

    commit = ""

    def _repo_path(self) -> str:
        path = unquote(urlsplit(self.path).path)
        return path[1:] if path.startswith("/") else path

    def _redirect_source(self) -> bool:
        location = pinned_github_blob_url(self.commit, self._repo_path())
        if location is None:
            return False
        body = b""
        self.send_response(302)
        self.send_header("Location", location)
        self.send_header("Content-Length", "0")
        self.end_headers()
        return True

    def _published(self) -> bool:
        mapped = Path(self.translate_path(self.path))
        return mapped.is_file() or mapped.is_dir()

    def do_GET(self) -> None:
        if self._published():
            super().do_GET()
            return
        if not self._redirect_source():
            self.send_error(404)

    def do_HEAD(self) -> None:
        if self._published():
            super().do_HEAD()
            return
        if not self._redirect_source():
            self.send_error(404)


def load_edition_commit(directory: Path) -> str:
    record = json.loads((directory / "edition.json").read_text(encoding="utf-8"))
    commit = str(record["commit"])
    if pinned_github_blob_url(commit, "dag/codex_spine.json") is None:
        raise ValueError(f"edition.json commit is not a full revision: {commit!r}")
    return commit


def make_handler(directory: Path, commit: str):
    class BoundReaderSiteHandler(ReaderSiteHandler):
        pass

    BoundReaderSiteHandler.commit = commit
    return partial(BoundReaderSiteHandler, directory=str(directory))


def serve_reader_site(directory: Path, bind: str, port: int) -> None:
    commit = load_edition_commit(directory)
    handler = make_handler(directory, commit)
    server = ThreadingHTTPServer((bind, port), handler)
    print(f"Serving {directory} at http://{bind}:{port}/ (edition {commit})")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", required=True, type=Path, help="Printed build directory")
    parser.add_argument("--bind", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=4174)
    args = parser.parse_args()
    serve_reader_site(args.directory.resolve(), args.bind, args.port)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
