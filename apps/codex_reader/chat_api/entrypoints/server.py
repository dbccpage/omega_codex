"""Stdlib ThreadingHTTPServer SSE entrypoint for provider-agnostic Omega Codex chat."""

from __future__ import annotations

import argparse
from dataclasses import asdict
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
from typing import Any

from ..domain.models import ChatRequest, ChatTurn
from ..infrastructure.preview_retriever import PreviewJsonSnapshotRetriever
from ..infrastructure.providers import build_provider_registry, load_dotenv_into_map
from ..use_cases.answer_query import StreamGroundedChatUseCase


def create_server(
    host: str,
    port: int,
    preview_dir: Path,
    dotenv_path: Path,
) -> ThreadingHTTPServer:
    env = load_dotenv_into_map(dotenv_path)
    providers = build_provider_registry(env)
    retriever = PreviewJsonSnapshotRetriever(preview_dir)
    use_case = StreamGroundedChatUseCase(retriever=retriever, providers=providers)

    class Handler(BaseHTTPRequestHandler):
        def _send_cors(self) -> None:
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
            self.send_header("Access-Control-Allow-Headers", "Content-Type, Authorization")

        def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
            return

        def do_OPTIONS(self) -> None:  # noqa: N802
            self.send_response(204)
            self._send_cors()
            self.end_headers()

        def do_GET(self) -> None:  # noqa: N802
            if self.path == "/api/health":
                payload = json.dumps({"status": "ok"}).encode("utf-8")
                self.send_response(200)
                self._send_cors()
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(payload)))
                self.end_headers()
                self.wfile.write(payload)
                return

            if self.path == "/api/providers":
                # Expose ONLY availability flags and default model names — never keys
                data = [asdict(p.descriptor) for p in providers.values()]
                payload = json.dumps({"providers": data}).encode("utf-8")
                self.send_response(200)
                self._send_cors()
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(payload)))
                self.end_headers()
                self.wfile.write(payload)
                return

            self.send_response(404)
            self._send_cors()
            self.end_headers()

        def do_POST(self) -> None:  # noqa: N802
            if self.path != "/api/chat":
                self.send_response(404)
                self._send_cors()
                self.end_headers()
                return

            length = int(self.headers.get("Content-Length", "0") or "0")
            raw_body = self.rfile.read(min(length, 131072))
            try:
                body = json.loads(raw_body.decode("utf-8"))
            except json.JSONDecodeError:
                self.send_response(400)
                self._send_cors()
                self.end_headers()
                return

            history = tuple(
                ChatTurn(role=str(item.get("role", "")), content=str(item.get("content", "")))
                for item in (body.get("history") or [])
                if isinstance(item, dict)
            )
            chat_req = ChatRequest(
                query=str(body.get("query", "")),
                history=history,
                provider=str(body.get("provider", "auto")),
                model=str(body["model"]) if body.get("model") else None,
                active_claim_id=(
                    str(body["active_claim_id"]) if body.get("active_claim_id") else None
                ),
            )

            self.send_response(200)
            self._send_cors()
            self.send_header("Content-Type", "text/event-stream; charset=utf-8")
            self.send_header("Cache-Control", "no-cache")
            self.send_header("Connection", "close")
            self.end_headers()

            for event in use_case.execute(chat_req):
                frame = (
                    f"data: {json.dumps({'type': event.kind.value, **event.payload}, ensure_ascii=False)}\n\n"
                ).encode("utf-8")
                self.wfile.write(frame)
                self.wfile.flush()

    return ThreadingHTTPServer((host, port), Handler)


def main(argv: list[str] | None = None) -> int:
    repo_root = Path(__file__).resolve().parents[4]
    parser = argparse.ArgumentParser(description="Omega Codex Reader provider-agnostic SSE chat API")
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=8787)
    parser.add_argument(
        "--preview-dir",
        type=Path,
        default=repo_root / "apps/codex_reader/web/public/preview",
    )
    parser.add_argument("--dotenv", type=Path, default=repo_root / ".env")
    args = parser.parse_args(argv)
    server = create_server(args.host, args.port, args.preview_dir, args.dotenv)
    print(f"Codex Reader Chat API listening on http://{args.host}:{args.port}", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
