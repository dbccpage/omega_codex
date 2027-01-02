"""Stdlib ThreadingHTTPServer SSE & REST entrypoint for Omega Codex v1/v2 APIs."""

from __future__ import annotations

import argparse
from dataclasses import asdict
from datetime import datetime
import html
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import re
import select
import socket
from typing import Any, Callable
from urllib.parse import parse_qs, unquote, urlparse

from ..domain.models import ChatRequest, ChatTurn
from ..domain.v2_models import (
    ApiError,
    ApiErrorCode,
    ContextPacketRequest,
    Err,
    HybridSearchRequest,
    IngestSourceRequest,
    LeaseClaimRequest,
    Ok,
    PaperCompileRequest,
    ProposalEdgeInput,
    ProposalNodeInput,
    Result,
    parse_optional_list,
    parse_strict_int,
    parse_strict_str,
    serialize_canonical_json,
)
from ..infrastructure.codex_papers_adapter import CodexPapersAdapter
from ..infrastructure.dag_v2_store_adapter import (
    DagV2SnapshotRetriever,
    ShardedDagV2ReadAdapter,
)
from ..infrastructure.lease_and_proposal_repo import (
    InMemoryProposalAndLeaseRepo,
    is_valid_proposal_id,
)
from ..infrastructure.preview_retriever import PreviewJsonSnapshotRetriever
from ..infrastructure.providers import build_provider_registry, load_dotenv_into_map
from ..infrastructure.rust_gate_adapter import SubprocessRustGateAdapter
from ..use_cases.answer_query import StreamGroundedChatUseCase
from ..use_cases.graph_queries import (
    GetEdgeDetailUseCase,
    GetGapsUseCase,
    GetGraphOverviewUseCase,
    GetNodeDetailUseCase,
    GetPrerequisiteChainUseCase,
)
from ..use_cases.proposals_and_leases import (
    ClaimLeaseUseCase,
    CreateEdgeProposalUseCase,
    CreateNodeProposalUseCase,
    VerifyProposalUseCase,
)
from ..use_cases.search_and_packets import (
    BuildContextPacketUseCase,
    HybridSearchUseCase,
)
from ..use_cases.papers_and_ingest import (
    CompilePaperFromDagUseCase,
    IngestExternalSourceUseCase,
)


_ASCII_INT_RE = re.compile(r"^-?[0-9]+$")


def _parse_query_int(raw: str, field_name: str) -> Result[int, ApiError]:
    cleaned = raw.strip()
    if _ASCII_INT_RE.fullmatch(cleaned) is None:
        return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, f"Invalid {field_name}", 400))
    return Ok(int(cleaned))


def create_server(
    host: str,
    port: int,
    preview_dir: Path,
    dotenv_path: Path,
    v2_root: Path | None = None,
    repo_root: Path | None = None,
    binary_path: Path | None = None,
    scratch_dir: Path | None = None,
    clock: Callable[[], datetime] | None = None,
    workspace_root: Path | None = None,
) -> ThreadingHTTPServer:
    resolved_v2_root = Path(v2_root).resolve() if v2_root else None
    if repo_root is not None:
        resolved_repo_root = Path(repo_root).resolve()
    elif workspace_root is not None:
        resolved_repo_root = Path(workspace_root).resolve()
    elif (
        resolved_v2_root is not None
        and resolved_v2_root.name == "v2"
        and resolved_v2_root.parent.name == "dag"
    ):
        resolved_repo_root = resolved_v2_root.parent.parent
    else:
        resolved_repo_root = Path(__file__).resolve().parents[5]
    if resolved_v2_root is None:
        resolved_v2_root = resolved_repo_root / "dag" / "v2"
    taxonomy_dir = resolved_v2_root.parent / "taxonomy"
    if not taxonomy_dir.is_dir():
        taxonomy_dir = resolved_repo_root / "dag" / "taxonomy"

    env = load_dotenv_into_map(dotenv_path)
    providers = build_provider_registry(env)
    retriever = PreviewJsonSnapshotRetriever(preview_dir)
    chat_use_case = StreamGroundedChatUseCase(retriever=retriever, providers=providers)

    v2_read = ShardedDagV2ReadAdapter(
        v2_root=resolved_v2_root,
        taxonomy_dir=taxonomy_dir,
        repo_root=resolved_repo_root,
    )
    v2_chat_retriever = DagV2SnapshotRetriever(v2_read)
    v2_chat_use_case = StreamGroundedChatUseCase(retriever=v2_chat_retriever, providers=providers)

    proposal_repo = InMemoryProposalAndLeaseRepo(clock=clock)
    proposal_repo.load_proposals_from_dir(resolved_v2_root / "proposals")
    rust_gate = SubprocessRustGateAdapter(
        v2_root=resolved_v2_root,
        repo_root=resolved_repo_root,
        binary_path=binary_path,
        scratch_dir=scratch_dir,
    )

    overview_uc = GetGraphOverviewUseCase(v2_read)
    node_uc = GetNodeDetailUseCase(v2_read)
    edge_uc = GetEdgeDetailUseCase(v2_read)
    chain_uc = GetPrerequisiteChainUseCase(v2_read)
    gaps_uc = GetGapsUseCase(v2_read)
    search_uc = HybridSearchUseCase(v2_read)
    packet_uc = BuildContextPacketUseCase(v2_read)
    prop_node_uc = CreateNodeProposalUseCase(v2_read, proposal_repo)
    prop_edge_uc = CreateEdgeProposalUseCase(v2_read, proposal_repo)
    verify_uc = VerifyProposalUseCase(proposal_repo, rust_gate)
    lease_uc = ClaimLeaseUseCase(v2_read, proposal_repo)
    papers_workspace_root = (
        resolved_v2_root.parent.parent
        if resolved_v2_root.name == "v2" and resolved_v2_root.parent.name == "dag"
        else resolved_repo_root
    )
    papers_adapter = CodexPapersAdapter(workspace_root=papers_workspace_root, scratch_dir=scratch_dir)
    compile_paper_uc = CompilePaperFromDagUseCase(papers_adapter)
    ingest_source_uc = IngestExternalSourceUseCase(papers_adapter, proposal_repo)

    class Handler(BaseHTTPRequestHandler):
        def _resolve_alias_str(
            self,
            body: dict[str, Any],
            primary: str,
            alias: str,
            *,
            required: bool,
            default: str = "",
        ) -> Result[str, ApiError]:
            vals: list[str] = []
            for key in (primary, alias):
                if key in body:
                    s_res = parse_strict_str(body[key], key, allow_empty=not required)
                    if s_res.is_err():
                        return Err(s_res.error)
                    vals.append(s_res.value)
            if len(vals) == 2 and vals[0] and vals[1] and vals[0] != vals[1]:
                return Err(
                    ApiError(
                        ApiErrorCode.VALIDATION_ERROR,
                        f"Conflicting values for {primary} and {alias}",
                        400,
                    )
                )
            resolved = next((v for v in vals if v), default)
            if required and not resolved:
                return Err(
                    ApiError(
                        ApiErrorCode.VALIDATION_ERROR,
                        f"{primary} (or {alias}) is required",
                        400,
                    )
                )
            return Ok(resolved)

        def _resolve_optional_str(
            self,
            body: dict[str, Any],
            primary: str,
            alias: str,
        ) -> Result[str | None, ApiError]:
            for key in (primary, alias):
                if key in body and body[key] is not None:
                    s_res = parse_strict_str(body[key], key, allow_empty=True)
                    if s_res.is_err():
                        return Err(s_res.error)
                    return Ok(s_res.value or None)
            return Ok(None)

        def _resolve_proposal_or_lease_snapshot(
            self,
            body: dict[str, Any],
            *,
            required: bool,
        ) -> Result[int, ApiError]:
            if "snapshot_revision" not in body:
                if required:
                    return parse_strict_int(None, "snapshot_revision")
                return Ok(v2_read.current_snapshot_seq())
            raw = body["snapshot_revision"]
            if isinstance(raw, str):
                cleaned = raw.strip()
                if not cleaned:
                    return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, "snapshot_revision cannot be empty", 400))
                if cleaned == v2_read.current_snapshot_version():
                    return Ok(v2_read.current_snapshot_seq())
                return Err(
                    ApiError(
                        ApiErrorCode.OPTIMISTIC_CONCURRENCY_MISMATCH,
                        f"Stale snapshot_revision {cleaned!r}; current snapshot_version is {v2_read.current_snapshot_version()!r}",
                        409,
                    )
                )
            return parse_strict_int(raw, "snapshot_revision")

        def _send_cors(self) -> None:
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
            self.send_header("Access-Control-Allow-Headers", "Content-Type, Authorization")

        def _drain_unread_body(
            self,
            max_drain_bytes: int = 8_388_608,
            *,
            force_stream: bool = False,
        ) -> int:
            if max_drain_bytes <= 0:
                return 0
            transfer_encoding = (self.headers.get("Transfer-Encoding") or "").lower()
            is_chunked = "chunked" in transfer_encoding
            raw_len_hdr = self.headers.get("Content-Length")
            if not is_chunked and raw_len_hdr is not None:
                raw_len = raw_len_hdr.strip()
                if not (raw_len.isascii() and raw_len.isdigit()):
                    return 0
                length = int(raw_len)
                if length <= 0:
                    return 0
                remaining = min(length, max_drain_bytes)
            else:
                if not is_chunked and not force_stream:
                    try:
                        ready, _, _ = select.select([self.connection], [], [], 0.0)
                    except OSError:
                        return 0
                    if not ready:
                        return 0
                remaining = max_drain_bytes

            drained = 0
            old_timeout: float | None = None
            try:
                old_timeout = self.connection.gettimeout()
                self.connection.settimeout(0.05)
                while remaining > 0:
                    ready, _, _ = select.select([self.connection], [], [], 0.02)
                    if not ready:
                        break
                    chunk_limit = min(16_384, remaining)
                    if hasattr(self.rfile, "read1"):
                        chunk = self.rfile.read1(chunk_limit)
                    else:
                        chunk = self.rfile.read(chunk_limit)
                    if not chunk:
                        break
                    drained += len(chunk)
                    remaining -= len(chunk)
            except OSError:
                pass
            finally:
                try:
                    self.connection.settimeout(old_timeout)
                except OSError:
                    pass
            return drained

        def _shutdown_write_cleanly(self) -> None:
            try:
                self.wfile.flush()
            except OSError:
                pass
            try:
                self.connection.shutdown(socket.SHUT_WR)
            except OSError:
                pass

        def _send_json(
            self,
            status: int,
            data: Any,
            *,
            close_connection: bool = False,
            canonical: bool = False,
        ) -> None:
            raw_json = serialize_canonical_json(data) if (canonical and isinstance(data, dict)) else json.dumps(data, ensure_ascii=False)
            payload = raw_json.encode("utf-8")
            should_close = close_connection or status == 413
            if should_close:
                self.close_connection = True
            self.send_response(status)
            self._send_cors()
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(payload)))
            if should_close:
                self.send_header("Connection", "close")
            self.end_headers()
            self.wfile.write(payload)
            self.wfile.flush()

        def _send_html(self, status: int, body_html: str) -> None:
            payload = body_html.encode("utf-8")
            self.send_response(status)
            self._send_cors()
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)
            self.wfile.flush()

        def _send_api_error(self, err: ApiError) -> None:
            self._send_json(err.http_status, err.to_dict())

        def _read_exact_bounded(self, size: int) -> bytes | None:
            chunks: list[bytes] = []
            remaining = size
            while remaining > 0:
                chunk = self.rfile.read(min(16_384, remaining))
                if not chunk:
                    return None
                chunks.append(chunk)
                remaining -= len(chunk)
            return b"".join(chunks)

        def _read_chunked_json_body(
            self,
            *,
            max_bytes: int,
            max_drain_bytes: int,
        ) -> dict[str, Any] | None:
            decoded_chunks: list[bytes] = []
            total_decoded = 0
            total_wire = 0
            old_timeout: float | None = None
            exceeded = False
            malformed = False
            try:
                old_timeout = self.connection.gettimeout()
                self.connection.settimeout(0.05)
                while True:
                    size_line = self.rfile.readline(128)
                    if not size_line:
                        malformed = True
                        break
                    total_wire += len(size_line)
                    if not size_line.endswith(b"\n"):
                        malformed = True
                        break
                    size_token = size_line.split(b";", 1)[0].strip()
                    if not size_token:
                        malformed = True
                        break
                    try:
                        chunk_size = int(size_token, 16)
                    except ValueError:
                        malformed = True
                        break
                    if chunk_size < 0:
                        malformed = True
                        break
                    if chunk_size == 0:
                        for _ in range(64):
                            trailer = self.rfile.readline(128)
                            total_wire += len(trailer)
                            if not trailer or trailer in (b"\r\n", b"\n"):
                                break
                        break
                    if total_decoded + chunk_size > max_bytes:
                        exceeded = True
                        decoded_chunks.clear()
                        break
                    data = self._read_exact_bounded(chunk_size)
                    if data is None:
                        malformed = True
                        break
                    total_wire += len(data)
                    decoded_chunks.append(data)
                    total_decoded += len(data)
                    crlf = self.rfile.readline(4)
                    total_wire += len(crlf)
                    if crlf not in (b"\r\n", b"\n"):
                        malformed = True
                        break
            except OSError:
                malformed = True
            finally:
                try:
                    self.connection.settimeout(old_timeout)
                except OSError:
                    pass

            if exceeded:
                decoded_chunks.clear()
                self._drain_unread_body(
                    max_drain_bytes=max(0, max_drain_bytes - total_wire),
                    force_stream=True,
                )
                self._send_json(
                    413,
                    {
                        "error": ApiErrorCode.PAYLOAD_TOO_LARGE.value,
                        "message": f"Request body exceeds max_bytes ({max_bytes})",
                    },
                    close_connection=True,
                )
                self._shutdown_write_cleanly()
                return None

            if malformed:
                decoded_chunks.clear()
                self._drain_unread_body(
                    max_drain_bytes=max(0, max_drain_bytes - total_wire),
                    force_stream=True,
                )
                self._send_json(
                    400,
                    {"error": "INVALID_JSON", "message": "Request body must be valid JSON"},
                    close_connection=True,
                )
                self._shutdown_write_cleanly()
                return None

            raw_body = b"".join(decoded_chunks)
            decoded_chunks.clear()
            try:
                parsed = json.loads(raw_body.decode("utf-8"))
            except (UnicodeDecodeError, json.JSONDecodeError):
                self._send_json(
                    400,
                    {"error": "INVALID_JSON", "message": "Request body must be valid JSON"},
                    close_connection=True,
                )
                self._shutdown_write_cleanly()
                return None
            if not isinstance(parsed, dict):
                self._send_json(
                    400,
                    {"error": "INVALID_JSON", "message": "Request body must be a JSON object"},
                    close_connection=True,
                )
                self._shutdown_write_cleanly()
                return None
            return parsed

        def _read_json_body(self, max_bytes: int = 1_048_576) -> dict[str, Any] | None:
            drain_budget = max(8_388_608, max_bytes + 4_194_304)
            transfer_encoding = (self.headers.get("Transfer-Encoding") or "").lower()
            if "chunked" in transfer_encoding:
                return self._read_chunked_json_body(max_bytes=max_bytes, max_drain_bytes=drain_budget)
            raw_len_hdr = self.headers.get("Content-Length")
            if raw_len_hdr is None:
                self._drain_unread_body(max_drain_bytes=drain_budget, force_stream=True)
                self._send_json(
                    400,
                    {"error": "INVALID_JSON", "message": "Request body must be valid JSON"},
                    close_connection=True,
                )
                self._shutdown_write_cleanly()
                return None
            raw_len = raw_len_hdr.strip()
            if not (raw_len.isascii() and raw_len.isdigit()):
                self._send_json(
                    400,
                    {"error": ApiErrorCode.VALIDATION_ERROR.value, "message": "Invalid Content-Length header"},
                    close_connection=True,
                )
                self._shutdown_write_cleanly()
                return None
            length = int(raw_len)
            if length > max_bytes:
                self._drain_unread_body(max_drain_bytes=drain_budget)
                self._send_json(
                    413,
                    {
                        "error": ApiErrorCode.PAYLOAD_TOO_LARGE.value,
                        "message": f"Request body exceeds max_bytes ({max_bytes})",
                    },
                    close_connection=True,
                )
                self._shutdown_write_cleanly()
                return None
            raw_body = self.rfile.read(length)
            try:
                parsed = json.loads(raw_body.decode("utf-8"))
            except (UnicodeDecodeError, json.JSONDecodeError):
                self._send_json(400, {"error": "INVALID_JSON", "message": "Request body must be valid JSON"})
                return None
            if not isinstance(parsed, dict):
                self._send_json(400, {"error": "INVALID_JSON", "message": "Request body must be a JSON object"})
                return None
            return parsed

        def _stream_chat(self, uc: StreamGroundedChatUseCase, body: dict[str, Any]) -> None:
            history_res = parse_optional_list(body.get("history"), "history")
            if history_res.is_err():
                self._send_api_error(history_res.error)
                return
            raw_history = history_res.value or []
            if not all(isinstance(item, dict) for item in raw_history):
                self._send_api_error(
                    ApiError(ApiErrorCode.VALIDATION_ERROR, "history must be a list of JSON objects", 400)
                )
                return
            history = tuple(
                ChatTurn(role=str(item.get("role", "")), content=str(item.get("content", "")))
                for item in raw_history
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

            for event in uc.execute(chat_req):
                frame = (
                    f"data: {json.dumps({'type': event.kind.value, **event.payload}, ensure_ascii=False)}\n\n"
                ).encode("utf-8")
                self.wfile.write(frame)
                self.wfile.flush()

        def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
            return

        def do_OPTIONS(self) -> None:  # noqa: N802
            self.send_response(204)
            self._send_cors()
            self.end_headers()

        def do_GET(self) -> None:  # noqa: N802
            parsed = urlparse(self.path)
            path = parsed.path
            qs = parse_qs(parsed.query)

            if path == "/api/health":
                self._send_json(200, {"status": "ok"})
                return

            if path == "/api/providers":
                # Expose ONLY availability flags and default model names — never keys
                data = [asdict(p.descriptor) for p in providers.values()]
                self._send_json(200, {"providers": data})
                return

            if path == "/generative_ui":
                raw_cid = qs.get("claim_id", ["DER-52"])[0]
                claim_id = raw_cid.strip() or "DER-52"
                res = node_uc.execute(claim_id)
                if res.is_err():
                    self._send_api_error(res.error)
                    return
                node = res.value.node
                esc_id = html.escape(str(node.get("id", claim_id)))
                esc_title = html.escape(str(node.get("title", "")))
                esc_bucket = html.escape(str(node.get("bucket", "")))
                esc_gate = html.escape(str(node.get("gate_status", "")))
                esc_stmt = html.escape(str(node.get("statement", "")))
                raw_holds = node.get("holds_on")
                if raw_holds is None:
                    holds_items: list[str] = []
                elif isinstance(raw_holds, list):
                    holds_items = [str(t) for t in raw_holds]
                elif isinstance(raw_holds, str):
                    holds_items = [raw_holds] if raw_holds.strip() else []
                else:
                    holds_items = [str(raw_holds)]
                holds_spans = "".join(
                    f'<span style="border:1px solid #d6d3d1;border-radius:4px;padding:2px 6px;font-family:monospace;font-size:11px;">{html.escape(t)}</span>'
                    for t in holds_items
                ) or "<span>none</span>"
                widget_html = (
                    "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\">"
                    f"<title>{esc_id} · Terms Widget</title></head><body style=\"margin:0;padding:8px;font-family:system-ui,sans-serif;\">"
                    '<div class="max-h-[450px] max-w-2xl overflow-y-auto" '
                    'style="max-height:450px;max-width:42rem;overflow-y:auto;">'
                    f'<div style="display:flex;justify-content:space-between;align-items:center;border-bottom:1px solid #e7e5e4;padding-bottom:6px;margin-bottom:8px;">'
                    f'<strong style="font-family:monospace;">{esc_id}</strong>'
                    f'<span style="font-size:11px;font-family:monospace;">{esc_bucket} · {esc_gate}</span>'
                    "</div>"
                    f'<div style="font-weight:600;font-size:14px;margin-bottom:6px;">{esc_title}</div>'
                    f'<p style="font-size:12px;line-height:1.5;margin:0 0 8px 0;">{esc_stmt}</p>'
                    '<div style="display:flex;flex-wrap:wrap;gap:6px;align-items:center;font-size:11px;">'
                    '<span style="font-weight:600;text-transform:uppercase;">holds_on:</span>'
                    f"{holds_spans}"
                    "</div>"
                    "</div></body></html>"
                )
                self._send_html(200, widget_html)
                return

            if path == "/api/v2/graph/overview":
                limit_res = _parse_query_int(qs.get("limit", ["200"])[0], "limit")
                if limit_res.is_err():
                    self._send_api_error(limit_res.error)
                    return
                subject_f = qs.get("subject", [None])[0]
                bucket_f = qs.get("bucket", [None])[0]
                res = overview_uc.execute(limit=limit_res.value, subject_filter=subject_f, bucket_filter=bucket_f)
                if res.is_err():
                    self._send_api_error(res.error)
                else:
                    self._send_json(200, asdict(res.value))
                return

            if path == "/api/v2/gaps":
                limit_res = _parse_query_int(qs.get("limit", ["100"])[0], "limit")
                if limit_res.is_err():
                    self._send_api_error(limit_res.error)
                    return
                kind_f = qs.get("kind", [None])[0]
                subject_f = qs.get("subject", [None])[0]
                res = gaps_uc.execute(kind=kind_f, subject_filter=subject_f, limit=limit_res.value)
                if res.is_err():
                    self._send_api_error(res.error)
                else:
                    self._send_json(200, asdict(res.value))
                return

            if path.startswith("/api/v2/nodes/") and path.endswith("/chain"):
                raw_id = path[len("/api/v2/nodes/") : -len("/chain")]
                node_id = unquote(raw_id)
                inc_non_ded = qs.get("include_non_deductive", ["false"])[0].lower() in {"1", "true", "yes"}
                res = chain_uc.execute(node_id, include_non_deductive=inc_non_ded)
                if res.is_err():
                    self._send_api_error(res.error)
                else:
                    v = res.value
                    self._send_json(
                        200,
                        {
                            "snapshot_seq": v.snapshot_seq,
                            "node_id": v.node_id,
                            "include_non_deductive": v.include_non_deductive,
                            "prerequisiteChain": list(v.prerequisite_chain),
                            "requires": list(v.requires),
                            "enables": list(v.enables),
                            "edges": list(v.edges),
                            "motivates_bridges": list(v.motivates_bridges),
                        },
                    )
                return

            if path.startswith("/api/v2/nodes/"):
                node_id = unquote(path[len("/api/v2/nodes/") :])
                res = node_uc.execute(node_id)
                if res.is_err():
                    self._send_api_error(res.error)
                else:
                    self._send_json(200, asdict(res.value))
                return

            if path.startswith("/api/v2/packets/omissions/"):
                handle = unquote(path[len("/api/v2/packets/omissions/") :])
                expected_rev = qs.get("snapshot_revision", [None])[0]
                res = v2_read.fetch_omission_manifest(handle, expected_snapshot_revision=expected_rev)
                if res.is_err():
                    self._send_api_error(res.error)
                else:
                    self._send_json(
                        200,
                        {
                            "omission_manifest_handle": handle,
                            "snapshot_revision": expected_rev or v2_read.current_snapshot_version(),
                            "omitted_items": list(res.value),
                            "count": len(res.value),
                        },
                    )
                return

            if path.startswith("/api/v2/edges/"):
                edge_id = unquote(path[len("/api/v2/edges/") :])
                res = edge_uc.execute(edge_id)
                if res.is_err():
                    self._send_api_error(res.error)
                else:
                    self._send_json(200, asdict(res.value))
                return

            self._drain_unread_body(max_drain_bytes=65_536)
            self.close_connection = True
            self.send_response(404)
            self._send_cors()
            self.send_header("Connection", "close")
            self.send_header("Content-Length", "0")
            self.end_headers()
            self._shutdown_write_cleanly()

        def do_POST(self) -> None:  # noqa: N802
            parsed = urlparse(self.path)
            path = parsed.path

            if path == "/api/chat":
                body = self._read_json_body(max_bytes=131072)
                if body is not None:
                    self._stream_chat(chat_use_case, body)
                return

            if path == "/api/v2/chat":
                body = self._read_json_body(max_bytes=131072)
                if body is not None:
                    self._stream_chat(v2_chat_use_case, body)
                return

            if path == "/api/v2/search/hybrid":
                body = self._read_json_body()
                if body is None:
                    return
                snap_rev_raw = body.get("snapshot_revision")
                snap_rev: int | None = None
                if snap_rev_raw is not None:
                    snap_res = parse_strict_int(snap_rev_raw, "snapshot_revision")
                    if snap_res.is_err():
                        self._send_api_error(snap_res.error)
                        return
                    snap_rev = snap_res.value
                limit_raw = body["limit"] if "limit" in body else 20
                limit_res = parse_strict_int(limit_raw, "limit")
                if limit_res.is_err():
                    self._send_api_error(limit_res.error)
                    return
                subj_res = self._resolve_optional_str(body, "subject_filter", "subject")
                if subj_res.is_err():
                    self._send_api_error(subj_res.error)
                    return
                bkt_res = self._resolve_optional_str(body, "bucket_filter", "bucket")
                if bkt_res.is_err():
                    self._send_api_error(bkt_res.error)
                    return
                req = HybridSearchRequest(
                    query=str(body.get("query", "")),
                    snapshot_revision=snap_rev,
                    subject_filter=subj_res.value,
                    bucket_filter=bkt_res.value,
                    limit=limit_res.value,
                )
                res = search_uc.execute(req)
                if res.is_err():
                    self._send_api_error(res.error)
                else:
                    self._send_json(200, asdict(res.value))
                return

            if path == "/api/v2/packets/build":
                body = self._read_json_body()
                if body is None:
                    return
                snap_rev_raw = body.get("snapshot_revision")
                snap_rev = None
                if snap_rev_raw is not None:
                    snap_res = parse_strict_int(snap_rev_raw, "snapshot_revision")
                    if snap_res.is_err():
                        self._send_api_error(snap_res.error)
                        return
                    snap_rev = snap_res.value
                budget_raw = body["token_budget"] if "token_budget" in body else 3000
                budget_res = parse_strict_int(budget_raw, "token_budget")
                if budget_res.is_err():
                    self._send_api_error(budget_res.error)
                    return
                subj_res = self._resolve_optional_str(body, "subject_filter", "subject")
                if subj_res.is_err():
                    self._send_api_error(subj_res.error)
                    return
                req = ContextPacketRequest(
                    question=str(body.get("question", "")),
                    token_budget=budget_res.value,
                    snapshot_revision=snap_rev,
                    subject_filter=subj_res.value,
                )
                res = packet_uc.execute(req)
                if res.is_err():
                    self._send_api_error(res.error)
                else:
                    self._send_json(200, asdict(res.value), canonical=True)
                return

            if path == "/api/v2/proposals/node":
                body = self._read_json_body()
                if body is None:
                    return
                if "node" in body:
                    if not isinstance(body["node"], dict):
                        self._send_api_error(
                            ApiError(ApiErrorCode.VALIDATION_ERROR, "node must be a JSON object", 400)
                        )
                        return
                    node_obj = body["node"]
                else:
                    node_obj = body
                snap_res = self._resolve_proposal_or_lease_snapshot(body, required=True)
                if snap_res.is_err():
                    self._send_api_error(snap_res.error)
                    return
                req = ProposalNodeInput(
                    node=dict(node_obj),
                    snapshot_revision=snap_res.value,
                    actor_ref=str(body["actor_ref"]) if body.get("actor_ref") else None,
                    lease_token=str(body["lease_token"]) if body.get("lease_token") else None,
                )
                res = prop_node_uc.execute(req)
                if res.is_err():
                    self._send_api_error(res.error)
                else:
                    self._send_json(201, asdict(res.value))
                return

            if path == "/api/v2/proposals/edge":
                body = self._read_json_body()
                if body is None:
                    return
                if "edge" in body:
                    if not isinstance(body["edge"], dict):
                        self._send_api_error(
                            ApiError(ApiErrorCode.VALIDATION_ERROR, "edge must be a JSON object", 400)
                        )
                        return
                    edge_obj = body["edge"]
                else:
                    edge_obj = body
                snap_res = self._resolve_proposal_or_lease_snapshot(body, required=True)
                if snap_res.is_err():
                    self._send_api_error(snap_res.error)
                    return
                if "terms_docs" in body:
                    raw_docs = body["terms_docs"]
                    if not isinstance(raw_docs, list) or not all(isinstance(d, dict) for d in raw_docs):
                        self._send_api_error(
                            ApiError(ApiErrorCode.VALIDATION_ERROR, "terms_docs must be a list of JSON objects", 400)
                        )
                        return
                    terms_docs = tuple(dict(d) for d in raw_docs)
                else:
                    edge_docs_res = parse_optional_list(edge_obj.get("edge_terms_docs"), "edge.edge_terms_docs")
                    if edge_docs_res.is_err():
                        self._send_api_error(edge_docs_res.error)
                        return
                    raw_edge_docs = edge_docs_res.value or []
                    terms_docs = tuple(dict(d) for d in raw_edge_docs if isinstance(d, dict))
                req = ProposalEdgeInput(
                    edge=dict(edge_obj),
                    terms_docs=terms_docs,
                    snapshot_revision=snap_res.value,
                    actor_ref=str(body["actor_ref"]) if body.get("actor_ref") else None,
                    lease_token=str(body["lease_token"]) if body.get("lease_token") else None,
                )
                res = prop_edge_uc.execute(req)
                if res.is_err():
                    self._send_api_error(res.error)
                else:
                    self._send_json(201, asdict(res.value))
                return

            if path.startswith("/api/v2/proposals/") and path.endswith("/verify"):
                proposal_id = unquote(path[len("/api/v2/proposals/") : -len("/verify")])
                if not is_valid_proposal_id(proposal_id):
                    self._send_api_error(
                        ApiError(ApiErrorCode.VALIDATION_ERROR, f"Invalid proposal_id: {proposal_id!r}", 400)
                    )
                    return
                res = verify_uc.execute(proposal_id)
                if res.is_err():
                    self._send_api_error(res.error)
                else:
                    self._send_json(200, asdict(res.value))
                return

            if path == "/api/v2/leases/claim":
                body = self._read_json_body()
                if body is None:
                    return
                snap_res = self._resolve_proposal_or_lease_snapshot(body, required=False)
                if snap_res.is_err():
                    self._send_api_error(snap_res.error)
                    return
                ttl_raw = body["ttl_seconds"] if "ttl_seconds" in body else 300
                ttl_res = parse_strict_int(ttl_raw, "ttl_seconds")
                if ttl_res.is_err():
                    self._send_api_error(ttl_res.error)
                    return
                claim_res = self._resolve_alias_str(body, "claim_id", "target_id", required=True)
                if claim_res.is_err():
                    self._send_api_error(claim_res.error)
                    return
                holder_res = self._resolve_alias_str(body, "holder_id", "agent_id", required=True)
                if holder_res.is_err():
                    self._send_api_error(holder_res.error)
                    return
                queue_res = self._resolve_alias_str(
                    body, "queue_kind", "queue", required=False, default="curation"
                )
                if queue_res.is_err():
                    self._send_api_error(queue_res.error)
                    return
                req = LeaseClaimRequest(
                    claim_id=claim_res.value,
                    snapshot_revision=snap_res.value,
                    holder_id=holder_res.value,
                    queue_kind=queue_res.value or "curation",
                    ttl_seconds=ttl_res.value,
                )
                res = lease_uc.execute(req)
                if res.is_err():
                    self._send_api_error(res.error)
                else:
                    v = res.value
                    out = asdict(v)
                    out["target_id"] = v.claim_id
                    out["queue"] = v.queue_kind
                    out["agent_id"] = v.holder_id
                    out["lease_id"] = v.lease_token or f"lease-{v.claim_id}-{v.snapshot_revision}"
                    out["snapshot_seq"] = v.snapshot_revision
                    out["snapshot_revision"] = v2_read.current_snapshot_version()
                    self._send_json(200, out)
                return

            if path == "/api/v2/papers/compile":
                body = self._read_json_body()
                if body is None:
                    return
                dag_ids_res = parse_optional_list(body.get("dag_ids"), "dag_ids")
                if dag_ids_res.is_err():
                    self._send_api_error(dag_ids_res.error)
                    return
                raw_dag_ids = dag_ids_res.value or []
                if not all(isinstance(i, str) for i in raw_dag_ids):
                    self._send_api_error(
                        ApiError(ApiErrorCode.VALIDATION_ERROR, "dag_ids must be a list of strings", 400)
                    )
                    return
                out_dir_raw = ""
                if "out_dir" in body and body["out_dir"] is not None:
                    out_dir_res = parse_strict_str(body["out_dir"], "out_dir", allow_empty=True)
                    if out_dir_res.is_err():
                        self._send_api_error(out_dir_res.error)
                        return
                    out_dir_raw = out_dir_res.value
                paper_id_val: str | None = None
                if "paper_id" in body and body["paper_id"] is not None:
                    pid_res = parse_strict_str(body["paper_id"], "paper_id", allow_empty=True)
                    if pid_res.is_err():
                        self._send_api_error(pid_res.error)
                        return
                    paper_id_val = pid_res.value or None
                title_val: str | None = None
                if "title" in body and body["title"] is not None:
                    title_res = parse_strict_str(body["title"], "title", allow_empty=True)
                    if title_res.is_err():
                        self._send_api_error(title_res.error)
                        return
                    title_val = title_res.value or None
                allow_cond = body.get("allow_conditional", False)
                include_img = body.get("include_imagined", True)
                if type(allow_cond) is not bool or type(include_img) is not bool:
                    self._send_api_error(
                        ApiError(
                            ApiErrorCode.VALIDATION_ERROR,
                            "allow_conditional and include_imagined must be booleans",
                            400,
                        )
                    )
                    return
                req = PaperCompileRequest(
                    dag_ids=tuple(raw_dag_ids),
                    out_dir=out_dir_raw,
                    allow_conditional=allow_cond,
                    include_imagined=include_img,
                    paper_id=paper_id_val,
                    title=title_val,
                )
                res = compile_paper_uc.execute(req)
                if res.is_err():
                    self._send_api_error(res.error)
                else:
                    self._send_json(200, res.value)
                return

            if path == "/api/v2/ingest/source":
                body = self._read_json_body(max_bytes=4_194_304)
                if body is None:
                    return
                if "source_path" in body and body["source_path"] is not None:
                    self._send_api_error(
                        ApiError(
                            ApiErrorCode.VALIDATION_ERROR,
                            "source_path is not permitted over HTTP; supply content",
                            400,
                        )
                    )
                    return
                attach_raw = body.get("attach_to")
                if attach_raw is not None and not isinstance(attach_raw, str):
                    self._send_api_error(
                        ApiError(ApiErrorCode.VALIDATION_ERROR, "attach_to must be a string or null", 400)
                    )
                    return
                allow_unplaced_raw = body.get("allow_unplaced", False)
                if type(allow_unplaced_raw) is not bool:
                    self._send_api_error(
                        ApiError(ApiErrorCode.VALIDATION_ERROR, "allow_unplaced must be a boolean", 400)
                    )
                    return
                snap_raw = body.get("snapshot_revision")
                if snap_raw is not None and type(snap_raw) is not int and not isinstance(snap_raw, str):
                    self._send_api_error(
                        ApiError(ApiErrorCode.VALIDATION_ERROR, "snapshot_revision must be an int or string", 400)
                    )
                    return
                str_fields = (
                    "scheme",
                    "identifier",
                    "uri",
                    "media_type",
                    "filename",
                    "content",
                    "content_sha256",
                    "authority_effect",
                    "requested_bucket",
                    "bucket",
                    "requested_gate_status",
                    "gate_status",
                    "disclosure_terms",
                    "local_contribution_role",
                )
                for fname in str_fields:
                    if fname in body and body[fname] is not None and not isinstance(body[fname], str):
                        self._send_api_error(
                            ApiError(ApiErrorCode.VALIDATION_ERROR, f"{fname} must be a string", 400)
                        )
                        return

                rights_policy_val: dict[str, object] | None = None
                if "rights_policy" in body and body["rights_policy"] is not None:
                    if not isinstance(body["rights_policy"], dict):
                        self._send_api_error(
                            ApiError(ApiErrorCode.VALIDATION_ERROR, "rights_policy must be a JSON object", 400)
                        )
                        return
                    rights_policy_val = dict(body["rights_policy"])
                if "disclosure_terms" in body and body["disclosure_terms"] is not None:
                    dt_top = str(body["disclosure_terms"])
                    if rights_policy_val is None:
                        rights_policy_val = {"disclosure_terms": dt_top}
                    elif "disclosure_terms" in rights_policy_val and rights_policy_val["disclosure_terms"] is not None:
                        if str(rights_policy_val["disclosure_terms"]).upper() != dt_top.upper():
                            self._send_api_error(
                                ApiError(
                                    ApiErrorCode.VALIDATION_ERROR,
                                    "disclosure_terms conflicts with rights_policy.disclosure_terms",
                                    400,
                                )
                            )
                            return
                    else:
                        rights_policy_val["disclosure_terms"] = dt_top

                dict_fields = ("external_work", "external_edition", "external_result", "local_contribution")
                for dfname in dict_fields:
                    if dfname in body and body[dfname] is not None and not isinstance(body[dfname], dict):
                        self._send_api_error(
                            ApiError(ApiErrorCode.VALIDATION_ERROR, f"{dfname} must be a JSON object", 400)
                        )
                        return

                local_contrib_dict = body.get("local_contribution")
                contrib_role_val = body.get("local_contribution_role")
                if contrib_role_val is None and isinstance(local_contrib_dict, dict):
                    raw_role = local_contrib_dict.get("role") or local_contrib_dict.get("local_contribution_role")
                    if raw_role is not None and not isinstance(raw_role, str):
                        self._send_api_error(
                            ApiError(ApiErrorCode.VALIDATION_ERROR, "local_contribution.role must be a string", 400)
                        )
                        return
                    contrib_role_val = raw_role

                raw_contribs = body.get("local_contributors")
                if raw_contribs is None and isinstance(local_contrib_dict, dict):
                    raw_contribs = local_contrib_dict.get("contributors") or local_contrib_dict.get("local_contributors")
                local_contribs_tuple: tuple[str, ...] = ()
                if raw_contribs is not None:
                    if not isinstance(raw_contribs, list) or any(not isinstance(c, str) for c in raw_contribs):
                        self._send_api_error(
                            ApiError(ApiErrorCode.VALIDATION_ERROR, "local_contributors must be a list of strings", 400)
                        )
                        return
                    local_contribs_tuple = tuple(raw_contribs)

                authority_effect_val = body["authority_effect"] if "authority_effect" in body and body["authority_effect"] is not None else "None"
                req = IngestSourceRequest(
                    attach_to=attach_raw,
                    scheme=body.get("scheme"),
                    identifier=body.get("identifier"),
                    uri=body.get("uri"),
                    media_type=body.get("media_type"),
                    filename=body.get("filename"),
                    content=body.get("content"),
                    content_sha256=body.get("content_sha256"),
                    source_path=None,
                    snapshot_revision=snap_raw,
                    authority_effect=authority_effect_val,
                    requested_bucket=(
                        body["requested_bucket"]
                        if body.get("requested_bucket") is not None
                        else body.get("bucket")
                    ),
                    requested_gate_status=(
                        body["requested_gate_status"]
                        if body.get("requested_gate_status") is not None
                        else body.get("gate_status")
                    ),
                    allow_unplaced=allow_unplaced_raw,
                    rights_policy=rights_policy_val,
                    external_work=body.get("external_work"),
                    external_edition=body.get("external_edition"),
                    external_result=body.get("external_result"),
                    local_contribution_role=str(contrib_role_val or "cites"),
                    local_contributors=local_contribs_tuple,
                )
                res = ingest_source_uc.execute(req)
                if res.is_err():
                    self._send_api_error(res.error)
                else:
                    self._send_json(201, res.value)
                return

            self._drain_unread_body(max_drain_bytes=2_097_152)
            self.close_connection = True
            self.send_response(404)
            self._send_cors()
            self.send_header("Connection", "close")
            self.send_header("Content-Length", "0")
            self.end_headers()
            self._shutdown_write_cleanly()

    return ThreadingHTTPServer((host, port), Handler)


def main(argv: list[str] | None = None) -> int:
    repo_root = Path(__file__).resolve().parents[5]
    parser = argparse.ArgumentParser(description="Omega Codex Reader provider-agnostic SSE chat & v2 API")
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=8787)
    parser.add_argument(
        "--preview-dir",
        type=Path,
        default=repo_root / "omega_engine_applications/omega_codex_apps/codex_reader/web/public/preview",
    )
    parser.add_argument("--dotenv", type=Path, default=repo_root / ".env")
    parser.add_argument("--v2-root", type=Path, default=repo_root / "dag/v2")
    parser.add_argument("--repo-root", type=Path, default=None)
    args = parser.parse_args(argv)
    server = create_server(
        args.host,
        args.port,
        args.preview_dir,
        args.dotenv,
        v2_root=args.v2_root,
        repo_root=args.repo_root,
    )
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
