"""MCP stdio server exposing the read-only ``omega_library`` reader to agent hosts.

Register with a host that speaks the Model Context Protocol, for example::

    {
      "mcpServers": {
        "omega-library": {
          "command": "py",
          "args": ["-3.12", "-m", "omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_mcp"],
          "cwd": "<repository root>"
        }
      }
    }

The server reads ``LOCAL_POSTGRES_URI`` from the environment or from the first
``.env`` found by :func:`library_reader.resolve_uri`. It never writes to the
database: every session is ``default_transaction_read_only = on``.
"""

from __future__ import annotations

import os
from typing import Any

from mcp.server.fastmcp import FastMCP

from omega_engine_applications.omega_codex_apps.codex_search.pg_library import library_reader as lr

SERVER_INSTRUCTIONS = (
    "Read-only search over the omega_library research-paper corpus in local PostgreSQL "
    "(pgvector halfvec(384), BAAI/bge-small-en-v1.5). Start with library_packet for a "
    "token-budgeted set of passages with provenance; use library_read_span to read a cited "
    "span and its neighbours; use library_related to walk to nearby passages in other works. "
    "Results are candidate pointers (AuthorityEffect: None); a passage holds only on the terms "
    "stated in its own source."
)

mcp = FastMCP("omega-library", instructions=SERVER_INSTRUCTIONS)


def _refusal(exc: Exception) -> dict[str, Any]:
    return {"status": "REFUSED", "reason": str(exc)}


@mcp.tool()
def library_packet(
    query: str,
    token_budget: int = lr.DEFAULT_TOKEN_BUDGET,
    floors: list[str] | None = None,
    max_spans_per_book: int = 2,
) -> dict[str, Any]:
    """Token-budgeted passages for a question, ranked by hybrid (semantic + lexical) RRF.

    token_budget is measured on the serialized packet (max(words*1.35, utf8_bytes/4)),
    range 400-32000. floors restricts to library floor codes such as "02" or "04".
    """
    try:
        return lr.build_packet(
            query, token_budget=token_budget, floors=floors, max_spans_per_book=max_spans_per_book
        )
    except lr.LibraryReaderError as exc:
        return _refusal(exc)


@mcp.tool()
def library_search(query: str, limit: int = 8, floors: list[str] | None = None) -> dict[str, Any]:
    """Ranked cards (title, call number, span id, line range, lane scores) without passage text."""
    try:
        found = lr.search(query, limit=limit, candidate_pool=max(40, limit), floors=floors)
    except lr.LibraryReaderError as exc:
        return _refusal(exc)
    found["hits"] = [h.card() for h in found["hits"]]
    return found


@mcp.tool()
def library_read_span(span_id: str, neighbors: int = 0) -> dict[str, Any]:
    """Exact stored text of a span ("book:ordinal") plus up to 5 neighbouring spans each side."""
    try:
        return lr.read_span(span_id, neighbors=neighbors)
    except lr.LibraryReaderError as exc:
        return _refusal(exc)


@mcp.tool()
def library_related(span_id: str, limit: int = 8) -> dict[str, Any]:
    """Nearest spans in other works, by the stored vector of the given span."""
    try:
        return {"anchor": span_id, "related": lr.related_spans(span_id, limit=limit)}
    except lr.LibraryReaderError as exc:
        return _refusal(exc)


@mcp.tool()
def library_work(identifier: str) -> dict[str, Any]:
    """Catalog card by book number, LIB-000123, arXiv id, or library filename."""
    try:
        return lr.get_work(identifier)
    except lr.LibraryReaderError as exc:
        return _refusal(exc)


@mcp.tool()
def library_census() -> dict[str, Any]:
    """Row counts, relation sizes, HNSW presence, and floor list."""
    try:
        return lr.census()
    except lr.LibraryReaderError as exc:
        return _refusal(exc)


def main() -> None:
    # On Windows, loading numpy/onnxruntime DLLs for the first time while the stdio
    # transport's reader thread is blocked on stdin was observed to hang the server
    # (faulthandler dump inside numpy._core import). Load the embedder before serving.
    if os.environ.get("OMEGA_LIBRARY_MCP_LAZY", "").strip() != "1":
        lr.warm_embedder()
    mcp.run()


if __name__ == "__main__":
    main()
