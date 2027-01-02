"""Read-only, token-budgeted access to ``omega_library`` for language-model agents.

Every connection runs with ``default_transaction_read_only = on``; the reader
cannot insert, update, embed, or build indexes. Query vectors come from the
same pinned FastEmbed model that produced the stored ``halfvec(384)`` rows, and
the reader refuses to run semantic search if the catalog names another model.

Results are candidate pointers (``authority_effect: None``). A passage holds
only on the terms stated in its own source; read the cited span before citing it.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable, Sequence

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models.identifiers import (
    TOKEN_ESTIMATE_METHOD,
    estimate_tokens,
    packet_wire_size,
)

PINNED_MODEL = "BAAI/bge-small-en-v1.5"
MODEL_ID = 1
PACKET_SCHEMA = "omega_library_context_packet/v1"
DEFAULT_TOKEN_BUDGET = 3000
MIN_TOKEN_BUDGET = 400
MAX_TOKEN_BUDGET = 32000
MIN_EXCERPT_WORDS = 40
RRF_K = 60
MAX_LIMIT = 50
MAX_CANDIDATE_POOL = 400
PACKET_NOTE = (
    "Candidate pointers only (AuthorityEffect: None). Each passage holds only on "
    "the terms stated in its own source; read the span before citing it."
)

ROOT = Path(__file__).resolve().parents[4]


class LibraryReaderError(RuntimeError):
    """Typed refusal raised by the reader. The message names the failed check."""


# ---------------------------------------------------------------------------
# Connection
# ---------------------------------------------------------------------------


def _env_candidates(root: Path = ROOT) -> list[Path]:
    """``.env`` files to try: explicit override, this checkout, then the main checkout of a worktree."""
    out: list[Path] = []
    override = os.environ.get("OMEGA_CODEX_ENV", "").strip()
    if override:
        out.append(Path(override))
    out.append(root / ".env")
    git_file = root / ".git"
    if git_file.is_file():
        text = git_file.read_text(encoding="utf-8", errors="replace").strip()
        if text.startswith("gitdir:"):
            gitdir = Path(text.split(":", 1)[1].strip())
            parts = gitdir.parts
            if "worktrees" in parts:
                common = Path(*parts[: parts.index("worktrees")])
                out.append(common.parent / ".env")
    return out


def resolve_uri(explicit: str | None = None, *, root: Path = ROOT) -> str:
    """Connection string from an argument, the environment, or the first readable ``.env``."""
    if explicit and explicit.strip():
        return explicit.strip()
    from dotenv import load_dotenv

    for candidate in _env_candidates(root):
        if os.environ.get("LOCAL_POSTGRES_URI", "").strip():
            break
        if candidate.is_file():
            load_dotenv(candidate, override=False)
    uri = os.environ.get("LOCAL_POSTGRES_URI", "").strip() or os.environ.get("OMEGA_POSTGRES_URI", "").strip()
    if not uri:
        raise LibraryReaderError(
            "PostgreSQL URI not found: pass --postgres-uri or set LOCAL_POSTGRES_URI "
            "(or OMEGA_CODEX_ENV pointing at a .env file)"
        )
    return uri


def connect_read_only(uri: str | None = None) -> Any:
    """Autocommit connection whose every transaction is read-only."""
    import psycopg

    from omega_engine_applications.omega_codex_apps.codex_search.pg_library.ingest import normalize_pg_uri

    conn = psycopg.connect(normalize_pg_uri(resolve_uri(uri)), autocommit=True, connect_timeout=15)
    conn.execute("SET default_transaction_read_only = on")
    conn.execute("SET statement_timeout = '60s'")
    return conn


# ---------------------------------------------------------------------------
# Query embedding
# ---------------------------------------------------------------------------

_EMBEDDER: Any = None


def embed_query(text: str) -> list[float]:
    """384-d query vector from the pinned model, matching how the stored rows were embedded."""
    global _EMBEDDER
    from omega_engine_applications.omega_codex_apps.codex_search.pg_library.ingest import embed_texts_with_provider

    vecs, _EMBEDDER = embed_texts_with_provider(
        [text],
        provider="fastembed-cpu",
        model_name=PINNED_MODEL,
        batch_size=1,
        input_type="query",
        _cached_model=_EMBEDDER,
    )
    return vecs[0]


def warm_embedder() -> None:
    """Import psycopg, FastEmbed and ONNX Runtime and load the pinned model now rather than on the first query."""
    import psycopg  # noqa: F401

    embed_query("warm up")


def _check_model(conn: Any) -> None:
    row = conn.execute(
        "SELECT model_name, dim FROM omega_library.model WHERE model_id = %s", (MODEL_ID,)
    ).fetchone()
    if row is None:
        raise LibraryReaderError(f"omega_library.model has no row for model_id={MODEL_ID}")
    if row[0] != PINNED_MODEL or int(row[1]) != 384:
        raise LibraryReaderError(
            f"stored vectors use {row[0]!r} dim={row[1]}; this reader embeds queries with {PINNED_MODEL!r}"
        )


# ---------------------------------------------------------------------------
# Pure helpers (no database)
# ---------------------------------------------------------------------------


@dataclass
class Hit:
    span_id: str
    book: int
    title: str
    filename: str
    call_number: str
    line_start: int
    line_end: int
    lanes: dict[str, float] = field(default_factory=dict)
    rrf: float = 0.0

    @property
    def lib_id(self) -> str:
        return f"LIB-{self.book:06d}"

    def card(self) -> dict[str, Any]:
        return {
            "lib_id": self.lib_id,
            "book": self.book,
            "call_number": self.call_number,
            "title": self.title,
            "filename": self.filename,
            "span_id": self.span_id,
            "lines": [self.line_start, self.line_end],
            "lanes": {
                k: (int(v) if k.endswith("_rank") else round(v, 6)) for k, v in sorted(self.lanes.items())
            },
            "rrf": round(self.rrf, 6),
        }


def _clamp(value: int, low: int, high: int, name: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise LibraryReaderError(f"{name} must be an integer, got {type(value).__name__}")
    if value < low or value > high:
        raise LibraryReaderError(f"{name} must lie in [{low}, {high}], got {value}")
    return value


def _normalize_floors(floors: Iterable[str] | None) -> list[str] | None:
    if floors is None:
        return None
    out: list[str] = []
    for raw in floors:
        text = str(raw).strip()
        if not text:
            continue
        if not text.isdigit() or len(text) > 2:
            raise LibraryReaderError(f"floor codes are one or two digits, got {raw!r}")
        out.append(text.zfill(2))
    return sorted(set(out)) or None


def fuse_rrf(lanes: dict[str, Sequence[Hit]], *, k: int = RRF_K, limit: int) -> list[Hit]:
    """Reciprocal-rank fusion across lanes. Ties break on span_id for a stable order."""
    merged: dict[str, Hit] = {}
    for lane_name, hits in lanes.items():
        for rank, hit in enumerate(hits, start=1):
            slot = merged.get(hit.span_id)
            if slot is None:
                slot = Hit(
                    span_id=hit.span_id,
                    book=hit.book,
                    title=hit.title,
                    filename=hit.filename,
                    call_number=hit.call_number,
                    line_start=hit.line_start,
                    line_end=hit.line_end,
                )
                merged[hit.span_id] = slot
            slot.lanes.update(hit.lanes)
            slot.lanes[f"{lane_name}_rank"] = float(rank)
            slot.rrf += 1.0 / (k + rank)
    ordered = sorted(merged.values(), key=lambda h: (-h.rrf, h.span_id))
    return ordered[:limit]


def _truncate_words(text: str, n_words: int) -> str:
    words = text.split()
    if n_words >= len(words):
        return text
    return " ".join(words[:n_words]) + " …"


def assemble_packet(
    query: str,
    hits: Sequence[Hit],
    bodies: dict[str, str],
    *,
    token_budget: int = DEFAULT_TOKEN_BUDGET,
    max_spans_per_book: int = 2,
    extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Fill a JSON packet with ranked passages until the serialized size reaches ``token_budget``.

    The size is measured on the serialized packet with the atlas estimator
    (``max(words*1.35, utf8_bytes/4)``). A passage that does not fit whole is cut
    to the longest word prefix that fits, if at least ``MIN_EXCERPT_WORDS`` words
    remain; otherwise it is listed in ``omitted`` with the reason.
    """
    _clamp(token_budget, MIN_TOKEN_BUDGET, MAX_TOKEN_BUDGET, "token_budget")
    _clamp(max_spans_per_book, 1, 20, "max_spans_per_book")
    packet: dict[str, Any] = {
        "schema": PACKET_SCHEMA,
        "query": query,
        "model": PINNED_MODEL,
        "token_estimate_method": TOKEN_ESTIMATE_METHOD,
        "token_budget": token_budget,
        "estimated_tokens_used": 0,
        "authority_effect": "None",
        "note": PACKET_NOTE,
    }
    if extra:
        packet.update(extra)
    packet["passages"] = []
    packet["omitted"] = []
    packet["omitted_count"] = 0
    per_book: dict[int, int] = {}

    def fits() -> bool:
        packet["omitted_count"] = max(packet["omitted_count"], len(packet["omitted"]))
        return packet_wire_size(packet) <= token_budget

    if not fits():
        raise LibraryReaderError(f"token_budget={token_budget} is smaller than the empty packet header")

    for rank, hit in enumerate(hits, start=1):
        body = bodies.get(hit.span_id)
        if body is None:
            packet["omitted"].append({"span_id": hit.span_id, "reason": "body_missing"})
            continue
        if per_book.get(hit.book, 0) >= max_spans_per_book:
            packet["omitted"].append({"span_id": hit.span_id, "reason": "per_book_cap"})
            continue
        passage = hit.card()
        passage["rank"] = rank
        passage["truncated"] = False
        passage["text"] = body
        packet["passages"].append(passage)
        if fits():
            per_book[hit.book] = per_book.get(hit.book, 0) + 1
            continue
        words = body.split()
        lo, hi, best = MIN_EXCERPT_WORDS, len(words) - 1, 0
        while lo <= hi:
            mid = (lo + hi) // 2
            passage["text"] = _truncate_words(body, mid)
            passage["truncated"] = True
            if fits():
                best, lo = mid, mid + 1
            else:
                hi = mid - 1
        if best:
            passage["text"] = _truncate_words(body, best)
            passage["truncated"] = True
            per_book[hit.book] = per_book.get(hit.book, 0) + 1
        else:
            packet["passages"].pop()
            packet["omitted"].append({"span_id": hit.span_id, "reason": "budget"})
    # Omission records count against the budget too; drop named records (keep the count) if they overflow.
    packet["omitted_count"] = len(packet["omitted"])
    while packet["omitted"] and not fits():
        packet["omitted"].pop()
    # The count's digits can still tip the size over; give back the lowest-ranked passage if so.
    while packet["passages"] and not fits():
        dropped = packet["passages"].pop()
        packet["omitted_count"] += 1
        per_book[dropped["book"]] -= 1
    packet["estimated_tokens_used"] = packet_wire_size(packet)
    if packet["estimated_tokens_used"] > token_budget:
        raise LibraryReaderError("packet exceeded its token budget after assembly")
    return packet


# ---------------------------------------------------------------------------
# Database reads
# ---------------------------------------------------------------------------


def _row_hit(row: Sequence[Any], lane_key: str) -> Hit:
    return Hit(
        book=int(row[0]),
        title=str(row[1]),
        span_id=str(row[2]),
        line_start=int(row[3]),
        line_end=int(row[4]),
        filename=str(row[5]),
        call_number=str(row[6]),
        lanes={lane_key: float(row[7])},
    )


def semantic_hits(
    conn: Any, qvec: Sequence[float], *, pool: int, floors: list[str] | None = None
) -> list[Hit]:
    from omega_engine_applications.omega_codex_apps.codex_search.pg_library.ingest import _format_halfvec

    _check_model(conn)
    qlit = _format_halfvec(list(qvec))
    ef = min(1000, max(100, pool * 2))
    with conn.transaction():
        conn.execute(f"SET LOCAL hnsw.ef_search = {int(ef)}")
        if floors is None:
            rows = conn.execute(
                "SELECT book, title, span_id, line_start, line_end, filename, call_number, distance "
                "FROM omega_library.search_semantic(%s::halfvec(384), %s)",
                (qlit, pool),
            ).fetchall()
        else:
            conn.execute("SET LOCAL hnsw.iterative_scan = relaxed_order")
            rows = conn.execute(
                """
                SELECT * FROM (
                    SELECT w.book, w.title, s.span_id, s.line_start, s.line_end, w.filename,
                           w.floor_code || '.' || w.rack_code || '.' || w.shelf_code || '.'
                               || to_char(w.book, 'FM000000') AS call_number,
                           (e.vec <=> %s::halfvec(384))::real AS distance
                      FROM omega_library.embedding e
                      JOIN omega_library.span s ON s.text_sha = e.text_sha
                      JOIN omega_library.work w ON w.book = s.book
                     WHERE e.model_id = %s AND w.floor_code = ANY(%s)
                     ORDER BY e.vec <=> %s::halfvec(384)
                     LIMIT %s
                ) ranked
                ORDER BY distance, span_id
                """,
                (qlit, MODEL_ID, floors, qlit, pool),
            ).fetchall()
    return [_row_hit(r, "semantic_distance") for r in rows]


def lexical_hits(conn: Any, query: str, *, pool: int, floors: list[str] | None = None) -> list[Hit]:
    """``plainto_tsquery`` lane: every non-stopword must occur in the span. Often empty for long questions."""
    rows = conn.execute(
        "SELECT book, title, span_id, line_start, line_end, filename, call_number, score "
        "FROM omega_library.search_lexical(%s, %s)",
        (query, pool if floors is None else pool * 4),
    ).fetchall()
    hits = [_row_hit(r, "lexical_score") for r in rows]
    if floors is not None:
        hits = [h for h in hits if h.call_number.split(".", 1)[0] in floors][:pool]
    return hits


def search(
    query: str,
    *,
    limit: int = 8,
    candidate_pool: int = 40,
    floors: Iterable[str] | None = None,
    lexical: bool = True,
    semantic: bool = True,
    uri: str | None = None,
    conn: Any = None,
) -> dict[str, Any]:
    """Hybrid search returning cards without bodies."""
    if not query or not query.strip():
        raise LibraryReaderError("query must be non-empty")
    if not (lexical or semantic):
        raise LibraryReaderError("at least one of lexical or semantic must be enabled")
    _clamp(limit, 1, MAX_LIMIT, "limit")
    _clamp(candidate_pool, limit, MAX_CANDIDATE_POOL, "candidate_pool")
    floor_list = _normalize_floors(floors)
    timings: dict[str, float] = {}
    own = conn is None
    if own:
        conn = connect_read_only(uri)
    try:
        lanes: dict[str, list[Hit]] = {}
        if semantic:
            t0 = time.perf_counter()
            qvec = embed_query(query)
            timings["embed_s"] = round(time.perf_counter() - t0, 4)
            t0 = time.perf_counter()
            lanes["semantic"] = semantic_hits(conn, qvec, pool=candidate_pool, floors=floor_list)
            timings["semantic_s"] = round(time.perf_counter() - t0, 4)
        if lexical:
            t0 = time.perf_counter()
            lanes["lexical"] = lexical_hits(conn, query, pool=candidate_pool, floors=floor_list)
            timings["lexical_s"] = round(time.perf_counter() - t0, 4)
    finally:
        if own:
            conn.close()
    fused = fuse_rrf(lanes, limit=limit)
    return {
        "query": query,
        "floors": floor_list,
        "lane_counts": {name: len(hits) for name, hits in lanes.items()},
        "timings": timings,
        "hits": fused,
    }


def fetch_bodies(conn: Any, span_ids: Sequence[str]) -> dict[str, str]:
    if not span_ids:
        return {}
    rows = conn.execute(
        """
        SELECT s.span_id, b.body
          FROM omega_library.span s
          JOIN omega_library.text_body b ON b.text_sha = s.text_sha
         WHERE s.span_id = ANY(%s)
        """,
        (list(span_ids),),
    ).fetchall()
    return {str(r[0]): str(r[1]) for r in rows}


def build_packet(
    query: str,
    *,
    token_budget: int = DEFAULT_TOKEN_BUDGET,
    limit: int = 12,
    candidate_pool: int = 40,
    floors: Iterable[str] | None = None,
    max_spans_per_book: int = 2,
    uri: str | None = None,
) -> dict[str, Any]:
    """Search, then fill a token-budgeted packet with the ranked passages and their provenance."""
    _clamp(token_budget, MIN_TOKEN_BUDGET, MAX_TOKEN_BUDGET, "token_budget")
    with connect_read_only(uri) as conn:
        found = search(
            query, limit=limit, candidate_pool=candidate_pool, floors=floors, conn=conn
        )
        bodies = fetch_bodies(conn, [h.span_id for h in found["hits"]])
    return assemble_packet(
        query,
        found["hits"],
        bodies,
        token_budget=token_budget,
        max_spans_per_book=max_spans_per_book,
        extra={"floors": found["floors"], "lane_counts": found["lane_counts"]},
    )


def read_span(span_id: str, *, neighbors: int = 0, uri: str | None = None) -> dict[str, Any]:
    """Exact stored text of one span, optionally with ``neighbors`` spans on each side in the same work."""
    _clamp(neighbors, 0, 5, "neighbors")
    with connect_read_only(uri) as conn:
        origin = conn.execute(
            "SELECT book, ordinal FROM omega_library.span WHERE span_id = %s", (span_id,)
        ).fetchone()
        if origin is None:
            raise LibraryReaderError(f"span_id {span_id!r} not found")
        book, ordinal = int(origin[0]), int(origin[1])
        rows = conn.execute(
            """
            SELECT s.span_id, s.ordinal, s.line_start, s.line_end, b.body
              FROM omega_library.span s
              JOIN omega_library.text_body b ON b.text_sha = s.text_sha
             WHERE s.book = %s AND s.ordinal BETWEEN %s AND %s
             ORDER BY s.ordinal
            """,
            (book, ordinal - neighbors, ordinal + neighbors),
        ).fetchall()
        work = _work_card(conn, book)
    spans = [
        {"span_id": r[0], "ordinal": r[1], "lines": [r[2], r[3]], "text": r[4]} for r in rows
    ]
    out = {"work": work, "anchor": span_id, "spans": spans, "authority_effect": "None"}
    out["estimated_tokens"] = estimate_tokens(json.dumps(out, ensure_ascii=False))
    return out


def related_spans(span_id: str, *, limit: int = 8, uri: str | None = None) -> list[dict[str, Any]]:
    """Nearest spans in other works to this span's stored vector (no query embedding needed)."""
    _clamp(limit, 1, MAX_LIMIT, "limit")
    with connect_read_only(uri) as conn:
        _check_model(conn)
        with conn.transaction():
            conn.execute("SET LOCAL hnsw.ef_search = 200")
            rows = conn.execute(
                "SELECT book, title, span_id, line_start, line_end, filename, distance "
                "FROM omega_library.intersect_span(%s, %s)",
                (span_id, limit),
            ).fetchall()
    return [
        {
            "lib_id": f"LIB-{int(r[0]):06d}",
            "book": int(r[0]),
            "title": r[1],
            "span_id": r[2],
            "lines": [r[3], r[4]],
            "filename": r[5],
            "distance": round(float(r[6]), 6),
        }
        for r in rows
    ]


def _work_card(conn: Any, book: int) -> dict[str, Any]:
    row = conn.execute(
        """
        SELECT w.book, w.title, w.filename, w.kind, w.floor_code, w.floor_name,
               w.rack_code, w.rack_name, w.shelf_code, w.shelf_name, w.byte_size,
               (SELECT count(*) FROM omega_library.span s WHERE s.book = w.book),
               (SELECT coalesce(sum(s.word_count), 0) FROM omega_library.span s WHERE s.book = w.book)
          FROM omega_library.work w
         WHERE w.book = %s
        """,
        (book,),
    ).fetchone()
    if row is None:
        raise LibraryReaderError(f"book {book} not found")
    names = conn.execute(
        "SELECT name_kind, name FROM omega_library.work_name WHERE book = %s ORDER BY name_kind", (book,)
    ).fetchall()
    return {
        "lib_id": f"LIB-{int(row[0]):06d}",
        "book": int(row[0]),
        "title": row[1],
        "filename": row[2],
        "kind": row[3],
        "call_number": f"{row[4]}.{row[6]}.{row[8]}.{int(row[0]):06d}",
        "floor": [row[4], row[5]],
        "rack": [row[6], row[7]],
        "shelf": [row[8], row[9]],
        "byte_size": int(row[10]),
        "span_count": int(row[11]),
        "span_word_total": int(row[12]),
        "names": {k: v for k, v in names},
    }


def get_work(identifier: str, *, uri: str | None = None) -> dict[str, Any]:
    """Catalog card by book number, ``LIB-000123``, arXiv id, or library filename."""
    text = str(identifier).strip()
    if not text:
        raise LibraryReaderError("identifier must be non-empty")
    with connect_read_only(uri) as conn:
        book: int | None = None
        upper = text.upper()
        if text.isdigit():
            book = int(text)
        elif upper.startswith("LIB-") and upper[4:].isdigit():
            book = int(upper[4:])
        else:
            row = conn.execute(
                "SELECT book FROM omega_library.work_name WHERE name = %s ORDER BY name_kind LIMIT 1",
                (text,),
            ).fetchone()
            if row is None:
                raise LibraryReaderError(f"no work named {text!r}")
            book = int(row[0])
        return _work_card(conn, book)


def census(*, uri: str | None = None) -> dict[str, Any]:
    with connect_read_only(uri) as conn:
        row = conn.execute(
            """
            SELECT
                (SELECT count(*) FROM omega_library.work),
                (SELECT count(*) FROM omega_library.span),
                (SELECT count(*) FROM omega_library.text_body),
                (SELECT count(*) FROM omega_library.embedding WHERE model_id = %s),
                (SELECT count(*) FROM omega_library.embed_job),
                pg_total_relation_size('omega_library.embedding'),
                pg_total_relation_size('omega_library.text_body'),
                pg_total_relation_size('omega_library.span'),
                EXISTS (SELECT 1 FROM pg_indexes WHERE schemaname = 'omega_library'
                        AND indexname = 'embedding_hnsw')
            """,
            (MODEL_ID,),
        ).fetchone()
        floors = conn.execute(
            "SELECT floor_code, floor_name, count(*) FROM omega_library.work GROUP BY 1, 2 ORDER BY 1"
        ).fetchall()
    return {
        "works": int(row[0]),
        "spans": int(row[1]),
        "texts": int(row[2]),
        "embeddings": int(row[3]),
        "embed_jobs_pending": int(row[4]),
        "bytes": {"embedding": int(row[5]), "text_body": int(row[6]), "span": int(row[7])},
        "hnsw_index": bool(row[8]),
        "model": PINNED_MODEL,
        "floors": [{"floor": f, "name": n, "works": int(c)} for f, n, c in floors],
    }


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def _jsonable(value: Any) -> Any:
    if isinstance(value, Hit):
        return value.card()
    if isinstance(value, dict):
        return {k: _jsonable(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [_jsonable(v) for v in value]
    return value


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="python -m omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_reader",
        description="Read-only, token-budgeted omega_library search for agents",
    )
    parser.add_argument("--postgres-uri", default=None)
    sub = parser.add_subparsers(dest="cmd", required=True)

    p = sub.add_parser("packet", help="Token-budgeted passage packet for a question")
    p.add_argument("query")
    p.add_argument("--token-budget", type=int, default=DEFAULT_TOKEN_BUDGET)
    p.add_argument("--limit", type=int, default=12)
    p.add_argument("--candidate-pool", type=int, default=40)
    p.add_argument("--floor", action="append", default=None, help="Restrict to a floor code (repeatable)")
    p.add_argument("--max-spans-per-book", type=int, default=2)

    s = sub.add_parser("search", help="Ranked cards without text")
    s.add_argument("query")
    s.add_argument("--limit", type=int, default=8)
    s.add_argument("--candidate-pool", type=int, default=40)
    s.add_argument("--floor", action="append", default=None)
    s.add_argument("--lexical-only", action="store_true")
    s.add_argument("--semantic-only", action="store_true")

    r = sub.add_parser("read", help="Exact text of a span")
    r.add_argument("span_id")
    r.add_argument("--neighbors", type=int, default=0)

    rel = sub.add_parser("related", help="Nearest spans in other works")
    rel.add_argument("span_id")
    rel.add_argument("--limit", type=int, default=8)

    w = sub.add_parser("work", help="Catalog card by book, LIB id, arXiv id, or filename")
    w.add_argument("identifier")

    sub.add_parser("census", help="Row counts, sizes, and floors")
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    uri = args.postgres_uri
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    try:
        if args.cmd == "packet":
            out: Any = build_packet(
                args.query,
                token_budget=args.token_budget,
                limit=args.limit,
                candidate_pool=args.candidate_pool,
                floors=args.floor,
                max_spans_per_book=args.max_spans_per_book,
                uri=uri,
            )
        elif args.cmd == "search":
            out = search(
                args.query,
                limit=args.limit,
                candidate_pool=args.candidate_pool,
                floors=args.floor,
                lexical=not args.semantic_only,
                semantic=not args.lexical_only,
                uri=uri,
            )
        elif args.cmd == "read":
            out = read_span(args.span_id, neighbors=args.neighbors, uri=uri)
        elif args.cmd == "related":
            out = {"anchor": args.span_id, "related": related_spans(args.span_id, limit=args.limit, uri=uri)}
        elif args.cmd == "work":
            out = get_work(args.identifier, uri=uri)
        else:
            out = census(uri=uri)
    except LibraryReaderError as exc:
        print(json.dumps({"status": "REFUSED", "reason": str(exc)}, ensure_ascii=False))
        return 2
    print(json.dumps(_jsonable(out), indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
