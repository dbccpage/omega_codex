"""omega_library_v2 load, embed queue, and the read path for an agent.

The book number is the key. Text lives in text_body. A vector lives in
embedding and is never null. Unfinished texts are rows in embed_job.
"""

from __future__ import annotations

import hashlib
import os
import sys
import time
from pathlib import Path
from typing import Any, Iterable

import yaml
from dotenv import load_dotenv

from apps.codex_search.pg_library.ingest import (
    _format_halfvec,
    embed_texts_with_provider,
    normalize_pg_uri,
)
from apps.codex_search.pg_library.unified_search import PINNED_MODEL

ROOT = Path(__file__).resolve().parents[3]
SCHEMA_PATH = Path(__file__).with_name("omega_library_v2.sql")
DEFAULT_LIBRARY = Path(r"C:\Users\a343o\source\repos\math-omega-library")
MODEL_ID = 1
CHUNK_WORDS = 320
OVERLAP_WORDS = 24


def spans_for_text(
    text: str,
    *,
    chunk_words: int = CHUNK_WORDS,
    overlap_words: int = OVERLAP_WORDS,
) -> list[dict[str, Any]]:
    """Word windows with the line span of each window."""
    if chunk_words <= 0:
        raise ValueError("chunk_words must be positive")
    if overlap_words < 0 or overlap_words >= chunk_words:
        raise ValueError("overlap_words must satisfy 0 <= overlap_words < chunk_words")
    lines = text.splitlines()
    words: list[tuple[int, str]] = []
    for line_no, line in enumerate(lines, start=1):
        for tok in line.split():
            words.append((line_no, tok))
    if not words:
        return []
    out: list[dict[str, Any]] = []
    start = 0
    n_words = len(words)
    while start < n_words:
        end = min(n_words, start + chunk_words)
        window = words[start:end]
        body = " ".join(tok for _, tok in window)
        out.append(
            {
                "line_start": window[0][0],
                "line_end": window[-1][0],
                "body": body,
                "word_count": len(window),
            }
        )
        if end >= n_words:
            break
        start += max(1, (end - start) - overlap_words)
    return out


def _text(value: Any) -> str:
    return str(value or "").replace("\x00", "").strip()


def _code(value: Any) -> str:
    text = _text(value)
    if text.isdigit() and len(text) < 2:
        return text.zfill(2)
    return text


def _book(value: Any) -> int:
    return int(str(value).strip())


def _sha(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _connect(uri: str, *, autocommit: bool = False) -> Any:
    import psycopg

    conn = psycopg.connect(normalize_pg_uri(uri), autocommit=autocommit, connect_timeout=20)
    conn.execute("SET statement_timeout = '0'")
    return conn


def local_uri() -> str:
    load_dotenv(ROOT / ".env", override=False)
    raw = os.environ.get("LOCAL_POSTGRES_URI", "").strip()
    if not raw:
        raise RuntimeError("LOCAL_POSTGRES_URI is not set")
    return raw


def apply_schema(uri: str | None = None) -> None:
    sql = SCHEMA_PATH.read_text(encoding="utf-8")
    with _connect(uri or local_uri(), autocommit=True) as conn:
        conn.execute(sql)
    print("APPLIED omega_library_v2", flush=True)


def _cards(catalog: Path) -> list[dict[str, Any]]:
    payload = yaml.safe_load(catalog.read_text(encoding="utf-8"))
    cards = payload.get("cards") or []
    if not isinstance(cards, list):
        raise RuntimeError("catalog cards is not a list")
    return cards


def import_library(library: Path = DEFAULT_LIBRARY, uri: str | None = None) -> dict[str, int]:
    catalog = library / "_library_card_catalog.yaml"
    cards = _cards(catalog)
    stats = {
        "cards": len(cards),
        "works": 0,
        "missing": 0,
        "duplicate_book": 0,
        "spans": 0,
        "empty": 0,
    }
    seen: set[int] = set()
    with _connect(uri or local_uri()) as conn:
        for index, card in enumerate(cards, start=1):
            book = _book(card["book"])
            if book in seen:
                stats["duplicate_book"] += 1
                continue
            seen.add(book)
            filename = _text(card["filename"])
            path = library / filename
            if not path.is_file():
                stats["missing"] += 1
                continue
            raw = path.read_text(encoding="utf-8", errors="replace").replace("\x00", "")
            windows = spans_for_text(raw)
            if not windows:
                stats["empty"] += 1
            _insert_work(conn, card, book, filename, path.stat().st_size)
            _insert_names(conn, card, book, filename)
            _insert_windows(conn, book, windows)
            stats["works"] += 1
            stats["spans"] += len(windows)
            if index % 50 == 0:
                conn.commit()
                print(
                    f"[import] cards={index} works={stats['works']} spans={stats['spans']}",
                    flush=True,
                )
        conn.commit()
    print(f"IMPORTED {stats}", flush=True)
    return stats


def _insert_work(conn: Any, card: dict[str, Any], book: int, filename: str, byte_size: int) -> None:
    conn.execute(
        """
        INSERT INTO omega_library_v2.work (
            book, byte_sha, title, slug, kind,
            floor_code, floor_name, rack_code, rack_name, shelf_code, shelf_name,
            filename, copy_ord, byte_size
        ) VALUES (
            %s, %s, %s, %s, 'paper',
            %s, %s, %s, %s, %s, %s,
            %s, %s, %s
        )
        ON CONFLICT (book) DO NOTHING
        """,
        (
            book,
            _text(card.get("sha256")) or f"missing-{book}",
            _text(card.get("title")) or filename,
            _text(card.get("slug")),
            _code(card.get("floor")),
            _text(card.get("floor_name")),
            _code(card.get("rack")),
            _text(card.get("rack_name")),
            _code(card.get("shelf")),
            _text(card.get("shelf_name")),
            filename,
            int(card.get("copy") or 1),
            byte_size,
        ),
    )


def _insert_names(conn: Any, card: dict[str, Any], book: int, filename: str) -> None:
    names = [("lib", f"LIB-{book:06d}"), ("path", filename)]
    arxiv = card.get("arxiv_id")
    if arxiv:
        names.append(("arxiv", _text(arxiv)))
    with conn.cursor() as cur:
        cur.executemany(
            """
            INSERT INTO omega_library_v2.work_name (book, name_kind, name)
            VALUES (%s, %s, %s)
            ON CONFLICT DO NOTHING
            """,
            [(book, kind, name) for kind, name in names],
        )


def _insert_windows(conn: Any, book: int, windows: Iterable[dict[str, Any]]) -> None:
    bodies: list[tuple[str, str]] = []
    spans: list[tuple[Any, ...]] = []
    jobs: list[tuple[str]] = []
    for ordinal, window in enumerate(windows):
        digest = _sha(window["body"])
        bodies.append((digest, window["body"]))
        spans.append(
            (
                f"{book}:{ordinal}",
                book,
                ordinal,
                window["line_start"],
                window["line_end"],
                digest,
                window["word_count"],
            )
        )
        jobs.append((digest,))
    if not bodies:
        return
    with conn.cursor() as cur:
        cur.executemany(
            """
            INSERT INTO omega_library_v2.text_body (text_sha, body)
            VALUES (%s, %s)
            ON CONFLICT (text_sha) DO NOTHING
            """,
            bodies,
        )
        cur.executemany(
            """
            INSERT INTO omega_library_v2.span (
                span_id, book, ordinal, line_start, line_end, text_sha, word_count
            ) VALUES (%s, %s, %s, %s, %s, %s, %s)
            ON CONFLICT (span_id) DO NOTHING
            """,
            spans,
        )
        cur.executemany(
            """
            INSERT INTO omega_library_v2.embed_job (text_sha)
            SELECT %s
            WHERE NOT EXISTS (
                SELECT 1 FROM omega_library_v2.embedding e
                WHERE e.text_sha = %s AND e.model_id = 1
            )
            ON CONFLICT DO NOTHING
            """,
            [(digest, digest) for (digest,) in jobs],
        )


def build_gin(uri: str | None = None) -> None:
    with _connect(uri or local_uri(), autocommit=True) as conn:
        conn.execute("SET maintenance_work_mem = '1GB'")
        print("GIN start", flush=True)
        t0 = time.perf_counter()
        conn.execute(
            """
            CREATE INDEX IF NOT EXISTS text_body_fts
                ON omega_library_v2.text_body
                USING GIN (to_tsvector('english', body))
            """
        )
        print(f"GIN done sec={time.perf_counter() - t0:.1f}", flush=True)


def build_hnsw(uri: str | None = None) -> None:
    with _connect(uri or local_uri(), autocommit=True) as conn:
        conn.execute("SET maintenance_work_mem = '1GB'")
        print("HNSW start", flush=True)
        t0 = time.perf_counter()
        conn.execute(
            """
            CREATE INDEX IF NOT EXISTS embedding_hnsw
                ON omega_library_v2.embedding
                USING hnsw (vec halfvec_cosine_ops)
                WITH (m = 12, ef_construction = 64)
            """
        )
        print(f"HNSW done sec={time.perf_counter() - t0:.1f}", flush=True)


def _requeue_claims(conn: Any) -> None:
    conn.execute(
        """
        INSERT INTO omega_library_v2.embed_job (text_sha)
        SELECT text_sha FROM omega_library_v2.embed_claim
        ON CONFLICT DO NOTHING
        """
    )
    conn.execute("DELETE FROM omega_library_v2.embed_claim")
    conn.commit()


def embed_jobs(
    uri: str | None = None,
    *,
    provider: str = "fastembed-dml",
    batch_texts: int = 256,
    embed_batch: int = 64,
) -> int:
    """Pop embed_job, embed outside the write, insert vectors. Returns texts embedded."""
    done = 0
    cached = None
    t0 = time.perf_counter()
    with _connect(uri or local_uri()) as conn:
        _requeue_claims(conn)
        while True:
            grabbed = conn.execute(
                """
                WITH grabbed AS (
                    SELECT text_sha
                      FROM omega_library_v2.embed_job
                     LIMIT %s
                       FOR UPDATE SKIP LOCKED
                ),
                moved AS (
                    DELETE FROM omega_library_v2.embed_job j
                    USING grabbed g
                    WHERE j.text_sha = g.text_sha
                    RETURNING j.text_sha
                )
                INSERT INTO omega_library_v2.embed_claim (text_sha)
                SELECT text_sha FROM moved
                RETURNING text_sha
                """,
                (batch_texts,),
            ).fetchall()
            conn.commit()
            if not grabbed:
                break
            hashes = [row[0] for row in grabbed]
            bodies = dict(
                conn.execute(
                    "SELECT text_sha, body FROM omega_library_v2.text_body WHERE text_sha = ANY(%s)",
                    (hashes,),
                ).fetchall()
            )
            ordered = [h for h in hashes if h in bodies]
            texts = [bodies[h] for h in ordered]
            t_embed = time.perf_counter()
            vecs, cached = embed_texts_with_provider(
                texts,
                provider=provider,
                model_name=PINNED_MODEL,
                batch_size=embed_batch,
                input_type="passage",
                _cached_model=cached,
            )
            embed_s = time.perf_counter() - t_embed
            halfvecs = [_format_halfvec(v) for v in vecs]
            t_write = time.perf_counter()
            with conn.transaction():
                conn.execute(
                    """
                    INSERT INTO omega_library_v2.embedding (text_sha, model_id, vec)
                    SELECT h, %s, e::halfvec(384)
                      FROM unnest(%s::text[], %s::text[]) AS u(h, e)
                    ON CONFLICT (text_sha, model_id) DO NOTHING
                    """,
                    (MODEL_ID, ordered, halfvecs),
                )
                conn.execute(
                    "DELETE FROM omega_library_v2.embed_claim WHERE text_sha = ANY(%s)",
                    (ordered,),
                )
            write_s = time.perf_counter() - t_write
            done += len(ordered)
            elapsed = max(time.perf_counter() - t0, 1e-6)
            print(
                f"[embed v2] texts={done} rate={done / elapsed:.1f}/s "
                f"embed_s={embed_s:.1f} write_s={write_s:.1f}",
                flush=True,
            )
    return done


def census(uri: str | None = None) -> dict[str, int]:
    with _connect(uri or local_uri(), autocommit=True) as conn:
        row = conn.execute(
            """
            SELECT
                (SELECT count(*) FROM omega_library_v2.work),
                (SELECT count(*) FROM omega_library_v2.span),
                (SELECT count(*) FROM omega_library_v2.text_body),
                (SELECT count(*) FROM omega_library_v2.embedding),
                (SELECT count(*) FROM omega_library_v2.embed_job),
                (SELECT count(*) FROM omega_library_v2.embed_claim)
            """
        ).fetchone()
    keys = ("works", "spans", "texts", "embeddings", "jobs", "claims")
    return dict(zip(keys, (int(v) for v in row)))


def _rrf(ranks: dict[str, int], k: int = 60) -> dict[str, float]:
    return {key: 1.0 / (k + rank) for key, rank in ranks.items()}


def search(query: str, limit: int = 8, uri: str | None = None) -> list[dict[str, Any]]:
    """Fuse lexical rank with semantic rank when vectors exist. Cards have no body."""
    uri = uri or local_uri()
    with _connect(uri, autocommit=True) as conn:
        lexical = conn.execute(
            "SELECT book, title, span_id, line_start, line_end, filename, call_number, score "
            "FROM omega_library_v2.search_lexical(%s, %s)",
            (query, max(limit * 4, limit)),
        ).fetchall()
        indexed = conn.execute(
            """
            SELECT 1
              FROM pg_indexes
             WHERE schemaname = 'omega_library_v2'
               AND indexname = 'embedding_hnsw'
            """
        ).fetchone()
        semantic: list[Any] = []
        if indexed:
            vecs, _cached = embed_texts_with_provider(
                [query],
                provider="fastembed-cpu",
                model_name=PINNED_MODEL,
                batch_size=1,
                input_type="query",
            )
            semantic = conn.execute(
                "SELECT book, title, span_id, line_start, line_end, filename, call_number, distance "
                "FROM omega_library_v2.search_semantic(%s::halfvec(384), %s)",
                (_format_halfvec(vecs[0]), max(limit * 4, limit)),
            ).fetchall()
    scores: dict[str, float] = {}
    cards: dict[str, dict[str, Any]] = {}
    for rank, row in enumerate(lexical, start=1):
        scores[row[2]] = scores.get(row[2], 0.0) + _rrf({row[2]: rank})[row[2]]
        cards[row[2]] = _card(row, "lexical", row[7])
    for rank, row in enumerate(semantic, start=1):
        scores[row[2]] = scores.get(row[2], 0.0) + _rrf({row[2]: rank})[row[2]]
        cards.setdefault(row[2], _card(row, "semantic", row[7]))
    ordered = sorted(scores, key=lambda span_id: scores[span_id], reverse=True)[:limit]
    out = []
    for span_id in ordered:
        card = cards[span_id]
        card["rrf"] = round(scores[span_id], 6)
        out.append(card)
    return out


def _card(row: Any, lane: str, lane_score: Any) -> dict[str, Any]:
    return {
        "book": row[0],
        "title": row[1],
        "span_id": row[2],
        "line_start": row[3],
        "line_end": row[4],
        "filename": row[5],
        "call_number": row[6],
        "lane": lane,
        "lane_score": float(lane_score),
    }


def fetch_span(span_id: str, uri: str | None = None) -> dict[str, Any] | None:
    with _connect(uri or local_uri(), autocommit=True) as conn:
        row = conn.execute(
            "SELECT book, title, span_id, line_start, line_end, filename, body "
            "FROM omega_library_v2.fetch_span(%s)",
            (span_id,),
        ).fetchone()
    if row is None:
        return None
    return {
        "book": row[0],
        "title": row[1],
        "span_id": row[2],
        "line_start": row[3],
        "line_end": row[4],
        "filename": row[5],
        "body": row[6],
    }


def intersections(book: int, limit: int = 8, uri: str | None = None) -> list[dict[str, Any]]:
    """Other works whose spans sit nearest to spans of this book."""
    with _connect(uri or local_uri(), autocommit=True) as conn:
        anchors = conn.execute(
            """
            SELECT span_id
              FROM omega_library_v2.span
             WHERE book = %s
             ORDER BY ordinal
            """,
            (book,),
        ).fetchall()
        if not anchors:
            return []
        step = max(1, len(anchors) // 8)
        chosen = [anchors[i][0] for i in range(0, len(anchors), step)][:8]
        hits: dict[int, dict[str, Any]] = {}
        for span_id in chosen:
            rows = conn.execute(
                """
                SELECT book, title, span_id, line_start, line_end, filename, distance
                  FROM omega_library_v2.intersect_span(%s, %s)
                """,
                (span_id, 5),
            ).fetchall()
            for row in rows:
                slot = hits.setdefault(
                    row[0],
                    {
                        "book": row[0],
                        "title": row[1],
                        "filename": row[5],
                        "hits": 0,
                        "best_distance": row[6],
                        "spans": [],
                    },
                )
                slot["hits"] += 1
                slot["best_distance"] = min(slot["best_distance"], row[6])
                if len(slot["spans"]) < 3:
                    slot["spans"].append(
                        {
                            "from_span": span_id,
                            "span_id": row[2],
                            "line_start": row[3],
                            "line_end": row[4],
                            "distance": float(row[6]),
                        }
                    )
    ranked = sorted(hits.values(), key=lambda item: (-item["hits"], item["best_distance"]))
    return ranked[:limit]


def accept_neighbor(src_span: str, dst_span: str, uri: str | None = None) -> None:
    with _connect(uri or local_uri()) as conn:
        conn.execute(
            """
            INSERT INTO omega_library_v2.neighbor (src_span, dst_span, model_id)
            VALUES (%s, %s, %s)
            ON CONFLICT DO NOTHING
            """,
            (src_span, dst_span, MODEL_ID),
        )
        conn.commit()


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    cmd = args[0] if args else "census"
    if cmd == "apply":
        apply_schema()
    elif cmd == "import":
        import_library()
        build_gin()
    elif cmd == "embed":
        provider = args[1] if len(args) > 1 else "fastembed-dml"
        total = embed_jobs(provider=provider)
        print(f"EMBED_DONE {total}", flush=True)
        build_hnsw()
        print("CENSUS", census(), flush=True)
    elif cmd == "search":
        query = " ".join(args[1:]) or "hopf fibration"
        for card in search(query):
            print(card)
    elif cmd == "intersect":
        for row in intersections(int(args[1])):
            print(row)
    elif cmd == "census":
        print(census())
    else:
        raise SystemExit(f"unknown command {cmd}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
