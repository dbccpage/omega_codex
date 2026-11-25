"""PostgreSQL 19 Pattern-2 literature ingest, GPU embedding backfill, and search helpers."""

from __future__ import annotations

import hashlib
import math
import re
import sys
import time
import urllib.parse
from pathlib import Path
from typing import Any

DEFAULT_SCHEMA_PATH = Path(__file__).resolve().parent / "postgres_literature_schema.sql"
SUPPORTED_EXTS = frozenset({".md", ".txt", ".pdf"})
_B64_IMAGE_RE = re.compile(r"data:image/[a-zA-Z0-9.+-]+;base64,[A-Za-z0-9+/=\r\n]+")
_HEADING_RE = re.compile(r"^#\s+(.+)$", re.MULTILINE)


def normalize_pg_uri(raw: str) -> str:
    """Percent-encode unescaped password/user characters in postgresql:// URIs safely."""
    text = raw.strip()
    if "://" not in text:
        return text
    scheme, rest = text.split("://", 1)
    if "@" not in rest:
        return text
    userinfo, hostpart = rest.rsplit("@", 1)
    if ":" in userinfo:
        user, pwd = userinfo.split(":", 1)
        if "%" not in pwd or any(ch in pwd for ch in "?/#@: "):
            pwd = urllib.parse.quote(urllib.parse.unquote(pwd), safe="")
        user = urllib.parse.quote(urllib.parse.unquote(user), safe="")
        userinfo = f"{user}:{pwd}"
    return f"{scheme}://{userinfo}@{hostpart}"


def classify_source_bytes(ext: str, raw: bytes) -> tuple[str, str | None]:
    """Classify raw file bytes into indexed vs quarantined statuses before parsing."""
    if not raw.strip():
        return "quarantined_empty", "Empty file (0 non-whitespace bytes)"
    ext_low = ext.lower()
    if ext_low == ".pdf":
        if not raw[:16].startswith(b"%PDF-"):
            return "quarantined_invalid_pdf", "Missing %PDF- header"
        return "indexed", None
    if ext_low in {".md", ".txt"}:
        head = raw[:512].lstrip().lower()
        if head.startswith((b"<!doctype html", b"<html")) or b"accounts.google.com/v3/signin" in head:
            return "quarantined_html_signin", "HTML/Google sign-in error page saved with text extension"
        return "indexed", None
    return "quarantined_empty", f"Unsupported extension: {ext_low}"


def extract_clean_text(path: Path, ext: str, raw: bytes) -> str:
    """Extract UTF-8 text from Markdown/TXT or PDF while stripping NUL bytes and base64 blobs."""
    ext_low = ext.lower()
    if ext_low == ".pdf":
        pages_text: list[str] = []
        try:
            try:
                import pymupdf as fitz_mod
            except ImportError:
                import fitz as fitz_mod

            doc = fitz_mod.open(stream=raw, filetype="pdf")
            try:
                for page in doc:
                    txt = page.get_text("text") or ""
                    if txt:
                        pages_text.append(txt)
            finally:
                doc.close()
        except ImportError:
            from pypdf import PdfReader

            reader = PdfReader(str(path))
            for page in reader.pages:
                txt = page.extract_text() or ""
                if txt:
                    pages_text.append(txt)
        cleaned = "\n\n".join(pages_text)
    else:
        cleaned = raw.decode("utf-8", errors="replace")
        cleaned = _B64_IMAGE_RE.sub("embedded-image-omitted", cleaned)
    return cleaned.replace("\x00", "")


def _infer_title(path: Path, ext: str, text: str) -> str:
    if ext.lower() in {".md", ".txt"}:
        m = _HEADING_RE.search(text[:2500])
        if m:
            candidate = m.group(1).strip()
            if candidate:
                return candidate[:240]
    for line in text[:1500].splitlines():
        stripped = line.strip()
        if len(stripped) >= 4 and not stripped.startswith("---"):
            return stripped[:240]
    return path.stem[:240]


def chunk_text_words(text: str, chunk_words: int = 320, overlap_words: int = 24) -> list[str]:
    """Split text into deterministic overlapping word windows suitable for 384-d embeddings."""
    if chunk_words <= 0:
        raise ValueError("chunk_words must be positive")
    if overlap_words < 0 or overlap_words >= chunk_words:
        raise ValueError("overlap_words must satisfy 0 <= overlap_words < chunk_words")
    words = text.split()
    if not words:
        return []
    step = chunk_words - overlap_words
    out: list[str] = []
    for start in range(0, len(words), step):
        window = words[start : start + chunk_words]
        if not window:
            break
        out.append(" ".join(window))
        if start + chunk_words >= len(words):
            break
    return out


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def _format_halfvec(vec: list[float]) -> str:
    if len(vec) != 384:
        raise ValueError(f"Expected 384-d vector, got {len(vec)}")
    if not all(math.isfinite(x) for x in vec):
        raise ValueError("Vector contains non-finite float value")
    return "[" + ",".join(f"{x:.7g}" for x in vec) + "]"


def _connect(uri: str, autocommit: bool = False) -> Any:
    import psycopg

    return psycopg.connect(normalize_pg_uri(uri), autocommit=autocommit, connect_timeout=20)


def apply_library_schema(uri: str, schema_path: Path | None = None) -> None:
    """Create the `omega_library` schema, tables, GIN/btree indexes, and search function."""
    sql_path = Path(schema_path).resolve() if schema_path else DEFAULT_SCHEMA_PATH
    sql_text = sql_path.read_text(encoding="utf-8")
    with _connect(uri, autocommit=True) as conn:
        conn.execute("SET statement_timeout = '0'")
        conn.execute(sql_text)


def build_binary_hnsw_index(
    uri: str,
    *,
    maintenance_work_mem: str = "64MB",
    m: int = 12,
    ef_construction: int = 64,
) -> dict[str, Any]:
    """Create the Pattern-2 binary_quantize HNSW expression index on embedded chunks."""
    if m < 4 or m > 64:
        raise ValueError("m must be between 4 and 64")
    if ef_construction < 8 or ef_construction > 512:
        raise ValueError("ef_construction must be between 8 and 512")
    t0 = time.perf_counter()
    with _connect(uri, autocommit=False) as conn:
        with conn.transaction():
            conn.execute("SET LOCAL statement_timeout = '0'")
            conn.execute("SELECT set_config('maintenance_work_mem', %s, true)", (maintenance_work_mem,))
            conn.execute(
                f"""
                CREATE INDEX IF NOT EXISTS idx_lib_chunks_bq_hnsw
                    ON omega_library.chunks
                    USING hnsw ((binary_quantize(embedding)::bit(384)) bit_hamming_ops)
                    WITH (m = {int(m)}, ef_construction = {int(ef_construction)})
                 WHERE embedding IS NOT NULL
                """
            )
        idx_bytes = int(
            conn.execute(
                "SELECT COALESCE(pg_relation_size('omega_library.idx_lib_chunks_bq_hnsw'), 0)"
            ).fetchone()[0]
        )
    return {
        "index": "omega_library.idx_lib_chunks_bq_hnsw",
        "elapsed_sec": round(time.perf_counter() - t0, 2),
        "index_bytes": idx_bytes,
        "index_mb": round(idx_bytes / (1024 * 1024), 2),
    }


def _flush_ingest_batch(
    conn: Any,
    doc_rows: list[tuple[Any, ...]],
    chunk_rows: list[tuple[Any, ...]],
) -> None:
    if not doc_rows and not chunk_rows:
        return
    with conn.transaction():
        conn.execute("SET LOCAL statement_timeout = '0'")
        with conn.cursor() as cur:
            if doc_rows:
                cur.executemany(
                    """
                    INSERT INTO omega_library.documents (
                        doc_sha256, corpus, section, source_dir, rel_path, orig_ext, title,
                        byte_size, word_count, chunk_count, status, quarantine_reason
                    ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
                    ON CONFLICT (doc_sha256) DO NOTHING
                    """,
                    doc_rows,
                )
            if chunk_rows:
                for start in range(0, len(chunk_rows), 500):
                    cur.executemany(
                        """
                        INSERT INTO omega_library.chunks (
                            chunk_id, doc_sha256, corpus, section, chunk_ordinal, total_chunks,
                            word_count, embedding_text_sha256, text
                        ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s)
                        ON CONFLICT (chunk_id) DO NOTHING
                        """,
                        chunk_rows[start : start + 500],
                    )


def ingest_directory(
    uri: str,
    root_dir: Path,
    *,
    corpus: str = "literature",
    section: str | None = None,
    chunk_words: int = 320,
    overlap_words: int = 24,
    commit_every_docs: int = 100,
    max_files: int | None = None,
    apply_schema_first: bool = True,
) -> dict[str, Any]:
    """Scan `root_dir`, quarantine HTML/corrupt files, chunk valid docs, and insert into PostgreSQL."""
    root = Path(root_dir).resolve()
    if not root.is_dir():
        raise FileNotFoundError(f"Directory not found: {root}")
    sec_name = (section or root.name).strip()

    if apply_schema_first:
        apply_library_schema(uri)

    t0 = time.perf_counter()
    with _connect(uri, autocommit=True) as conn:
        existing_shas = {
            str(r[0]) for r in conn.execute("SELECT doc_sha256 FROM omega_library.documents").fetchall()
        }

        scanned = 0
        skipped_existing = 0
        indexed_docs = 0
        quarantined_counts: dict[str, int] = {}
        chunks_inserted = 0
        pending_docs: list[tuple[Any, ...]] = []
        pending_chunks: list[tuple[Any, ...]] = []

        for path in sorted(root.rglob("*")):
            if not path.is_file():
                continue
            ext = path.suffix.lower()
            if ext not in SUPPORTED_EXTS:
                continue
            scanned += 1
            if max_files is not None and scanned > max_files:
                break

            raw = path.read_bytes()
            doc_sha = hashlib.sha256(raw).hexdigest()
            if doc_sha in existing_shas:
                skipped_existing += 1
                continue
            existing_shas.add(doc_sha)

            rel_path = path.relative_to(root).as_posix()
            status, reason = classify_source_bytes(ext, raw)
            if status != "indexed":
                quarantined_counts[status] = quarantined_counts.get(status, 0) + 1
                pending_docs.append(
                    (doc_sha, corpus, sec_name, str(root), rel_path, ext, path.stem[:240], len(raw), 0, 0, status, reason)
                )
            else:
                text = extract_clean_text(path, ext, raw)
                windows = chunk_text_words(text, chunk_words=chunk_words, overlap_words=overlap_words)
                if not windows:
                    quarantined_counts["quarantined_empty"] = quarantined_counts.get("quarantined_empty", 0) + 1
                    pending_docs.append(
                        (
                            doc_sha,
                            corpus,
                            sec_name,
                            str(root),
                            rel_path,
                            ext,
                            path.stem[:240],
                            len(raw),
                            0,
                            0,
                            "quarantined_empty",
                            "Extracted text contained 0 words",
                        )
                    )
                else:
                    word_cnt = len(text.split())
                    title = _infer_title(path, ext, text)
                    indexed_docs += 1
                    pending_docs.append(
                        (
                            doc_sha,
                            corpus,
                            sec_name,
                            str(root),
                            rel_path,
                            ext,
                            title,
                            len(raw),
                            word_cnt,
                            len(windows),
                            "indexed",
                            None,
                        )
                    )
                    total_c = len(windows)
                    for idx, chunk_str in enumerate(windows):
                        chunk_id = f"{doc_sha[:16]}:c{idx:05d}"
                        emb_sha = _sha256_text(chunk_str)
                        pending_chunks.append(
                            (
                                chunk_id,
                                doc_sha,
                                corpus,
                                sec_name,
                                idx,
                                total_c,
                                len(chunk_str.split()),
                                emb_sha,
                                chunk_str,
                            )
                        )
                        chunks_inserted += 1

            if len(pending_docs) >= commit_every_docs or len(pending_chunks) >= 2000:
                _flush_ingest_batch(conn, pending_docs, pending_chunks)
                pending_docs.clear()
                pending_chunks.clear()
                if scanned % 500 == 0:
                    print(
                        f"[ingest {sec_name}] scanned={scanned} indexed={indexed_docs} chunks={chunks_inserted}",
                        file=sys.stderr,
                        flush=True,
                    )

        _flush_ingest_batch(conn, pending_docs, pending_chunks)

    return {
        "status": "OK",
        "source_dir": str(root),
        "corpus": corpus,
        "section": sec_name,
        "scanned_eligible_files": scanned,
        "skipped_existing_sha": skipped_existing,
        "indexed_docs": indexed_docs,
        "quarantined_counts": quarantined_counts,
        "chunks_inserted": chunks_inserted,
        "elapsed_sec": round(time.perf_counter() - t0, 2),
    }


def embed_texts_with_provider(
    texts: list[str],
    *,
    provider: str = "fastembed-dml",
    model_name: str | None = None,
    batch_size: int = 64,
    api_key: str = "",
    base_url: str = "",
    _cached_model: Any = None,
) -> tuple[list[list[float]], Any]:
    """Compute 384-d embeddings via DirectML/CPU FastEmbed, OpenAI, or NVIDIA OpenAI-compatible API."""
    if not texts:
        return [], _cached_model
    if provider in {"fastembed-dml", "fastembed-cpu"}:
        from fastembed import TextEmbedding

        model_id = model_name or "BAAI/bge-small-en-v1.5"
        if _cached_model is None:
            providers = (
                ["DmlExecutionProvider", "CPUExecutionProvider"]
                if provider == "fastembed-dml"
                else ["CPUExecutionProvider"]
            )
            _cached_model = TextEmbedding(model_name=model_id, providers=providers)
        vecs: list[list[float]] = []
        for emb in _cached_model.embed(texts, batch_size=batch_size):
            vec = [float(x) for x in emb]
            if len(vec) != 384:
                raise ValueError(f"Expected 384-d vector from {model_id}, got {len(vec)}")
            vecs.append(vec)
        return vecs, _cached_model

    if provider in {"openai", "nvidia"}:
        from openai import OpenAI

        key = api_key.strip()
        if not key:
            raise ValueError(f"API key is required for provider={provider}")
        client_kwargs: dict[str, Any] = {"api_key": key, "max_retries": 5, "timeout": 120.0}
        if base_url.strip():
            client_kwargs["base_url"] = base_url.strip()
        client = OpenAI(**client_kwargs)
        model_id = model_name or "text-embedding-3-small"
        resp = client.embeddings.create(model=model_id, input=texts, dimensions=384)
        ordered = sorted(resp.data, key=lambda item: int(item.index))
        return [[float(x) for x in item.embedding] for item in ordered], _cached_model

    raise ValueError(f"Unsupported embedding provider: {provider}")


def backfill_embeddings(
    uri: str,
    *,
    provider: str = "fastembed-dml",
    model_name: str | None = None,
    batch_size: int = 64,
    commit_every: int = 1024,
    max_chunks: int | None = None,
    api_key: str = "",
    base_url: str = "",
    build_hnsw: bool = False,
) -> dict[str, Any]:
    """Compute and store missing 384-d `halfvec` embeddings on `omega_library.chunks`."""
    t0 = time.perf_counter()
    embedded_unique = 0
    rows_updated = 0
    cached_model: Any = None

    with _connect(uri, autocommit=True) as conn:
        while True:
            remaining = None if max_chunks is None else max(0, max_chunks - embedded_unique)
            if remaining == 0:
                break
            fetch_limit = min(commit_every, remaining) if remaining is not None else commit_every
            pending_rows = conn.execute(
                """
                SELECT DISTINCT ON (embedding_text_sha256) embedding_text_sha256, text
                  FROM omega_library.chunks
                 WHERE embedding IS NULL
                 ORDER BY embedding_text_sha256
                 LIMIT %s
                """,
                (fetch_limit,),
            ).fetchall()
            if not pending_rows:
                break

            hashes = [str(r[0]) for r in pending_rows]
            texts = [str(r[1]) for r in pending_rows]
            vecs, cached_model = embed_texts_with_provider(
                texts,
                provider=provider,
                model_name=model_name,
                batch_size=batch_size,
                api_key=api_key,
                base_url=base_url,
                _cached_model=cached_model,
            )
            update_params = [(_format_halfvec(v), h) for h, v in zip(hashes, vecs)]
            with conn.transaction():
                conn.execute("SET LOCAL statement_timeout = '0'")
                with conn.cursor() as cur:
                    cur.executemany(
                        """
                        UPDATE omega_library.chunks
                           SET embedding = %s::halfvec(384)
                         WHERE embedding_text_sha256 = %s
                           AND embedding IS NULL
                        """,
                        update_params,
                    )
                    rows_updated += max(cur.rowcount, 0)
            embedded_unique += len(hashes)
            elapsed = max(time.perf_counter() - t0, 1e-6)
            print(
                f"[embed {provider}] unique={embedded_unique} rows_updated={rows_updated} "
                f"rate={embedded_unique / elapsed:.1f} chunks/s",
                file=sys.stderr,
                flush=True,
            )

    hnsw_info: dict[str, Any] | None = None
    if build_hnsw:
        hnsw_info = build_binary_hnsw_index(uri)

    elapsed_total = round(time.perf_counter() - t0, 2)
    return {
        "status": "OK",
        "provider": provider,
        "unique_hashes_embedded": embedded_unique,
        "chunk_rows_updated": rows_updated,
        "elapsed_sec": elapsed_total,
        "rate_chunks_per_sec": round(embedded_unique / max(elapsed_total, 0.01), 2),
        "hnsw_index": hnsw_info,
    }


def search_chunks(
    uri: str,
    query_text: str,
    *,
    query_embedding: list[float] | None = None,
    corpus: str | None = None,
    section: str | None = None,
    limit: int = 8,
    candidate_pool: int = 80,
) -> list[dict[str, Any]]:
    """Run two-stage Pattern-2 Hamming ANN + exact halfvec re-rank + GIN FTS RRF search."""
    ef_search = max(candidate_pool, limit * 6, 40)
    qvec_lit = _format_halfvec(query_embedding) if query_embedding is not None else None
    with _connect(uri, autocommit=False) as conn, conn.transaction():
        conn.execute("SELECT set_config('hnsw.ef_search', %s, true)", (str(ef_search),))
        conn.execute("SET LOCAL hnsw.iterative_scan = relaxed_order")
        conn.execute("SET LOCAL hnsw.max_scan_tuples = 5000")
        conn.execute("SET LOCAL hnsw.scan_mem_multiplier = 1")
        rows = conn.execute(
            """
            SELECT chunk_id, doc_sha256, corpus, section, rel_path, title,
                   chunk_ordinal, word_count, rrf_score, cosine_dist, text_preview
              FROM omega_library.hybrid_search_chunks(
                  %s, %s::halfvec(384), %s, %s, %s, %s, 60
              )
            """,
            (query_text, qvec_lit, corpus, section, limit, candidate_pool),
        ).fetchall()
    return [
        {
            "chunk_id": r[0],
            "doc_sha256": r[1],
            "corpus": r[2],
            "section": r[3],
            "rel_path": r[4],
            "title": r[5],
            "chunk_ordinal": r[6],
            "word_count": r[7],
            "rrf_score": float(r[8]),
            "cosine_dist": float(r[9]) if r[9] is not None else None,
            "text_preview": r[10],
        }
        for r in rows
    ]


def get_library_stats(uri: str) -> dict[str, Any]:
    """Return exact document, quarantine, chunk, embedding, and PG19 disk-usage statistics."""
    with _connect(uri, autocommit=True) as conn:
        doc_breakdown = conn.execute(
            """
            SELECT section, status, COUNT(*), COALESCE(SUM(word_count), 0), COALESCE(SUM(chunk_count), 0)
              FROM omega_library.documents
             GROUP BY section, status
             ORDER BY section, status
            """
        ).fetchall()
        chunk_totals = conn.execute(
            "SELECT COUNT(*), COUNT(embedding), COUNT(DISTINCT embedding_text_sha256) FROM omega_library.chunks"
        ).fetchone()
        rel_sizes = conn.execute(
            """
            SELECT c.relname, c.relkind, pg_size_pretty(pg_total_relation_size(c.oid)), pg_total_relation_size(c.oid)
              FROM pg_class c
              JOIN pg_namespace n ON n.oid = c.relnamespace
             WHERE n.nspname = 'omega_library' AND c.relkind IN ('r', 'i')
             ORDER BY pg_total_relation_size(c.oid) DESC
            """
        ).fetchall()
        db_bytes = int(conn.execute("SELECT pg_database_size(current_database())").fetchone()[0])

    return {
        "documents": [
            {
                "section": r[0],
                "status": r[1],
                "files": int(r[2]),
                "words": int(r[3]),
                "chunks": int(r[4]),
            }
            for r in doc_breakdown
        ],
        "chunks_total": int(chunk_totals[0]),
        "chunks_embedded": int(chunk_totals[1]),
        "chunks_pending_embedding": int(chunk_totals[0]) - int(chunk_totals[1]),
        "distinct_chunk_hashes": int(chunk_totals[2]),
        "relations": [
            {"name": r[0], "kind": r[1], "size_pretty": r[2], "bytes": int(r[3])}
            for r in rel_sizes
        ],
        "pg_database_size_bytes": db_bytes,
        "pg_database_size_mb": round(db_bytes / (1024 * 1024), 2),
    }
