"""PostgreSQL 19 Pattern-2 literature ingest, GPU embedding backfill, and search helpers."""

from __future__ import annotations

import hashlib
import json
import math
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any

DEFAULT_SCHEMA_PATH = Path(__file__).resolve().parent / "postgres_literature_schema.sql"
SUPPORTED_EXTS = frozenset({".md", ".txt", ".pdf"})
DEFAULT_FASTEMBED_MODEL = "BAAI/bge-small-en-v1.5"
DEFAULT_OPENAI_MODEL = "text-embedding-3-small"
DEFAULT_NVIDIA_MODEL = "nvidia/nemotron-3.5-embed-1b"
DEFAULT_NVIDIA_BASE_URL = "https://integrate.api.nvidia.com/v1"
API_BATCH_MAX_EST_TOKENS = 150_000
API_ITEM_MAX_EST_TOKENS = 8_000
_EMBEDDING_CONFIG_LOCK_KEY = 618033988749
_TIKTOKEN_ENCODERS: dict[str, Any] = {}
_B64_IMAGE_RE = re.compile(r"data:image/[a-zA-Z0-9.+-]+;base64,[A-Za-z0-9+/=\r\n]+")
_HEADING_RE = re.compile(r"^#\s+(.+)$", re.MULTILINE)


def _quote_userinfo(userinfo: str) -> str:
    if ":" not in userinfo:
        return urllib.parse.quote(urllib.parse.unquote(userinfo), safe="")
    user, pwd = userinfo.split(":", 1)
    if "%" not in pwd or any(ch in pwd for ch in "?/#@: "):
        pwd = urllib.parse.quote(urllib.parse.unquote(pwd), safe="")
    user = urllib.parse.quote(urllib.parse.unquote(user), safe="")
    return f"{user}:{pwd}"


def _has_unescaped_credential_prefix(parsed: urllib.parse.SplitResult) -> bool:
    netloc = parsed.netloc
    if ":" in netloc and not netloc.endswith("]"):
        _, port_candidate = netloc.rsplit(":", 1)
        if not port_candidate.isdigit():
            return True
    # Only treat post-netloc '?'/'#' as password recovery if query/fragment carries an unescaped '@host' without 'key=val'.
    has_unkeyed_query_at = "@" in parsed.query and "=" not in parsed.query.split("@", 1)[0]
    return has_unkeyed_query_at or ("@" in parsed.fragment)


def normalize_pg_uri(raw: str) -> str:
    """Percent-encode unescaped password/user characters in the postgresql:// authority component only."""
    text = raw.strip()
    if "://" not in text:
        return text
    scheme, rest = text.split("://", 1)
    if "@" not in rest:
        return text

    parsed = urllib.parse.urlsplit(text)
    has_query_param_with_at = "@" in parsed.query and "=" in parsed.query.split("@", 1)[0]
    authority_looks_delimited = (
        "@" in parsed.netloc
        and "@" not in parsed.fragment
        and ("@" not in parsed.query or has_query_param_with_at)
        and "/" not in parsed.netloc
    )
    if authority_looks_delimited:
        userinfo, hostpart = parsed.netloc.rsplit("@", 1)
        return urllib.parse.urlunsplit(
            (parsed.scheme, f"{_quote_userinfo(userinfo)}@{hostpart}", parsed.path, parsed.query, parsed.fragment)
        )

    if "@" not in parsed.netloc and not _has_unescaped_credential_prefix(parsed):
        # Credential-free valid URIs with '@' in path or query parameters must not be rewritten.
        return text

    userinfo, hostpart = rest.rsplit("@", 1)
    return f"{scheme}://{_quote_userinfo(userinfo)}@{hostpart}"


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


class DocumentExtractionError(RuntimeError):
    """Raised when extracting text from a source document fails."""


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

            fitz_err_types = tuple(
                err_cls
                for err_cls in (
                    getattr(fitz_mod, "FileDataError", None),
                    getattr(fitz_mod, "EmptyFileError", None),
                    getattr(getattr(fitz_mod, "mupdf", None), "FzErrorBase", None),
                    RuntimeError,
                    ValueError,
                    OSError,
                    TypeError,
                )
                if isinstance(err_cls, type) and issubclass(err_cls, BaseException)
            )
            try:
                doc = fitz_mod.open(stream=raw, filetype="pdf")
                try:
                    for page in doc:
                        txt = page.get_text("text") or ""
                        if txt:
                            pages_text.append(txt)
                finally:
                    doc.close()
            except fitz_err_types as exc:
                raise DocumentExtractionError(f"{type(exc).__name__}: {exc}") from exc
        except ImportError as imp_exc:
            try:
                from pypdf import PdfReader
                from pypdf.errors import PyPdfError
            except ImportError:
                raise DocumentExtractionError(f"No PDF backend installed: {imp_exc}") from imp_exc

            try:
                reader = PdfReader(str(path))
                for page in reader.pages:
                    txt = page.extract_text() or ""
                    if txt:
                        pages_text.append(txt)
            except (PyPdfError, OSError, RuntimeError, ValueError, TypeError) as exc:
                raise DocumentExtractionError(f"{type(exc).__name__}: {exc}") from exc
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


def _split_oversized_word(word: str, max_bytes: int) -> list[str]:
    if len(word.encode("utf-8")) <= max_bytes:
        return [word]
    pieces: list[str] = []
    cur_chars: list[str] = []
    cur_bytes = 0
    for ch in word:
        ch_bytes = len(ch.encode("utf-8"))
        if cur_chars and cur_bytes + ch_bytes > max_bytes:
            pieces.append("".join(cur_chars))
            cur_chars = []
            cur_bytes = 0
        cur_chars.append(ch)
        cur_bytes += ch_bytes
    if cur_chars:
        pieces.append("".join(cur_chars))
    return pieces


def chunk_text_words(
    text: str,
    chunk_words: int = 320,
    overlap_words: int = 24,
    max_chunk_bytes: int = API_ITEM_MAX_EST_TOKENS,
) -> list[str]:
    """Split text into overlapping windows bounded by both word count and UTF-8 byte cap."""
    if chunk_words <= 0:
        raise ValueError("chunk_words must be positive")
    if overlap_words < 0 or overlap_words >= chunk_words:
        raise ValueError("overlap_words must satisfy 0 <= overlap_words < chunk_words")
    if max_chunk_bytes <= 0:
        raise ValueError("max_chunk_bytes must be positive")

    raw_words = text.split()
    if not raw_words:
        return []
    words: list[str] = []
    for tok in raw_words:
        if len(tok.encode("utf-8")) > max_chunk_bytes:
            words.extend(_split_oversized_word(tok, max_chunk_bytes))
        else:
            words.append(tok)

    out: list[str] = []
    start = 0
    n_words = len(words)
    while start < n_words:
        end = start
        cur_bytes = 0
        while end < n_words and (end - start) < chunk_words:
            w_bytes = len(words[end].encode("utf-8"))
            sep_bytes = 1 if end > start else 0
            if end > start and cur_bytes + sep_bytes + w_bytes > max_chunk_bytes:
                break
            cur_bytes += sep_bytes + w_bytes
            end += 1
        out.append(" ".join(words[start:end]))
        if end >= n_words:
            break
        win_len = end - start
        kept_overlap = min(overlap_words, max(0, win_len - 1))
        start += max(1, win_len - kept_overlap)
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
    """Create the `omega_library_old` schema, tables, GIN/btree indexes, and search function."""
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
                    ON omega_library_old.chunks
                    USING hnsw ((binary_quantize(embedding)::bit(384)) bit_hamming_ops)
                    WITH (m = {int(m)}, ef_construction = {int(ef_construction)})
                 WHERE embedding IS NOT NULL
                """
            )
        idx_bytes = int(
            conn.execute(
                "SELECT COALESCE(pg_relation_size('omega_library_old.idx_lib_chunks_bq_hnsw'), 0)"
            ).fetchone()[0]
        )
    return {
        "index": "omega_library_old.idx_lib_chunks_bq_hnsw",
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
                    INSERT INTO omega_library_old.documents (
                        doc_sha256, corpus, section, source_dir, rel_path, orig_ext, title,
                        byte_size, word_count, chunk_count, status, quarantine_reason
                    ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
                    ON CONFLICT (doc_sha256) DO UPDATE SET
                        corpus = EXCLUDED.corpus,
                        section = EXCLUDED.section,
                        source_dir = EXCLUDED.source_dir,
                        rel_path = EXCLUDED.rel_path,
                        orig_ext = EXCLUDED.orig_ext,
                        title = EXCLUDED.title,
                        byte_size = EXCLUDED.byte_size,
                        word_count = EXCLUDED.word_count,
                        chunk_count = EXCLUDED.chunk_count,
                        status = EXCLUDED.status,
                        quarantine_reason = EXCLUDED.quarantine_reason,
                        ingested_at = NOW()
                    WHERE omega_library_old.documents.status <> 'indexed'
                    """,
                    doc_rows,
                )
            if chunk_rows:
                for start in range(0, len(chunk_rows), 500):
                    cur.executemany(
                        """
                        INSERT INTO omega_library_old.chunks (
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
        indexed_shas = {
            str(r[0])
            for r in conn.execute("SELECT doc_sha256 FROM omega_library_old.documents WHERE status = 'indexed'").fetchall()
        }

        scanned = 0
        skipped_existing = 0
        indexed_docs = 0
        quarantined_counts: dict[str, int] = {}
        chunks_inserted = 0
        pending_docs_by_sha: dict[str, tuple[Any, ...]] = {}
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
            if doc_sha in indexed_shas:
                skipped_existing += 1
                continue

            rel_path = path.relative_to(root).as_posix()
            status, reason = classify_source_bytes(ext, raw)
            if status != "indexed":
                quarantined_counts[status] = quarantined_counts.get(status, 0) + 1
                pending_docs_by_sha.setdefault(
                    doc_sha,
                    (doc_sha, corpus, sec_name, str(root), rel_path, ext, path.stem[:240], len(raw), 0, 0, status, reason),
                )
            else:
                try:
                    text = extract_clean_text(path, ext, raw)
                except (DocumentExtractionError, OSError, RuntimeError, ValueError, TypeError) as exc:
                    err_reason = f"{type(exc).__name__}: {exc}"[:300]
                    quarantined_counts["quarantined_extraction_error"] = (
                        quarantined_counts.get("quarantined_extraction_error", 0) + 1
                    )
                    pending_docs_by_sha.setdefault(
                        doc_sha,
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
                            "quarantined_extraction_error",
                            err_reason,
                        ),
                    )
                else:
                    windows = chunk_text_words(text, chunk_words=chunk_words, overlap_words=overlap_words)
                    if not windows:
                        quarantined_counts["quarantined_empty"] = quarantined_counts.get("quarantined_empty", 0) + 1
                        pending_docs_by_sha.setdefault(
                            doc_sha,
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
                            ),
                        )
                    else:
                        indexed_shas.add(doc_sha)
                        word_cnt = len(text.split())
                        title = _infer_title(path, ext, text)
                        indexed_docs += 1
                        pending_docs_by_sha[doc_sha] = (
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

            if len(pending_docs_by_sha) >= commit_every_docs or len(pending_chunks) >= 2000:
                _flush_ingest_batch(conn, list(pending_docs_by_sha.values()), pending_chunks)
                pending_docs_by_sha.clear()
                pending_chunks.clear()
                if scanned % 500 == 0:
                    print(
                        f"[ingest {sec_name}] scanned={scanned} indexed={indexed_docs} chunks={chunks_inserted}",
                        file=sys.stderr,
                        flush=True,
                    )

        _flush_ingest_batch(conn, list(pending_docs_by_sha.values()), pending_chunks)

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


def resolve_embedding_model_name(provider: str, model_name: str | None = None) -> str:
    """Resolve and validate the default or explicit model name for an embedding provider."""
    explicit = model_name.strip() if model_name else ""
    if provider in {"fastembed-dml", "fastembed-cpu"}:
        return explicit or DEFAULT_FASTEMBED_MODEL
    if provider == "openai":
        resolved = explicit or DEFAULT_OPENAI_MODEL
        if resolved.startswith("nvidia/"):
            raise ValueError(
                f"NVIDIA model {resolved!r} is incompatible with provider='openai'; use {DEFAULT_OPENAI_MODEL!r}"
            )
        return resolved
    if provider == "nvidia":
        resolved = explicit or DEFAULT_NVIDIA_MODEL
        if resolved.startswith("text-embedding-"):
            raise ValueError(
                f"OpenAI model {resolved!r} is incompatible with provider='nvidia'; use {DEFAULT_NVIDIA_MODEL!r}"
            )
        return resolved
    raise ValueError(f"Unsupported embedding provider: {provider}")


def _estimate_api_tokens(text: str, *, provider: str, model_name: str) -> tuple[int, bool]:
    """Return `(token_count, is_exact)` using tiktoken for OpenAI when available, else UTF-8 byte upper bound."""
    if provider == "openai":
        try:
            import tiktoken

            enc = _TIKTOKEN_ENCODERS.get(model_name)
            if enc is None:
                try:
                    enc = tiktoken.encoding_for_model(model_name)
                except KeyError:
                    enc = tiktoken.get_encoding("cl100k_base")
                _TIKTOKEN_ENCODERS[model_name] = enc
            return max(1, len(enc.encode(text, disallowed_special=()))), True
        except ImportError:
            pass
    return max(1, len(text.encode("utf-8"))), False


def _count_api_tokens(text: str, *, provider: str, model_name: str) -> int:
    return _estimate_api_tokens(text, provider=provider, model_name=model_name)[0]


def _iter_api_batches(
    texts: list[str],
    batch_size: int,
    *,
    provider: str = "openai",
    model_name: str = DEFAULT_OPENAI_MODEL,
) -> list[list[str]]:
    if batch_size <= 0:
        raise ValueError("batch_size must be positive")
    batches: list[list[str]] = []
    current: list[str] = []
    current_tokens = 0
    for text in texts:
        est_tokens, is_exact = _estimate_api_tokens(text, provider=provider, model_name=model_name)
        if (is_exact and est_tokens > API_ITEM_MAX_EST_TOKENS) or est_tokens > API_BATCH_MAX_EST_TOKENS:
            raise ValueError(
                f"Input text exceeds per-item token cap ({est_tokens} tokens > {API_ITEM_MAX_EST_TOKENS})"
            )
        if current and (len(current) >= batch_size or current_tokens + est_tokens > API_BATCH_MAX_EST_TOKENS):
            batches.append(current)
            current = []
            current_tokens = 0
        current.append(text)
        current_tokens += est_tokens
    if current:
        batches.append(current)
    return batches


def get_embedding_config(uri: str) -> dict[str, Any] | None:
    """Fetch the persisted `omega_library_old.embedding_config` row, if configured."""
    with _connect(uri, autocommit=True) as conn:
        row = conn.execute(
            """
            SELECT provider, model_name, dimensions, generation, updated_at::text
              FROM omega_library_old.embedding_config
             WHERE singleton_id = 1
            """
        ).fetchone()
    if row is None:
        return None
    return {
        "provider": str(row[0]),
        "model_name": str(row[1]),
        "dimensions": int(row[2]),
        "generation": int(row[3]),
        "updated_at": str(row[4]),
    }


def _post_embeddings_http(
    base_url: str,
    api_key: str,
    payload: dict[str, Any],
    *,
    max_retries: int = 5,
) -> list[dict[str, Any]]:
    url = base_url.rstrip("/") + "/embeddings"
    raw_body = json.dumps(payload).encode("utf-8")
    for attempt in range(max_retries):
        req = urllib.request.Request(
            url,
            data=raw_body,
            headers={
                "Authorization": f"Bearer {api_key}",
                "Content-Type": "application/json",
                "Accept": "application/json",
            },
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=120.0) as resp:
                parsed = json.loads(resp.read().decode("utf-8"))
                return list(parsed.get("data") or ())
        except urllib.error.HTTPError as exc:
            err_body = exc.read().decode("utf-8", errors="replace")[:260]
            if (exc.code == 429 or exc.code >= 500) and attempt + 1 < max_retries:
                time.sleep(min(30.0, 0.5 * (2**attempt)))
                continue
            raise RuntimeError(f"Embedding HTTP {exc.code} at {url}: {err_body}") from exc
        except (urllib.error.URLError, TimeoutError, OSError) as exc:
            if attempt + 1 >= max_retries:
                raise RuntimeError(f"Embedding transport error at {url}: {exc}") from exc
            time.sleep(min(20.0, 0.5 * (2**attempt)))
    raise RuntimeError(f"Exhausted retries at {url}")


def embed_texts_with_provider(
    texts: list[str],
    *,
    provider: str = "fastembed-dml",
    model_name: str | None = None,
    batch_size: int = 64,
    api_key: str = "",
    base_url: str = "",
    input_type: str = "passage",
    _cached_model: Any = None,
) -> tuple[list[list[float]], Any]:
    """Compute 384-d embeddings via DirectML/CPU FastEmbed, OpenAI, or NVIDIA OpenAI-compatible API."""
    if not texts:
        return [], _cached_model
    model_id = resolve_embedding_model_name(provider, model_name)

    if provider in {"fastembed-dml", "fastembed-cpu"}:
        from fastembed import TextEmbedding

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
        key = api_key.strip()
        if not key:
            raise ValueError(f"API key is required for provider={provider}")
        if input_type not in {"passage", "query"}:
            raise ValueError(f"input_type must be 'passage' or 'query', got {input_type!r}")
        endpoint = base_url.strip() or (
            DEFAULT_NVIDIA_BASE_URL if provider == "nvidia" else "https://api.openai.com/v1"
        )

        client: Any = None
        try:
            from openai import OpenAI

            client_kwargs: dict[str, Any] = {"api_key": key, "max_retries": 5, "timeout": 120.0}
            if endpoint != "https://api.openai.com/v1" or base_url.strip():
                client_kwargs["base_url"] = endpoint
            client = OpenAI(**client_kwargs)
        except ImportError:
            client = None

        out_vecs: list[list[float]] = []
        for batch in _iter_api_batches(texts, batch_size=batch_size, provider=provider, model_name=model_id):
            if client is not None:
                req_kwargs: dict[str, Any] = {"model": model_id, "input": batch, "dimensions": 384}
                if provider == "nvidia":
                    req_kwargs["encoding_format"] = "float"
                    req_kwargs["extra_body"] = {"input_type": input_type, "truncate": "END"}
                resp = client.embeddings.create(**req_kwargs)
                items = list(resp.data)
                ordered = sorted(items, key=lambda item: int(item.index))
                raw_vecs = [list(item.embedding) for item in ordered]
            else:
                payload: dict[str, Any] = {"model": model_id, "input": batch, "dimensions": 384}
                if provider == "nvidia":
                    payload["encoding_format"] = "float"
                    payload["input_type"] = input_type
                    payload["truncate"] = "END"
                items = _post_embeddings_http(endpoint, key, payload)
                ordered = sorted(items, key=lambda item: int(item["index"]))
                raw_vecs = [list(item["embedding"]) for item in ordered]

            if len(raw_vecs) != len(batch):
                raise ValueError(
                    f"Embedding API ({provider}/{model_id}) returned {len(raw_vecs)} vectors for {len(batch)} inputs"
                )
            for raw_vec in raw_vecs:
                vec = [float(x) for x in raw_vec]
                if len(vec) != 384:
                    raise ValueError(f"Expected 384-d vector from {provider}/{model_id}, got {len(vec)}")
                out_vecs.append(vec)
        return out_vecs, _cached_model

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
    reset_embeddings: bool = False,
) -> dict[str, Any]:
    """Compute and store missing 384-d `halfvec` embeddings on `omega_library_old.chunks`."""
    target_model = resolve_embedding_model_name(provider, model_name)
    t0 = time.perf_counter()
    embedded_unique = 0
    rows_updated = 0
    cached_model: Any = None

    with _connect(uri, autocommit=True) as conn:
        with conn.transaction():
            conn.execute("SET LOCAL statement_timeout = '0'")
            conn.execute("SELECT pg_advisory_xact_lock(%s)", (_EMBEDDING_CONFIG_LOCK_KEY,))
            cfg_row = conn.execute(
                "SELECT provider, model_name, generation FROM omega_library_old.embedding_config WHERE singleton_id = 1 FOR UPDATE"
            ).fetchone()
            chunk_models = [
                str(r[0])
                for r in conn.execute(
                    """
                    SELECT DISTINCT COALESCE(NULLIF(BTRIM(embedding_model), ''), '<unspecified>')
                      FROM omega_library_old.chunks
                     WHERE embedding IS NOT NULL
                     ORDER BY 1
                    """
                ).fetchall()
            ]
            mismatched = [m for m in chunk_models if m != target_model]
            cfg_mismatch = cfg_row is not None and str(cfg_row[1]) != target_model

            if (cfg_mismatch or mismatched) and not reset_embeddings:
                existing_desc = str(cfg_row[1]) if cfg_row is not None else ", ".join(mismatched)
                raise ValueError(
                    f"Existing omega_library_old embeddings use model {existing_desc!r} (stored chunk models: {chunk_models!r}), "
                    f"cannot backfill with {target_model!r} without reset_embeddings=True (--reset-embeddings)"
                )

            if reset_embeddings:
                conn.execute(
                    "UPDATE omega_library_old.chunks SET embedding = NULL, embedding_model = NULL WHERE embedding IS NOT NULL"
                )
                conn.execute("DROP INDEX IF EXISTS omega_library_old.idx_lib_chunks_bq_hnsw")
                gen_row = conn.execute(
                    """
                    INSERT INTO omega_library_old.embedding_config (
                        singleton_id, provider, model_name, dimensions, generation, updated_at
                    ) VALUES (1, %s, %s, 384, 1, NOW())
                    ON CONFLICT (singleton_id) DO UPDATE SET
                        provider = EXCLUDED.provider,
                        model_name = EXCLUDED.model_name,
                        dimensions = EXCLUDED.dimensions,
                        generation = omega_library_old.embedding_config.generation + 1,
                        updated_at = NOW()
                    RETURNING generation
                    """,
                    (provider, target_model),
                ).fetchone()
            else:
                gen_row = conn.execute(
                    """
                    INSERT INTO omega_library_old.embedding_config (
                        singleton_id, provider, model_name, dimensions, generation, updated_at
                    ) VALUES (1, %s, %s, 384, 1, NOW())
                    ON CONFLICT (singleton_id) DO UPDATE SET
                        provider = EXCLUDED.provider,
                        model_name = EXCLUDED.model_name,
                        dimensions = EXCLUDED.dimensions,
                        updated_at = NOW()
                    RETURNING generation
                    """,
                    (provider, target_model),
                ).fetchone()
            expected_generation = int(gen_row[0])

        while True:
            remaining = None if max_chunks is None else max(0, max_chunks - embedded_unique)
            if remaining == 0:
                break
            fetch_limit = min(commit_every, remaining) if remaining is not None else commit_every
            pending_rows = conn.execute(
                """
                SELECT DISTINCT ON (embedding_text_sha256) embedding_text_sha256, text
                  FROM omega_library_old.chunks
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
            if provider in {"openai", "nvidia"}:
                oversized_hashes: list[str] = []
                for h, txt in zip(hashes, texts):
                    est_tok, _ = _estimate_api_tokens(txt, provider=provider, model_name=target_model)
                    if est_tok > API_ITEM_MAX_EST_TOKENS:
                        oversized_hashes.append(h)
                if oversized_hashes:
                    split_any = False
                    split_cap = min(API_ITEM_MAX_EST_TOKENS, 4000)
                    affected_docs: set[str] = set()
                    with conn.transaction():
                        conn.execute("SET LOCAL statement_timeout = '0'")
                        conn.execute("SELECT pg_advisory_xact_lock(%s)", (_EMBEDDING_CONFIG_LOCK_KEY,))
                        rows_to_split = conn.execute(
                            """
                            SELECT chunk_id, doc_sha256, corpus, section, chunk_ordinal, total_chunks, text
                              FROM omega_library_old.chunks
                             WHERE embedding IS NULL
                               AND embedding_text_sha256 = ANY(%s)
                            """,
                            (oversized_hashes,),
                        ).fetchall()
                        for old_cid, doc_sha, c_corpus, c_section, c_ord, c_total, c_text in rows_to_split:
                            sub_windows = chunk_text_words(
                                str(c_text),
                                chunk_words=320,
                                overlap_words=24,
                                max_chunk_bytes=split_cap,
                            )
                            if len(sub_windows) <= 1:
                                continue
                            conn.execute("DELETE FROM omega_library_old.chunks WHERE chunk_id = %s", (old_cid,))
                            for sub_idx, sub_txt in enumerate(sub_windows):
                                conn.execute(
                                    """
                                    INSERT INTO omega_library_old.chunks (
                                        chunk_id, doc_sha256, corpus, section, chunk_ordinal, total_chunks,
                                        word_count, embedding_text_sha256, text
                                    ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s)
                                    ON CONFLICT (chunk_id) DO NOTHING
                                    """,
                                    (
                                        f"{old_cid}:p{sub_idx:04d}",
                                        doc_sha,
                                        c_corpus,
                                        c_section,
                                        int(c_ord),
                                        max(int(c_total), len(sub_windows)),
                                        len(sub_txt.split()),
                                        _sha256_text(sub_txt),
                                        sub_txt,
                                    ),
                                )
                            split_any = True
                            affected_docs.add(str(doc_sha))
                        for doc_sha in sorted(affected_docs):
                            conn.execute(
                                """
                                WITH ranked AS (
                                    SELECT
                                        chunk_id,
                                        ROW_NUMBER() OVER (ORDER BY chunk_ordinal ASC, chunk_id ASC) - 1 AS new_ord,
                                        COUNT(*) OVER () AS new_total
                                      FROM omega_library_old.chunks
                                     WHERE doc_sha256 = %s
                                )
                                UPDATE omega_library_old.chunks c
                                   SET chunk_ordinal = r.new_ord,
                                       total_chunks = r.new_total
                                  FROM ranked r
                                 WHERE c.chunk_id = r.chunk_id
                                """,
                                (doc_sha,),
                            )
                            conn.execute(
                                """
                                UPDATE omega_library_old.documents
                                   SET chunk_count = (
                                       SELECT COUNT(*)
                                         FROM omega_library_old.chunks
                                        WHERE doc_sha256 = %s
                                   )
                                 WHERE doc_sha256 = %s
                                """,
                                (doc_sha, doc_sha),
                            )
                    if not rows_to_split or split_any:
                        continue
                    raise RuntimeError(
                        f"Unable to split oversized unembedded chunk(s) below {split_cap} bytes: "
                        f"{[str(r[0]) for r in rows_to_split]!r}"
                    )

            vecs, cached_model = embed_texts_with_provider(
                texts,
                provider=provider,
                model_name=target_model,
                batch_size=batch_size,
                api_key=api_key,
                base_url=base_url,
                input_type="passage",
                _cached_model=cached_model,
            )
            update_params = [
                (_format_halfvec(v), target_model, h, target_model, expected_generation)
                for h, v in zip(hashes, vecs)
            ]
            with conn.transaction():
                conn.execute("SET LOCAL statement_timeout = '0'")
                conn.execute("SELECT pg_advisory_xact_lock(%s)", (_EMBEDDING_CONFIG_LOCK_KEY,))
                cur_cfg = conn.execute(
                    "SELECT model_name, generation FROM omega_library_old.embedding_config WHERE singleton_id = 1 FOR UPDATE"
                ).fetchone()
                if cur_cfg is None or str(cur_cfg[0]) != target_model or int(cur_cfg[1]) != expected_generation:
                    raise RuntimeError(
                        f"omega_library_old.embedding_config changed during backfill "
                        f"(expected model={target_model!r}, generation={expected_generation}; found={cur_cfg!r}); "
                        f"aborting stale batch write"
                    )
                with conn.cursor() as cur:
                    cur.executemany(
                        """
                        UPDATE omega_library_old.chunks
                           SET embedding = %s::halfvec(384),
                               embedding_model = %s
                         WHERE embedding_text_sha256 = %s
                           AND embedding IS NULL
                           AND EXISTS (
                               SELECT 1
                                 FROM omega_library_old.embedding_config cfg
                                WHERE cfg.singleton_id = 1
                                  AND cfg.model_name = %s
                                  AND cfg.generation = %s
                           )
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
        "model_name": target_model,
        "generation": expected_generation,
        "reset_embeddings": reset_embeddings,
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
    expected_model: str | None = None,
    corpus: str | None = None,
    section: str | None = None,
    limit: int = 8,
    candidate_pool: int = 80,
) -> list[dict[str, Any]]:
    """Run two-stage Pattern-2 Hamming ANN + exact halfvec re-rank + GIN FTS RRF search."""
    ef_search = max(candidate_pool, limit * 6, 40)
    qvec_lit = _format_halfvec(query_embedding) if query_embedding is not None else None
    resolved_expected = expected_model
    if qvec_lit is not None and resolved_expected is None:
        cfg = get_embedding_config(uri)
        if cfg is not None:
            resolved_expected = cfg["model_name"]
    with _connect(uri, autocommit=False) as conn, conn.transaction():
        conn.execute("SELECT set_config('hnsw.ef_search', %s, true)", (str(ef_search),))
        conn.execute("SET LOCAL hnsw.iterative_scan = relaxed_order")
        conn.execute("SET LOCAL hnsw.max_scan_tuples = 5000")
        conn.execute("SET LOCAL hnsw.scan_mem_multiplier = 1")
        rows = conn.execute(
            """
            SELECT chunk_id, doc_sha256, corpus, section, rel_path, title,
                   chunk_ordinal, word_count, rrf_score, cosine_dist, text_preview
              FROM omega_library_old.hybrid_search_chunks(
                  %s, %s::halfvec(384), %s, %s, %s, %s, 60, %s
              )
            """,
            (query_text, qvec_lit, corpus, section, limit, candidate_pool, resolved_expected),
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
              FROM omega_library_old.documents
             GROUP BY section, status
             ORDER BY section, status
            """
        ).fetchall()
        chunk_totals = conn.execute(
            "SELECT COUNT(*), COUNT(embedding), COUNT(DISTINCT embedding_text_sha256) FROM omega_library_old.chunks"
        ).fetchone()
        rel_sizes = conn.execute(
            """
            SELECT c.relname, c.relkind, pg_size_pretty(pg_total_relation_size(c.oid)), pg_total_relation_size(c.oid)
              FROM pg_class c
              JOIN pg_namespace n ON n.oid = c.relnamespace
             WHERE n.nspname = 'omega_library_old' AND c.relkind IN ('r', 'i')
             ORDER BY pg_total_relation_size(c.oid) DESC
            """
        ).fetchall()
        db_bytes = int(conn.execute("SELECT pg_database_size(current_database())").fetchone()[0])
        has_oai_table = bool(
            conn.execute("SELECT to_regclass('omega_library_old.openai_file_imports') IS NOT NULL").fetchone()[0]
        )
        oai_rows = (
            conn.execute(
                """
                SELECT vector_store_id, vector_store_name, import_status, COUNT(*), COALESCE(SUM(page_count), 0)
                  FROM omega_library_old.openai_file_imports
                 GROUP BY vector_store_id, vector_store_name, import_status
                 ORDER BY vector_store_id, import_status
                """
            ).fetchall()
            if has_oai_table
            else []
        )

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
        "openai_imports": [
            {
                "vector_store_id": str(r[0]),
                "vector_store_name": str(r[1]),
                "import_status": str(r[2]),
                "files": int(r[3]),
                "pages": int(r[4]),
            }
            for r in oai_rows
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
