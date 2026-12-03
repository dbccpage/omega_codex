-- =============================================================================
-- Omega Codex · Literature Corpus Store (PostgreSQL 19 + pgvector 0.8.7)
-- =============================================================================
-- Pattern-2 storage & indexing strategy for large literature/archive corpora:
--   - `embedding halfvec(384)` on heap (16-bit half precision, 50% smaller heap)
--   - Expression HNSW index on `binary_quantize(embedding)::bit(384)` (`bit_hamming_ops`)
--     for 1-bit quantized ANN candidate selection before exact `halfvec(384)` re-rank
--   - Two-stage search CTE: binary Hamming ANN candidate pool -> exact `halfvec(384)` re-rank
--     fused with GIN `tsvector` BM25/ts_rank via Reciprocal Rank Fusion (RRF)
-- =============================================================================

-- Refuse to initialize over a catalog that still uses the previous schema names.
DO $layout$
BEGIN
    IF to_regclass('omega_library.documents') IS NOT NULL
       OR to_regnamespace('omega_library_v2') IS NOT NULL THEN
        RAISE EXCEPTION 'Previous library schema layout detected. Run migrate_library_names.psql before initializing.';
    END IF;
END
$layout$;

CREATE EXTENSION IF NOT EXISTS vector;

CREATE SCHEMA IF NOT EXISTS omega_library_old;
SET search_path TO omega_library_old, public;

CREATE TABLE IF NOT EXISTS omega_library_old.documents (
    doc_sha256 TEXT PRIMARY KEY,
    corpus TEXT NOT NULL,
    section TEXT NOT NULL,
    source_dir TEXT NOT NULL,
    rel_path TEXT NOT NULL,
    orig_ext TEXT NOT NULL,
    title TEXT NOT NULL,
    byte_size BIGINT NOT NULL,
    word_count INTEGER NOT NULL DEFAULT 0,
    chunk_count INTEGER NOT NULL DEFAULT 0,
    status TEXT NOT NULL, -- 'indexed', 'quarantined_html_signin', 'quarantined_invalid_pdf', 'quarantined_empty', 'quarantined_extraction_error'
    quarantine_reason TEXT,
    ingested_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
);

CREATE TABLE IF NOT EXISTS omega_library_old.embedding_config (
    singleton_id SMALLINT PRIMARY KEY DEFAULT 1 CHECK (singleton_id = 1),
    provider TEXT NOT NULL,
    model_name TEXT NOT NULL,
    dimensions INTEGER NOT NULL DEFAULT 384 CHECK (dimensions = 384),
    generation BIGINT NOT NULL DEFAULT 1,
    updated_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
);

ALTER TABLE omega_library_old.embedding_config ADD COLUMN IF NOT EXISTS generation BIGINT NOT NULL DEFAULT 1;

CREATE TABLE IF NOT EXISTS omega_library_old.chunks (
    chunk_id TEXT PRIMARY KEY,
    doc_sha256 TEXT NOT NULL REFERENCES omega_library_old.documents(doc_sha256) ON DELETE CASCADE,
    corpus TEXT NOT NULL,
    section TEXT NOT NULL,
    chunk_ordinal INTEGER NOT NULL,
    total_chunks INTEGER NOT NULL,
    word_count INTEGER NOT NULL,
    embedding_text_sha256 TEXT NOT NULL,
    text TEXT NOT NULL,
    fts_doc TSVECTOR GENERATED ALWAYS AS (
        to_tsvector('english', coalesce(text, ''))
    ) STORED,
    embedding_model TEXT,
    embedding halfvec(384)
);

ALTER TABLE omega_library_old.chunks ADD COLUMN IF NOT EXISTS embedding_model TEXT;

CREATE INDEX IF NOT EXISTS idx_lib_docs_status ON omega_library_old.documents (status, corpus, section);
CREATE INDEX IF NOT EXISTS idx_lib_chunks_fts ON omega_library_old.chunks USING GIN (fts_doc);
CREATE INDEX IF NOT EXISTS idx_lib_chunks_corpus_section ON omega_library_old.chunks (corpus, section);
CREATE INDEX IF NOT EXISTS idx_lib_chunks_doc ON omega_library_old.chunks (doc_sha256, chunk_ordinal);
CREATE INDEX IF NOT EXISTS idx_lib_chunks_emb_sha ON omega_library_old.chunks (embedding_text_sha256);

CREATE TABLE IF NOT EXISTS omega_library_old.openai_file_imports (
    vector_store_id TEXT NOT NULL,
    openai_file_id TEXT NOT NULL,
    vector_store_name TEXT NOT NULL,
    filename TEXT NOT NULL,
    openai_bytes BIGINT,
    doc_sha256 TEXT REFERENCES omega_library_old.documents(doc_sha256) ON DELETE SET NULL,
    import_status TEXT NOT NULL, -- 'imported', 'dedup_existing_sha', 'quarantined_html_signin', 'quarantined_empty', 'failed'
    error_detail TEXT,
    page_count INTEGER NOT NULL DEFAULT 0,
    imported_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
    PRIMARY KEY (vector_store_id, openai_file_id)
);

CREATE INDEX IF NOT EXISTS idx_lib_oai_imports_status ON omega_library_old.openai_file_imports (vector_store_id, import_status);
CREATE INDEX IF NOT EXISTS idx_lib_oai_imports_sha ON omega_library_old.openai_file_imports (doc_sha256);

-- Two-stage Pattern-2 Hybrid RRF Search (Binary Hamming ANN -> Exact halfvec Re-rank + GIN FTS)
DROP FUNCTION IF EXISTS omega_library_old.hybrid_search_chunks(TEXT, halfvec(384), TEXT, TEXT, INT, INT, INT);

CREATE OR REPLACE FUNCTION omega_library_old.hybrid_search_chunks(
    query_text TEXT,
    query_embedding halfvec(384) DEFAULT NULL,
    corpus_filter TEXT DEFAULT NULL,
    section_filter TEXT DEFAULT NULL,
    match_count INT DEFAULT 10,
    candidate_pool INT DEFAULT 80,
    rrf_k INT DEFAULT 60,
    expected_model TEXT DEFAULT NULL
)
RETURNS TABLE (
    chunk_id TEXT,
    doc_sha256 TEXT,
    corpus TEXT,
    section TEXT,
    rel_path TEXT,
    title TEXT,
    chunk_ordinal INTEGER,
    word_count INTEGER,
    rrf_score DOUBLE PRECISION,
    cosine_dist DOUBLE PRECISION,
    text_preview TEXT
)
LANGUAGE sql STABLE
SET search_path = omega_library_old, public
AS $$
WITH ann_candidates AS (
    SELECT
        c.chunk_id,
        c.doc_sha256,
        c.embedding
    FROM omega_library_old.chunks c
    WHERE query_embedding IS NOT NULL
      AND c.embedding IS NOT NULL
      AND (expected_model IS NULL OR c.embedding_model = expected_model)
      AND (corpus_filter IS NULL OR c.corpus = corpus_filter)
      AND (section_filter IS NULL OR c.section = section_filter)
    ORDER BY binary_quantize(c.embedding)::bit(384) <~> binary_quantize(query_embedding)
    LIMIT GREATEST(candidate_pool, match_count * 6)
),
vec AS (
    SELECT
        ac.chunk_id,
        (ac.embedding <=> query_embedding)::double precision AS dist,
        ROW_NUMBER() OVER (
            ORDER BY ac.embedding <=> query_embedding ASC, ac.chunk_id ASC
        ) AS rnk
    FROM ann_candidates ac
    ORDER BY ac.embedding <=> query_embedding ASC, ac.chunk_id ASC
    LIMIT GREATEST(match_count * 2, 1)
),
fts AS (
    SELECT
        c.chunk_id,
        ROW_NUMBER() OVER (
            ORDER BY ts_rank_cd(c.fts_doc, websearch_to_tsquery('english', query_text)) DESC, c.chunk_id ASC
        ) AS rnk
    FROM omega_library_old.chunks c
    WHERE NULLIF(btrim(coalesce(query_text, '')), '') IS NOT NULL
      AND btrim(query_text) <> '*'
      AND (corpus_filter IS NULL OR c.corpus = corpus_filter)
      AND (section_filter IS NULL OR c.section = section_filter)
      AND c.fts_doc @@ websearch_to_tsquery('english', query_text)
    ORDER BY ts_rank_cd(c.fts_doc, websearch_to_tsquery('english', query_text)) DESC, c.chunk_id ASC
    LIMIT GREATEST(match_count * 2, 1)
),
combined AS (
    SELECT
        COALESCE(fts.chunk_id, vec.chunk_id) AS cid,
        COALESCE(1.0 / (rrf_k + fts.rnk), 0.0) + COALESCE(1.0 / (rrf_k + vec.rnk), 0.0) AS score,
        vec.dist AS cosine_dist
    FROM fts
    FULL OUTER JOIN vec ON fts.chunk_id = vec.chunk_id
)
SELECT
    c.chunk_id,
    c.doc_sha256,
    c.corpus,
    c.section,
    d.rel_path,
    d.title,
    c.chunk_ordinal,
    c.word_count,
    combined.score AS rrf_score,
    combined.cosine_dist,
    left(c.text, 500) AS text_preview
FROM combined
JOIN omega_library_old.chunks c ON c.chunk_id = combined.cid
JOIN omega_library_old.documents d ON d.doc_sha256 = c.doc_sha256
ORDER BY combined.score DESC, c.chunk_id ASC
LIMIT GREATEST(match_count, 0);
$$;
