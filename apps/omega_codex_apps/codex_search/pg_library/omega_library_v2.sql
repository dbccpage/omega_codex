-- omega_library
-- One schema. Book number is the key. Text and vectors are separate relvars.
-- An unfinished embedding is a row in embed_job, not a null vector.
-- GIN and HNSW are built after the bulk load. See library_v2.build_gin and build_hnsw.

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
CREATE SCHEMA IF NOT EXISTS omega_library;

CREATE TABLE IF NOT EXISTS omega_library.work (
    book INTEGER PRIMARY KEY CHECK (book > 0),
    byte_sha TEXT NOT NULL,
    title TEXT NOT NULL,
    slug TEXT NOT NULL,
    kind TEXT NOT NULL CHECK (kind IN ('paper', 'lean', 'derivation')),
    floor_code TEXT NOT NULL,
    floor_name TEXT NOT NULL,
    rack_code TEXT NOT NULL,
    rack_name TEXT NOT NULL,
    shelf_code TEXT NOT NULL,
    shelf_name TEXT NOT NULL,
    filename TEXT NOT NULL UNIQUE,
    copy_ord INTEGER NOT NULL DEFAULT 1 CHECK (copy_ord >= 1),
    byte_size BIGINT NOT NULL CHECK (byte_size >= 0)
);

CREATE UNIQUE INDEX IF NOT EXISTS work_byte_copy
    ON omega_library.work (byte_sha, copy_ord);

CREATE TABLE IF NOT EXISTS omega_library.work_name (
    book INTEGER NOT NULL REFERENCES omega_library.work (book),
    name_kind TEXT NOT NULL CHECK (name_kind IN ('arxiv', 'path', 'dag', 'lib')),
    name TEXT NOT NULL,
    PRIMARY KEY (book, name_kind)
);

CREATE UNIQUE INDEX IF NOT EXISTS work_name_value
    ON omega_library.work_name (name_kind, name);

CREATE TABLE IF NOT EXISTS omega_library.text_body (
    text_sha TEXT PRIMARY KEY,
    body TEXT NOT NULL CHECK (length(body) > 0)
);

CREATE TABLE IF NOT EXISTS omega_library.span (
    span_id TEXT PRIMARY KEY,
    book INTEGER NOT NULL REFERENCES omega_library.work (book),
    ordinal INTEGER NOT NULL CHECK (ordinal >= 0),
    line_start INTEGER NOT NULL CHECK (line_start >= 1),
    line_end INTEGER NOT NULL CHECK (line_end >= line_start),
    text_sha TEXT NOT NULL REFERENCES omega_library.text_body (text_sha),
    word_count INTEGER NOT NULL CHECK (word_count > 0),
    UNIQUE (book, ordinal)
);

CREATE INDEX IF NOT EXISTS span_text ON omega_library.span (text_sha);
CREATE INDEX IF NOT EXISTS span_book ON omega_library.span (book, ordinal);

CREATE TABLE IF NOT EXISTS omega_library.model (
    model_id SMALLINT PRIMARY KEY CHECK (model_id > 0),
    model_name TEXT NOT NULL UNIQUE,
    dim INTEGER NOT NULL CHECK (dim = 384)
);

INSERT INTO omega_library.model (model_id, model_name, dim)
VALUES (1, 'BAAI/bge-small-en-v1.5', 384)
ON CONFLICT (model_id) DO NOTHING;

CREATE TABLE IF NOT EXISTS omega_library.embedding (
    text_sha TEXT NOT NULL REFERENCES omega_library.text_body (text_sha),
    model_id SMALLINT NOT NULL REFERENCES omega_library.model (model_id),
    vec halfvec(384) NOT NULL,
    PRIMARY KEY (text_sha, model_id)
);

CREATE TABLE IF NOT EXISTS omega_library.embed_job (
    text_sha TEXT PRIMARY KEY REFERENCES omega_library.text_body (text_sha)
);

CREATE TABLE IF NOT EXISTS omega_library.embed_claim (
    text_sha TEXT PRIMARY KEY REFERENCES omega_library.text_body (text_sha)
);

CREATE TABLE IF NOT EXISTS omega_library.neighbor (
    src_span TEXT NOT NULL REFERENCES omega_library.span (span_id),
    dst_span TEXT NOT NULL REFERENCES omega_library.span (span_id),
    model_id SMALLINT NOT NULL REFERENCES omega_library.model (model_id),
    PRIMARY KEY (src_span, dst_span, model_id),
    CHECK (src_span <> dst_span)
);

CREATE OR REPLACE VIEW omega_library.v_card AS
SELECT
    w.book,
    to_char(w.book, 'FM000000') AS book_label,
    'LIB-' || to_char(w.book, 'FM000000') AS lib_id,
    w.floor_code || '.' || w.rack_code || '.' || w.shelf_code || '.' || to_char(w.book, 'FM000000') AS call_number,
    w.kind,
    w.title,
    w.filename,
    w.floor_code,
    w.floor_name,
    w.rack_code,
    w.rack_name,
    w.shelf_code,
    w.shelf_name,
    s.span_id,
    s.ordinal,
    s.line_start,
    s.line_end,
    s.word_count
FROM omega_library.work w
JOIN omega_library.span s ON s.book = w.book;

CREATE OR REPLACE FUNCTION omega_library.search_lexical(q TEXT, lim INTEGER)
RETURNS TABLE (
    book INTEGER,
    title TEXT,
    span_id TEXT,
    line_start INTEGER,
    line_end INTEGER,
    filename TEXT,
    call_number TEXT,
    score REAL
)
LANGUAGE sql
STABLE
AS $$
    SELECT
        w.book,
        w.title,
        s.span_id,
        s.line_start,
        s.line_end,
        w.filename,
        w.floor_code || '.' || w.rack_code || '.' || w.shelf_code || '.' || to_char(w.book, 'FM000000'),
        ts_rank(to_tsvector('english', b.body), plainto_tsquery('english', q))::real
    FROM omega_library.text_body b
    JOIN omega_library.span s ON s.text_sha = b.text_sha
    JOIN omega_library.work w ON w.book = s.book
    WHERE to_tsvector('english', b.body) @@ plainto_tsquery('english', q)
    ORDER BY 8 DESC, w.book, s.ordinal
    LIMIT GREATEST(lim, 0);
$$;

CREATE OR REPLACE FUNCTION omega_library.search_semantic(qvec halfvec(384), lim INTEGER)
RETURNS TABLE (
    book INTEGER,
    title TEXT,
    span_id TEXT,
    line_start INTEGER,
    line_end INTEGER,
    filename TEXT,
    call_number TEXT,
    distance REAL
)
LANGUAGE sql
STABLE
AS $$
    SELECT
        w.book,
        w.title,
        s.span_id,
        s.line_start,
        s.line_end,
        w.filename,
        w.floor_code || '.' || w.rack_code || '.' || w.shelf_code || '.' || to_char(w.book, 'FM000000'),
        (e.vec <=> qvec)::real
    FROM omega_library.embedding e
    JOIN omega_library.span s ON s.text_sha = e.text_sha
    JOIN omega_library.work w ON w.book = s.book
    WHERE e.model_id = 1
    ORDER BY e.vec <=> qvec
    LIMIT GREATEST(lim, 0);
$$;

CREATE OR REPLACE FUNCTION omega_library.fetch_span(p_span TEXT)
RETURNS TABLE (
    book INTEGER,
    title TEXT,
    span_id TEXT,
    line_start INTEGER,
    line_end INTEGER,
    filename TEXT,
    body TEXT
)
LANGUAGE sql
STABLE
AS $$
    SELECT w.book, w.title, s.span_id, s.line_start, s.line_end, w.filename, b.body
    FROM omega_library.span s
    JOIN omega_library.work w ON w.book = s.book
    JOIN omega_library.text_body b ON b.text_sha = s.text_sha
    WHERE s.span_id = p_span;
$$;

CREATE OR REPLACE FUNCTION omega_library.intersect_span(p_span TEXT, lim INTEGER)
RETURNS TABLE (
    book INTEGER,
    title TEXT,
    span_id TEXT,
    line_start INTEGER,
    line_end INTEGER,
    filename TEXT,
    distance REAL
)
LANGUAGE sql
STABLE
AS $$
    SELECT
        w.book,
        w.title,
        s.span_id,
        s.line_start,
        s.line_end,
        w.filename,
        nn.dist::real
    FROM omega_library.span origin
    JOIN omega_library.embedding src
      ON src.text_sha = origin.text_sha AND src.model_id = 1
    JOIN LATERAL (
        SELECT e.text_sha, e.vec <=> src.vec AS dist
          FROM omega_library.embedding e
         WHERE e.model_id = 1
           AND e.text_sha <> origin.text_sha
         ORDER BY e.vec <=> src.vec
         LIMIT GREATEST(lim, 0) * 4
    ) nn ON true
    JOIN omega_library.span s ON s.text_sha = nn.text_sha AND s.book <> origin.book
    JOIN omega_library.work w ON w.book = s.book
    WHERE origin.span_id = p_span
    ORDER BY nn.dist
    LIMIT GREATEST(lim, 0);
$$;
