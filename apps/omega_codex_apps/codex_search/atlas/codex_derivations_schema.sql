-- =============================================================================
-- Omega Codex · Category-Theoretic Derivation Store Schema (`codex_derivations`)
-- =============================================================================
-- Design principles:
--   1. Strict Zero-NULL totality across every table column (`NOT NULL` everywhere)
--   2. Category-theoretic decomposition:
--        - Discrete domain catalogs (`category_catalog`, `artifact_type_catalog`,
--          `naming_status_catalog`, `section_kind_catalog`, `morphism_kind_catalog`,
--          `embedding_model_catalog`)
--        - Narrow hot object metadata (`derivation_object`) separated from TOAST
--          bodies and partitioned cleanly as a coproduct:
--            `derivation_text_body` (+) `derivation_binary_meta` -> `derivation_object`
--        - Explicit typed morphisms `Hom(A, B)`: `dag_morphism`,
--          `derivation_claim_morphism`, and `object_relocation_morphism`
--        - Content-addressed vector functor (`text_sha256 -> derivation_embedding`)
--   3. Zero triggers; GENERATED ALWAYS STORED `tsvector` + GIN + `jsonb_path_ops`
--      + HNSW `vector_cosine_ops` + covering B-tree indexes on all foreign keys
-- =============================================================================

CREATE EXTENSION IF NOT EXISTS vector;
CREATE EXTENSION IF NOT EXISTS btree_gist;

CREATE SCHEMA IF NOT EXISTS codex_derivations;

-- -----------------------------------------------------------------------------
-- 1. Closed Domain Catalogs (Finite Discrete Categories / Total Codomains)
-- -----------------------------------------------------------------------------

CREATE TABLE IF NOT EXISTS codex_derivations.category_catalog (
    category_code TEXT PRIMARY KEY CHECK (category_code ~ '^[a-z0-9_]+$'),
    folder_role TEXT NOT NULL CHECK (
        folder_role IN ('root', 'stage', 'obligation', 'support', 'review', 'archive')
    ),
    display_title TEXT NOT NULL CHECK (display_title <> ''),
    stage_order INTEGER NOT NULL CHECK (stage_order >= 0),
    source_folder TEXT NOT NULL CHECK (source_folder <> '' AND POSITION('..' IN source_folder) = 0)
);

CREATE TABLE IF NOT EXISTS codex_derivations.artifact_type_catalog (
    artifact_type_code TEXT PRIMARY KEY CHECK (artifact_type_code ~ '^[a-z0-9_]+$'),
    media_class TEXT NOT NULL CHECK (media_class IN ('text', 'binary')),
    description TEXT NOT NULL CHECK (description <> '')
);

INSERT INTO codex_derivations.artifact_type_catalog (artifact_type_code, media_class, description) VALUES
    ('claim_prose', 'text', 'Canonical claim derivation Markdown (der_/owe_/img_/tfq_)'),
    ('topic_readme', 'text', 'Folder or packet entry README.md'),
    ('claim_ledger', 'text', 'Structured CLAIM_LEDGER.md registry'),
    ('general_prose', 'text', 'Expository Markdown outside single-claim canonical naming'),
    ('lean_receipt', 'text', 'Lean verification JSON receipt under lean_receipts/ or similar'),
    ('rust_receipt', 'text', 'Rust gated execution JSON receipt'),
    ('audit_record', 'text', 'Structured JSON/YAML audit, census, or review record'),
    ('structured_data', 'text', 'General JSON/JSONL/YAML structured data'),
    ('table_data', 'text', 'Delimited CSV/TSV table data'),
    ('source_code', 'text', 'Python, Rust, SQL, or helper source script'),
    ('config_manifest', 'text', 'TOML, INI, lock, or grammar configuration'),
    ('figure_asset', 'text', 'SVG diagram or figure source'),
    ('binary_image', 'binary', 'Raster image asset (PNG)'),
    ('document_pdf', 'binary', 'PDF artifact'),
    ('log_trace', 'text', 'Text log, output trace, or patch file'),
    ('archive_blob', 'binary', 'Compressed archive or firmware/SAT binary artifact'),
    ('control_file', 'text', 'Repository control file (.gitattributes, .gitkeep)'),
    ('plain_text', 'text', 'Plain text note or witness output')
ON CONFLICT (artifact_type_code) DO UPDATE SET
    media_class = EXCLUDED.media_class,
    description = EXCLUDED.description;

CREATE TABLE IF NOT EXISTS codex_derivations.naming_status_catalog (
    naming_status_code TEXT PRIMARY KEY CHECK (naming_status_code ~ '^[a-z0-9_]+$'),
    description TEXT NOT NULL CHECK (description <> '')
);

INSERT INTO codex_derivations.naming_status_catalog (naming_status_code, description) VALUES
    ('canonical_claim_md', 'Matches (der|owe|img|tfq)_<id>_<snake_slug>.md'),
    ('canonical_special', 'Standard README.md, CLAIM_LEDGER.md, .gitattributes, or .gitkeep'),
    ('canonical_snake_case', 'Valid ASCII lower_snake_case stem and declared extension'),
    ('legacy_nonconforming', 'Retained historical/legacy path needing alias normalization in DB')
ON CONFLICT (naming_status_code) DO UPDATE SET
    description = EXCLUDED.description;

CREATE TABLE IF NOT EXISTS codex_derivations.section_kind_catalog (
    section_kind_code TEXT PRIMARY KEY CHECK (section_kind_code ~ '^[a-z0-9_]+$'),
    description TEXT NOT NULL CHECK (description <> '')
);

INSERT INTO codex_derivations.section_kind_catalog (section_kind_code, description) VALUES
    ('five_field_claim', 'Canonical five-field derivation claim section'),
    ('countermodel', 'Explicit countermodel witness block'),
    ('obstruction', 'Explicit obstructs statement naming the defeated inference'),
    ('heading_section', 'Markdown heading section'),
    ('full_document', 'Whole-document text fallback section'),
    ('json_receipt', 'Parsed JSON verification receipt summary'),
    ('ledger_entry', 'Claim ledger or tabular entry')
ON CONFLICT (section_kind_code) DO UPDATE SET
    description = EXCLUDED.description;

CREATE TABLE IF NOT EXISTS codex_derivations.morphism_kind_catalog (
    morphism_kind TEXT PRIMARY KEY CHECK (morphism_kind ~ '^[a-z0-9_]+$'),
    is_deductive BOOLEAN NOT NULL,
    description TEXT NOT NULL CHECK (description <> '')
);

INSERT INTO codex_derivations.morphism_kind_catalog (morphism_kind, is_deductive, description) VALUES
    ('derives', TRUE, 'Direct derivational step between DAG claims'),
    ('supplies_terms', TRUE, 'Supplies declared Terms held by target claim'),
    ('extends_to', TRUE, 'Extends an existing result or structure to downstream claim'),
    ('discharges', TRUE, 'Discharges an obligation claim'),
    ('motivates_bridge', FALSE, 'Non-deductive motivation or cross-domain bridge'),
    ('owns_claim', FALSE, 'Canonical derivation prose owning a DAG claim ID'),
    ('receipt_for_claim', FALSE, 'Verification receipt bound to a DAG claim ID'),
    ('cites_claim', FALSE, 'Derivation artifact referencing a DAG claim ID'),
    ('ledger_mentions_claim', FALSE, 'Ledger, audit, or index mentioning a DAG claim ID'),
    ('relocated_from', FALSE, 'Historical path relocated to canonical derivation object')
ON CONFLICT (morphism_kind) DO UPDATE SET
    is_deductive = EXCLUDED.is_deductive,
    description = EXCLUDED.description;

CREATE TABLE IF NOT EXISTS codex_derivations.embedding_model_catalog (
    model_code TEXT PRIMARY KEY CHECK (model_code <> ''),
    dimensions INTEGER NOT NULL CHECK (dimensions = 384),
    description TEXT NOT NULL CHECK (description <> '')
);

INSERT INTO codex_derivations.embedding_model_catalog (model_code, dimensions, description) VALUES
    ('fastembed-bge-small-en-v1.5', 384, 'Default 384-dimensional local FastEmbed cosine space')
ON CONFLICT (model_code) DO UPDATE SET
    dimensions = EXCLUDED.dimensions,
    description = EXCLUDED.description;

-- -----------------------------------------------------------------------------
-- 2. Objects Ob(C): Narrow Hot Metadata + Disjoint Text/Binary Coproducts
-- -----------------------------------------------------------------------------

CREATE TABLE IF NOT EXISTS codex_derivations.derivation_object (
    object_id UUID PRIMARY KEY,
    canonical_code TEXT NOT NULL UNIQUE CHECK (canonical_code ~ '^DRV-[A-Z0-9-]+$'),
    rel_path TEXT NOT NULL UNIQUE CHECK (rel_path <> '' AND POSITION('..' IN rel_path) = 0),
    normalized_slug TEXT NOT NULL CHECK (normalized_slug ~ '^[a-z0-9][a-z0-9_./-]*$'),
    file_extension TEXT NOT NULL CHECK (file_extension <> ''),
    category_code TEXT NOT NULL REFERENCES codex_derivations.category_catalog(category_code),
    artifact_type_code TEXT NOT NULL REFERENCES codex_derivations.artifact_type_catalog(artifact_type_code),
    naming_status_code TEXT NOT NULL REFERENCES codex_derivations.naming_status_catalog(naming_status_code),
    content_sha256 CHAR(64) NOT NULL CHECK (content_sha256 ~ '^[0-9a-f]{64}$'),
    byte_size BIGINT NOT NULL CHECK (byte_size >= 0),
    ingested_revision TEXT NOT NULL CHECK (ingested_revision ~ '^[0-9a-f]{40}$'),
    ingested_at TIMESTAMPTZ NOT NULL DEFAULT now()
) WITH (fillfactor = 90);

CREATE INDEX IF NOT EXISTS ix_derivation_object_cat_type
    ON codex_derivations.derivation_object (category_code, artifact_type_code)
    INCLUDE (canonical_code, rel_path, naming_status_code, byte_size);

CREATE INDEX IF NOT EXISTS ix_derivation_object_type
    ON codex_derivations.derivation_object (artifact_type_code, category_code);

CREATE INDEX IF NOT EXISTS ix_derivation_object_naming
    ON codex_derivations.derivation_object (naming_status_code)
    INCLUDE (rel_path, category_code);

CREATE INDEX IF NOT EXISTS ix_derivation_object_sha256
    ON codex_derivations.derivation_object (content_sha256)
    INCLUDE (object_id, rel_path);

CREATE INDEX IF NOT EXISTS ix_derivation_object_slug
    ON codex_derivations.derivation_object (normalized_slug)
    INCLUDE (object_id, canonical_code, rel_path);

-- Monomorphic text coproduct branch (only UTF-8 text artifacts; zero NULL body_text)
CREATE TABLE IF NOT EXISTS codex_derivations.derivation_text_body (
    object_id UUID PRIMARY KEY REFERENCES codex_derivations.derivation_object(object_id) ON DELETE CASCADE,
    title TEXT NOT NULL,
    line_count INTEGER NOT NULL CHECK (line_count >= 0),
    body_text TEXT NOT NULL,
    body_truncated BOOLEAN NOT NULL DEFAULT FALSE,
    metadata_jsonb JSONB NOT NULL DEFAULT '{}'::jsonb,
    fts_doc TSVECTOR GENERATED ALWAYS AS (
        setweight(to_tsvector('english', title), 'A') ||
        setweight(to_tsvector('english', body_text), 'B')
    ) STORED NOT NULL
);

CREATE INDEX IF NOT EXISTS ix_derivation_text_body_fts
    ON codex_derivations.derivation_text_body USING GIN (fts_doc);

CREATE INDEX IF NOT EXISTS ix_derivation_text_body_meta_gin
    ON codex_derivations.derivation_text_body USING GIN (metadata_jsonb jsonb_path_ops);

-- Disjoint binary coproduct branch (binary files: PDF, PNG, GZ, SAT binary)
CREATE TABLE IF NOT EXISTS codex_derivations.derivation_binary_meta (
    object_id UUID PRIMARY KEY REFERENCES codex_derivations.derivation_object(object_id) ON DELETE CASCADE,
    mime_type TEXT NOT NULL CHECK (mime_type <> ''),
    compression_kind TEXT NOT NULL CHECK (compression_kind IN ('none', 'gzip', 'zip', 'other'))
);

-- Structured sections & countermodels extracted from text derivations
CREATE TABLE IF NOT EXISTS codex_derivations.derivation_section (
    section_id UUID PRIMARY KEY,
    object_id UUID NOT NULL REFERENCES codex_derivations.derivation_text_body(object_id) ON DELETE CASCADE,
    section_ordinal INTEGER NOT NULL CHECK (section_ordinal >= 0),
    section_kind_code TEXT NOT NULL REFERENCES codex_derivations.section_kind_catalog(section_kind_code),
    heading TEXT NOT NULL,
    start_line INTEGER NOT NULL CHECK (start_line >= 1),
    end_line INTEGER NOT NULL CHECK (end_line >= start_line),
    section_text TEXT NOT NULL,
    text_sha256 CHAR(64) NOT NULL CHECK (text_sha256 ~ '^[0-9a-f]{64}$'),
    fts_doc TSVECTOR GENERATED ALWAYS AS (
        setweight(to_tsvector('english', heading), 'A') ||
        setweight(to_tsvector('english', section_text), 'B')
    ) STORED NOT NULL,
    UNIQUE (object_id, section_ordinal)
);

CREATE INDEX IF NOT EXISTS ix_derivation_section_fts
    ON codex_derivations.derivation_section USING GIN (fts_doc);

CREATE INDEX IF NOT EXISTS ix_derivation_section_text_sha
    ON codex_derivations.derivation_section (text_sha256)
    INCLUDE (object_id, heading, start_line, end_line);

CREATE INDEX IF NOT EXISTS ix_derivation_section_kind
    ON codex_derivations.derivation_section (section_kind_code, object_id);

-- Content-addressed pgvector(384) store decoupled from mutable filesystem paths
CREATE TABLE IF NOT EXISTS codex_derivations.derivation_embedding (
    text_sha256 CHAR(64) NOT NULL CHECK (text_sha256 ~ '^[0-9a-f]{64}$'),
    model_code TEXT NOT NULL REFERENCES codex_derivations.embedding_model_catalog(model_code),
    embedding public.vector(384) NOT NULL,
    created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
    PRIMARY KEY (text_sha256, model_code)
);

CREATE INDEX IF NOT EXISTS ix_derivation_embedding_hnsw
    ON codex_derivations.derivation_embedding
    USING hnsw (embedding public.vector_cosine_ops)
    WITH (m = 16, ef_construction = 64);

CREATE INDEX IF NOT EXISTS ix_derivation_embedding_model
    ON codex_derivations.derivation_embedding (model_code);

-- Canonical DAG Claim Objects Ob_claim(C)
CREATE TABLE IF NOT EXISTS codex_derivations.dag_claim_object (
    claim_id TEXT PRIMARY KEY CHECK (claim_id ~ '^[A-Z]+-[A-Za-z0-9._-]+$'),
    bucket_code TEXT NOT NULL CHECK (bucket_code IN ('DERIVED', 'OWED', 'IMAGINED')),
    status_detail TEXT NOT NULL CHECK (status_detail <> ''),
    layer_code TEXT NOT NULL CHECK (layer_code <> ''),
    title TEXT NOT NULL,
    statement TEXT NOT NULL,
    statement_sha256 CHAR(64) NOT NULL CHECK (statement_sha256 ~ '^[0-9a-f]{64}$'),
    fts_doc TSVECTOR GENERATED ALWAYS AS (
        setweight(to_tsvector('english', claim_id || ' ' || title), 'A') ||
        setweight(to_tsvector('english', statement), 'B')
    ) STORED NOT NULL
) WITH (fillfactor = 90);

CREATE INDEX IF NOT EXISTS ix_dag_claim_object_fts
    ON codex_derivations.dag_claim_object USING GIN (fts_doc);

CREATE INDEX IF NOT EXISTS ix_dag_claim_object_bucket_layer
    ON codex_derivations.dag_claim_object (bucket_code, layer_code)
    INCLUDE (status_detail, title);

-- -----------------------------------------------------------------------------
-- 3. Morphisms Hom(A, B): Total Foreign-Key-Indexed Categorical Relations
-- -----------------------------------------------------------------------------

CREATE TABLE IF NOT EXISTS codex_derivations.dag_morphism (
    morphism_id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    source_claim_id TEXT NOT NULL REFERENCES codex_derivations.dag_claim_object(claim_id) ON DELETE CASCADE,
    target_claim_id TEXT NOT NULL REFERENCES codex_derivations.dag_claim_object(claim_id) ON DELETE CASCADE,
    morphism_kind TEXT NOT NULL REFERENCES codex_derivations.morphism_kind_catalog(morphism_kind),
    is_deductive BOOLEAN NOT NULL,
    edge_note TEXT NOT NULL DEFAULT '',
    CHECK (source_claim_id <> target_claim_id),
    UNIQUE (source_claim_id, morphism_kind, target_claim_id)
);

CREATE INDEX IF NOT EXISTS ix_dag_morphism_target_kind
    ON codex_derivations.dag_morphism (target_claim_id, morphism_kind)
    INCLUDE (source_claim_id, is_deductive);

CREATE INDEX IF NOT EXISTS ix_dag_morphism_kind
    ON codex_derivations.dag_morphism (morphism_kind, is_deductive);

CREATE TABLE IF NOT EXISTS codex_derivations.derivation_claim_morphism (
    object_id UUID NOT NULL REFERENCES codex_derivations.derivation_object(object_id) ON DELETE CASCADE,
    claim_id TEXT NOT NULL REFERENCES codex_derivations.dag_claim_object(claim_id) ON DELETE CASCADE,
    morphism_kind TEXT NOT NULL REFERENCES codex_derivations.morphism_kind_catalog(morphism_kind),
    PRIMARY KEY (object_id, claim_id, morphism_kind)
);

CREATE INDEX IF NOT EXISTS ix_derivation_claim_morphism_claim
    ON codex_derivations.derivation_claim_morphism (claim_id, morphism_kind)
    INCLUDE (object_id);

CREATE INDEX IF NOT EXISTS ix_derivation_claim_morphism_kind
    ON codex_derivations.derivation_claim_morphism (morphism_kind);

CREATE TABLE IF NOT EXISTS codex_derivations.object_relocation_morphism (
    old_rel_path TEXT PRIMARY KEY CHECK (old_rel_path <> ''),
    object_id UUID NOT NULL REFERENCES codex_derivations.derivation_object(object_id) ON DELETE CASCADE,
    recorded_at TIMESTAMPTZ NOT NULL DEFAULT now()
);

CREATE INDEX IF NOT EXISTS ix_object_relocation_object_id
    ON codex_derivations.object_relocation_morphism (object_id);

-- -----------------------------------------------------------------------------
-- 4. Fast Indexed Query & Hybrid Search Functions (Zero-NULL Signatures)
-- -----------------------------------------------------------------------------

CREATE OR REPLACE FUNCTION codex_derivations.search_text_derivations(
    p_query TEXT,
    p_category TEXT DEFAULT '',
    p_artifact_type TEXT DEFAULT '',
    p_limit INTEGER DEFAULT 20
)
RETURNS TABLE (
    object_id UUID,
    canonical_code TEXT,
    rel_path TEXT,
    category_code TEXT,
    artifact_type_code TEXT,
    title TEXT,
    rank REAL
)
LANGUAGE SQL
STABLE
AS $$
    WITH q AS (
        SELECT websearch_to_tsquery('english', p_query) AS tsq
    )
    SELECT
        o.object_id,
        o.canonical_code,
        o.rel_path,
        o.category_code,
        o.artifact_type_code,
        b.title,
        ts_rank_cd(b.fts_doc, q.tsq) AS rank
    FROM q
    JOIN codex_derivations.derivation_text_body AS b
      ON b.fts_doc @@ q.tsq
    JOIN codex_derivations.derivation_object AS o
      ON o.object_id = b.object_id
    WHERE (p_category = '' OR o.category_code = p_category)
      AND (p_artifact_type = '' OR o.artifact_type_code = p_artifact_type)
    ORDER BY rank DESC, o.canonical_code ASC
    LIMIT GREATEST(1, LEAST(p_limit, 200));
$$;

CREATE OR REPLACE FUNCTION codex_derivations.search_hybrid_sections(
    p_query TEXT,
    p_embedding public.vector(384),
    p_model_code TEXT DEFAULT 'fastembed-bge-small-en-v1.5',
    p_category TEXT DEFAULT '',
    p_limit INTEGER DEFAULT 20
)
RETURNS TABLE (
    section_id UUID,
    object_id UUID,
    canonical_code TEXT,
    rel_path TEXT,
    category_code TEXT,
    heading TEXT,
    start_line INTEGER,
    end_line INTEGER,
    rrf_score DOUBLE PRECISION
)
LANGUAGE SQL
STABLE
AS $$
    WITH q AS (
        SELECT websearch_to_tsquery('english', p_query) AS tsq
    ),
    fts_hits AS (
        SELECT
            s.section_id,
            ROW_NUMBER() OVER (ORDER BY ts_rank_cd(s.fts_doc, q.tsq) DESC, s.section_id) AS fts_rank
        FROM q
        JOIN codex_derivations.derivation_section AS s
          ON s.fts_doc @@ q.tsq
        JOIN codex_derivations.derivation_object AS o
          ON o.object_id = s.object_id
        WHERE p_category = '' OR o.category_code = p_category
        ORDER BY ts_rank_cd(s.fts_doc, q.tsq) DESC, s.section_id
        LIMIT GREATEST(40, LEAST(p_limit * 4, 400))
    ),
    vec_hits AS (
        SELECT
            s.section_id,
            ROW_NUMBER() OVER (ORDER BY e.embedding <=> p_embedding, s.section_id) AS vec_rank
        FROM codex_derivations.derivation_embedding AS e
        JOIN codex_derivations.derivation_section AS s
          ON s.text_sha256 = e.text_sha256
        JOIN codex_derivations.derivation_object AS o
          ON o.object_id = s.object_id
        WHERE e.model_code = p_model_code
          AND (p_category = '' OR o.category_code = p_category)
        ORDER BY e.embedding <=> p_embedding, s.section_id
        LIMIT GREATEST(40, LEAST(p_limit * 4, 400))
    ),
    fused AS (
        SELECT
            COALESCE(f.section_id, v.section_id) AS section_id,
            COALESCE(1.0::double precision / (60.0 + f.fts_rank), 0.0)
            + COALESCE(1.0::double precision / (60.0 + v.vec_rank), 0.0) AS rrf_score
        FROM fts_hits AS f
        FULL OUTER JOIN vec_hits AS v
          ON f.section_id = v.section_id
    )
    SELECT
        s.section_id,
        o.object_id,
        o.canonical_code,
        o.rel_path,
        o.category_code,
        s.heading,
        s.start_line,
        s.end_line,
        fused.rrf_score
    FROM fused
    JOIN codex_derivations.derivation_section AS s
      ON s.section_id = fused.section_id
    JOIN codex_derivations.derivation_object AS o
      ON o.object_id = s.object_id
    ORDER BY fused.rrf_score DESC, o.canonical_code ASC, s.section_ordinal ASC
    LIMIT GREATEST(1, LEAST(p_limit, 200));
$$;
