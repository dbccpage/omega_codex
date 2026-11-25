-- =============================================================================
-- Omega Codex · Research Memory & Inference Hypergraph Schema (PostgreSQL / Supabase)
-- =============================================================================
-- Designed for Supabase Free Tier (< 500 MB PostgreSQL allowance) + Local SQLite Parity.
-- Preserves:
--   1. Dedicated schema (`omega_memory`) with explicit Row-Level Security (RLS) and role grants
--   2. Multi-snapshot versioned composite keys:
--      - `inference_steps` keyed by `(step_id, conclusion_version)` with `grouping_origin`
--      - `step_premises` referencing both `inference_steps(step_id, conclusion_version)`
--        AND `claim_versions(claim_id, claim_version)` so nonexistent premise versions are rejected
--      - `claim_version_terms` join table binding `(claim_id, claim_version)` to `(term_id, term_version)`
--      - `motivation_links` separated from deductive `inference_steps`
--   3. Honest verification types (`reported_by_source`, `rust_check_registered`, `execution_recorded`,
--      `numerically_tested`, `independently_replayed`, `formally_checked`, `human_reviewed`)
--      kept separate from automated `tripartite_classification`
--   4. Immutable content-addressed storage objects (`papers/<sha256>.pdf`, `receipts/<sha256>.json`)
--   5. Snapshot-pinned Hybrid Full-Text Search (`tsvector` + GIN) + Semantic Vector Search (`pgvector` + RRF)
--      defaulting to the latest published snapshot when `target_version IS NULL`
-- =============================================================================

CREATE EXTENSION IF NOT EXISTS vector;

CREATE SCHEMA IF NOT EXISTS omega_memory;
SET search_path TO omega_memory, public;

-- 1. Snapshots (Git revision anchors)
CREATE TABLE IF NOT EXISTS omega_memory.snapshots (
    snapshot_revision TEXT PRIMARY KEY,
    declared_input_scope TEXT NOT NULL,
    total_cards INTEGER NOT NULL DEFAULT 0,
    total_sections INTEGER NOT NULL DEFAULT 0,
    total_chunks INTEGER NOT NULL DEFAULT 0,
    is_published BOOLEAN NOT NULL DEFAULT TRUE,
    created_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
);

-- 2. Immutable Storage Objects (Supabase Storage / Cloudflare R2 / Local CAS)
-- Supabase S3 does not version objects and DB backups store metadata only;
-- every object is keyed by its immutable SHA-256 (e.g. papers/<sha256>.pdf).
CREATE TABLE IF NOT EXISTS omega_memory.storage_objects (
    object_sha256 TEXT PRIMARY KEY,
    storage_key TEXT NOT NULL UNIQUE, -- e.g. 'papers/<sha256>.pdf' or 'receipts/<sha256>.json'
    original_path TEXT NOT NULL,
    media_type TEXT NOT NULL,
    size_bytes BIGINT NOT NULL,
    source_category TEXT NOT NULL,
    independent_mirror_uri TEXT,
    created_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
);

-- 3. Term Versions (Explicit agreement contracts / holds_on definitions)
CREATE TABLE IF NOT EXISTS omega_memory.term_versions (
    term_id TEXT NOT NULL,
    term_version TEXT NOT NULL REFERENCES omega_memory.snapshots(snapshot_revision) ON DELETE CASCADE,
    defining_claim_id TEXT,
    title TEXT NOT NULL,
    definition_statement TEXT NOT NULL,
    scope_notes TEXT,
    content_sha256 TEXT NOT NULL,
    PRIMARY KEY (term_id, term_version)
);

-- 4. Claim Versions (Layer-2 Compact Result Cards)
CREATE TABLE IF NOT EXISTS omega_memory.claim_versions (
    claim_id TEXT NOT NULL,
    claim_version TEXT NOT NULL REFERENCES omega_memory.snapshots(snapshot_revision) ON DELETE CASCADE,
    code TEXT NOT NULL,
    title TEXT NOT NULL,
    layer TEXT NOT NULL,
    bucket TEXT NOT NULL,
    status_detail TEXT NOT NULL,
    effective_status TEXT NOT NULL, -- ESTABLISHED, DERIVED_CONDITIONALLY, DISCHARGED, PRICED_OPEN, OPEN, SUPPLIED_TERMS, QUARANTINED_UNVERIFIED
    tripartite_classification TEXT NOT NULL DEFAULT 'UNCLASSIFIED',
    human_reviewed BOOLEAN NOT NULL DEFAULT FALSE,
    human_review_record JSONB,
    verification_types TEXT[] NOT NULL DEFAULT '{}',
    evidence_state JSONB NOT NULL DEFAULT '{}'::jsonb,
    statement TEXT NOT NULL,
    holds_on TEXT[] NOT NULL DEFAULT '{}',
    defines_terms TEXT[] NOT NULL DEFAULT '{}',
    discharged_by TEXT[] NOT NULL DEFAULT '{}',
    lean_module TEXT,
    lean_file TEXT,
    lean_theorems TEXT[] NOT NULL DEFAULT '{}',
    lean_receipt TEXT,
    rust_checks TEXT[] NOT NULL DEFAULT '{}',
    doc_refs TEXT[] NOT NULL DEFAULT '{}',
    receipt_binding_scope TEXT NOT NULL,
    counterexamples TEXT[] NOT NULL DEFAULT '{}',
    primary_subject_key TEXT,
    primary_subject_code TEXT,
    claim_role TEXT,
    descriptive_slug TEXT,
    subject_taxonomy JSONB,
    content_sha256 TEXT NOT NULL,
    fts_doc TSVECTOR GENERATED ALWAYS AS (
        setweight(to_tsvector('english', coalesce(claim_id, '') || ' ' || coalesce(code, '') || ' ' || coalesce(primary_subject_code, '') || ' ' || coalesce(descriptive_slug, '')), 'A') ||
        setweight(to_tsvector('english', coalesce(title, '')), 'A') ||
        setweight(to_tsvector('english', coalesce(statement, '')), 'B')
    ) STORED,
    embedding vector(384), -- Optional 384-dim FastEmbed vector (~7.3 MiB per 5,000 cards)
    PRIMARY KEY (claim_id, claim_version)
);

-- Idempotent upgrade migration for existing PostgreSQL / Supabase deployments created before subject taxonomy:
-- `CREATE TABLE IF NOT EXISTS` leaves an existing `claim_versions` relation unchanged, so add missing columns
-- and refresh `fts_doc` before creating indexes that reference `primary_subject_code` or `fts_doc`.
ALTER TABLE omega_memory.claim_versions ADD COLUMN IF NOT EXISTS primary_subject_key TEXT;
ALTER TABLE omega_memory.claim_versions ADD COLUMN IF NOT EXISTS primary_subject_code TEXT;
ALTER TABLE omega_memory.claim_versions ADD COLUMN IF NOT EXISTS claim_role TEXT;
ALTER TABLE omega_memory.claim_versions ADD COLUMN IF NOT EXISTS descriptive_slug TEXT;
ALTER TABLE omega_memory.claim_versions ADD COLUMN IF NOT EXISTS subject_taxonomy JSONB;

DO $$
DECLARE
    has_fts_col BOOLEAN;
    cur_fts_expr TEXT;
BEGIN
    SELECT EXISTS (
        SELECT 1
          FROM pg_attribute a
          JOIN pg_class c ON c.oid = a.attrelid
          JOIN pg_namespace n ON n.oid = c.relnamespace
         WHERE n.nspname = 'omega_memory'
           AND c.relname = 'claim_versions'
           AND a.attname = 'fts_doc'
           AND NOT a.attisdropped
    ) INTO has_fts_col;

    IF has_fts_col THEN
        SELECT pg_get_expr(d.adbin, d.adrelid)
          INTO cur_fts_expr
          FROM pg_attribute a
          JOIN pg_attrdef d ON d.adrelid = a.attrelid AND d.adnum = a.attnum
          JOIN pg_class c ON c.oid = a.attrelid
          JOIN pg_namespace n ON n.oid = c.relnamespace
         WHERE n.nspname = 'omega_memory'
           AND c.relname = 'claim_versions'
           AND a.attname = 'fts_doc'
           AND NOT a.attisdropped;

        IF cur_fts_expr IS NULL OR position('primary_subject_code' IN cur_fts_expr) = 0 THEN
            ALTER TABLE omega_memory.claim_versions DROP COLUMN fts_doc;
            has_fts_col := FALSE;
        END IF;
    END IF;

    IF NOT has_fts_col THEN
        ALTER TABLE omega_memory.claim_versions ADD COLUMN fts_doc TSVECTOR GENERATED ALWAYS AS (
            setweight(to_tsvector('english', coalesce(claim_id, '') || ' ' || coalesce(code, '') || ' ' || coalesce(primary_subject_code, '') || ' ' || coalesce(descriptive_slug, '')), 'A') ||
            setweight(to_tsvector('english', coalesce(title, '')), 'A') ||
            setweight(to_tsvector('english', coalesce(statement, '')), 'B')
        ) STORED;
    END IF;
END
$$;

CREATE INDEX IF NOT EXISTS idx_claim_versions_fts ON omega_memory.claim_versions USING GIN (fts_doc);
CREATE INDEX IF NOT EXISTS idx_claim_versions_status ON omega_memory.claim_versions (effective_status);
CREATE INDEX IF NOT EXISTS idx_claim_versions_ver_types ON omega_memory.claim_versions USING GIN (verification_types);
CREATE INDEX IF NOT EXISTS idx_claim_versions_subj_code ON omega_memory.claim_versions (primary_subject_code);

-- 4a. Controlled Subject Classifications (MSC2020, APS PhySH, PhilPapers)
CREATE TABLE IF NOT EXISTS omega_memory.claim_subjects (
    claim_id TEXT NOT NULL,
    claim_version TEXT NOT NULL,
    subject_role TEXT NOT NULL, -- 'primary' or 'secondary'
    subject_key TEXT NOT NULL,
    subject_system TEXT NOT NULL,
    subject_code TEXT NOT NULL,
    subject_label TEXT NOT NULL,
    PRIMARY KEY (claim_id, claim_version, subject_role, subject_key),
    FOREIGN KEY (claim_id, claim_version)
        REFERENCES omega_memory.claim_versions(claim_id, claim_version) ON DELETE CASCADE
);

CREATE INDEX IF NOT EXISTS idx_claim_subjects_key ON omega_memory.claim_subjects (subject_key, claim_version);
CREATE INDEX IF NOT EXISTS idx_claim_subjects_code ON omega_memory.claim_subjects (subject_code, claim_version);

-- 4b. Versioned Claim-to-Term Bindings (Referential integrity between claim_versions and term_versions)
CREATE TABLE IF NOT EXISTS omega_memory.claim_version_terms (
    claim_id TEXT NOT NULL,
    claim_version TEXT NOT NULL,
    term_id TEXT NOT NULL,
    term_version TEXT NOT NULL,
    term_role TEXT NOT NULL DEFAULT 'holds_on', -- 'holds_on' or 'defines_term'
    PRIMARY KEY (claim_id, claim_version, term_id, term_version, term_role),
    FOREIGN KEY (claim_id, claim_version)
        REFERENCES omega_memory.claim_versions(claim_id, claim_version) ON DELETE CASCADE,
    FOREIGN KEY (term_id, term_version)
        REFERENCES omega_memory.term_versions(term_id, term_version) ON DELETE CASCADE
);

CREATE INDEX IF NOT EXISTS idx_claim_version_terms_term ON omega_memory.claim_version_terms (term_id, term_version);

-- 5. Inference Steps & Jointly Required Step Premises (Hyperedges: T ∧ A ∧ B => C)
-- Keyed by (step_id, conclusion_version) so multiple snapshots can coexist in one database.
-- Multiple premises on the SAME (step_id, conclusion_version) are JOINTLY REQUIRED (conjunction).
-- Alternative derivations of the same conclusion are distinct step_ids.
CREATE TABLE IF NOT EXISTS omega_memory.inference_steps (
    step_id TEXT NOT NULL,
    conclusion_claim_id TEXT NOT NULL,
    conclusion_version TEXT NOT NULL,
    method TEXT NOT NULL, -- 'lean4_constructive_derivation', 'rust_executable_verification', 'edge_extends_to', 'stated_derivation'
    grouping_origin TEXT NOT NULL DEFAULT 'structural_dag_inferred', -- 'declared_derivation' vs 'structural_dag_inferred'
    applicable_terms TEXT[] NOT NULL DEFAULT '{}',
    verification_type TEXT NOT NULL,
    evidence_receipt_path TEXT,
    notes TEXT,
    PRIMARY KEY (step_id, conclusion_version),
    FOREIGN KEY (conclusion_claim_id, conclusion_version)
        REFERENCES omega_memory.claim_versions(claim_id, claim_version) ON DELETE CASCADE
);

CREATE INDEX IF NOT EXISTS idx_inference_steps_conc ON omega_memory.inference_steps (conclusion_claim_id, conclusion_version);

CREATE TABLE IF NOT EXISTS omega_memory.step_premises (
    step_id TEXT NOT NULL,
    conclusion_version TEXT NOT NULL,
    premise_claim_id TEXT NOT NULL,
    premise_version TEXT NOT NULL,
    edge_kind TEXT NOT NULL, -- 'derives', 'supplies_terms', 'extends_to', 'discharges'
    is_jointly_required BOOLEAN NOT NULL DEFAULT TRUE,
    premise_note TEXT,
    PRIMARY KEY (step_id, conclusion_version, premise_claim_id, premise_version, edge_kind),
    FOREIGN KEY (step_id, conclusion_version)
        REFERENCES omega_memory.inference_steps(step_id, conclusion_version) ON DELETE CASCADE,
    FOREIGN KEY (premise_claim_id, premise_version)
        REFERENCES omega_memory.claim_versions(claim_id, claim_version) ON DELETE CASCADE
);

CREATE INDEX IF NOT EXISTS idx_step_premises_premise ON omega_memory.step_premises (premise_claim_id, premise_version);

-- 5b. Non-Deductive Motivation Links (Separated from inference_steps)
CREATE TABLE IF NOT EXISTS omega_memory.motivation_links (
    from_claim_id TEXT NOT NULL,
    from_version TEXT NOT NULL,
    to_claim_id TEXT NOT NULL,
    to_version TEXT NOT NULL,
    link_kind TEXT NOT NULL DEFAULT 'motivates_bridge',
    note TEXT,
    PRIMARY KEY (from_claim_id, from_version, to_claim_id, to_version, link_kind),
    FOREIGN KEY (from_claim_id, from_version)
        REFERENCES omega_memory.claim_versions(claim_id, claim_version) ON DELETE CASCADE,
    FOREIGN KEY (to_claim_id, to_version)
        REFERENCES omega_memory.claim_versions(claim_id, claim_version) ON DELETE CASCADE
);

-- 6. Evidence Links (Source pointers to Git blobs, Lean theorems, Rust tests, or PDFs)
CREATE TABLE IF NOT EXISTS omega_memory.evidence_links (
    evidence_id TEXT NOT NULL,
    claim_id TEXT NOT NULL,
    claim_version TEXT NOT NULL,
    source_path TEXT NOT NULL,
    source_blob_sha256 TEXT,
    symbol_or_section TEXT,
    line_start INTEGER,
    line_end INTEGER,
    evidence_role TEXT NOT NULL, -- 'lean_proof', 'lean_receipt', 'rust_check', 'gated_receipt', 'derivation_prose'
    verification_type TEXT NOT NULL,
    PRIMARY KEY (evidence_id, claim_version),
    FOREIGN KEY (claim_id, claim_version)
        REFERENCES omega_memory.claim_versions(claim_id, claim_version) ON DELETE CASCADE
);

-- 7. Verification Runs (Typed receipts with explicit input binding scope)
CREATE TABLE IF NOT EXISTS omega_memory.verification_runs (
    run_id TEXT NOT NULL,
    claim_id TEXT NOT NULL,
    claim_version TEXT NOT NULL,
    verification_type TEXT NOT NULL,
    verification_mode TEXT NOT NULL,
    toolchain TEXT NOT NULL,
    receipt_path TEXT,
    receipt_sha256 TEXT,
    receipt_binding_scope TEXT NOT NULL,
    status TEXT NOT NULL,
    recorded_commit TEXT,
    PRIMARY KEY (run_id, claim_version),
    FOREIGN KEY (claim_id, claim_version)
        REFERENCES omega_memory.claim_versions(claim_id, claim_version) ON DELETE CASCADE
);

-- 8. Research Notes (Questions, hypotheses, counterexamples, rejected approaches, review decisions)
CREATE TABLE IF NOT EXISTS omega_memory.research_notes (
    note_id TEXT NOT NULL,
    claim_id TEXT NOT NULL,
    claim_version TEXT NOT NULL,
    note_kind TEXT NOT NULL,
    body TEXT NOT NULL,
    author_or_source TEXT NOT NULL,
    created_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
    PRIMARY KEY (note_id, claim_version),
    FOREIGN KEY (claim_id, claim_version)
        REFERENCES omega_memory.claim_versions(claim_id, claim_version) ON DELETE CASCADE
);

-- 9. Retrieval Chunks (Bounded passages with revision-independent embedding_text_sha256)
CREATE TABLE IF NOT EXISTS omega_memory.retrieval_chunks (
    chunk_id TEXT NOT NULL,
    snapshot_revision TEXT NOT NULL REFERENCES omega_memory.snapshots(snapshot_revision) ON DELETE CASCADE,
    parent_section_id TEXT NOT NULL,
    doc_id TEXT NOT NULL,
    chunk_ordinal INTEGER NOT NULL,
    total_chunks_in_section INTEGER NOT NULL,
    is_continuation BOOLEAN NOT NULL DEFAULT FALSE,
    continuation_of_chunk TEXT,
    source_path TEXT NOT NULL,
    source_blob_sha256 TEXT NOT NULL,
    source_category TEXT NOT NULL,
    role TEXT NOT NULL,
    edition TEXT NOT NULL,
    section_status TEXT NOT NULL,
    line_start INTEGER NOT NULL,
    line_end INTEGER NOT NULL,
    asserted_claims TEXT[] NOT NULL DEFAULT '{}',
    mentioned_claims TEXT[] NOT NULL DEFAULT '{}',
    holds_on TEXT[] NOT NULL DEFAULT '{}',
    word_count INTEGER NOT NULL,
    embedding_model_version TEXT NOT NULL DEFAULT 'none_lexical_only',
    embedding_text_sha256 TEXT NOT NULL, -- Revision-independent key for incremental embedding cache
    record_sha256 TEXT NOT NULL,
    raw_body TEXT NOT NULL DEFAULT '',
    text TEXT NOT NULL,
    fts_doc TSVECTOR GENERATED ALWAYS AS (
        to_tsvector('english', coalesce(text, ''))
    ) STORED,
    embedding vector(384),
    PRIMARY KEY (snapshot_revision, chunk_id)
);

CREATE INDEX IF NOT EXISTS idx_retrieval_chunks_fts ON omega_memory.retrieval_chunks USING GIN (fts_doc);
CREATE INDEX IF NOT EXISTS idx_retrieval_chunks_emb_sha ON omega_memory.retrieval_chunks (embedding_text_sha256);
CREATE INDEX IF NOT EXISTS idx_retrieval_chunks_asserted ON omega_memory.retrieval_chunks USING GIN (asserted_claims);

-- 10. Hybrid Reciprocal Rank Fusion (RRF) Search Function (Full-Text + pgvector)
-- Defaults to the latest published snapshot when target_version IS NULL so unversioned searches
-- never mix historical versions of the same claim.
CREATE OR REPLACE FUNCTION omega_memory.hybrid_search_claims(
    query_text TEXT,
    query_embedding vector(384) DEFAULT NULL,
    target_version TEXT DEFAULT NULL,
    match_count INT DEFAULT 10,
    rrf_k INT DEFAULT 60
)
RETURNS TABLE (
    claim_id TEXT,
    claim_version TEXT,
    title TEXT,
    effective_status TEXT,
    verification_types TEXT[],
    holds_on TEXT[],
    discharged_by TEXT[],
    rrf_score DOUBLE PRECISION
)
LANGUAGE sql STABLE
SET search_path = omega_memory, public
AS $$
WITH resolved_snapshot AS (
    SELECT COALESCE(
        target_version,
        (
            SELECT s.snapshot_revision
            FROM omega_memory.snapshots s
            WHERE s.is_published = TRUE
            ORDER BY s.created_at DESC, s.snapshot_revision DESC
            LIMIT 1
        )
    ) AS ver
),
fts AS (
    SELECT
        cv.claim_id,
        cv.claim_version,
        ROW_NUMBER() OVER (ORDER BY ts_rank_cd(cv.fts_doc, websearch_to_tsquery('english', query_text)) DESC) AS rnk
    FROM omega_memory.claim_versions cv
    CROSS JOIN resolved_snapshot rs
    WHERE cv.claim_version = rs.ver
      AND cv.fts_doc @@ websearch_to_tsquery('english', query_text)
    LIMIT match_count * 2
),
vec AS (
    SELECT
        cv.claim_id,
        cv.claim_version,
        ROW_NUMBER() OVER (ORDER BY cv.embedding <=> query_embedding) AS rnk
    FROM omega_memory.claim_versions cv
    CROSS JOIN resolved_snapshot rs
    WHERE query_embedding IS NOT NULL
      AND cv.embedding IS NOT NULL
      AND cv.claim_version = rs.ver
    ORDER BY cv.embedding <=> query_embedding
    LIMIT match_count * 2
),
combined AS (
    SELECT
        COALESCE(fts.claim_id, vec.claim_id) AS cid,
        COALESCE(fts.claim_version, vec.claim_version) AS cver,
        COALESCE(1.0 / (rrf_k + fts.rnk), 0.0) + COALESCE(1.0 / (rrf_k + vec.rnk), 0.0) AS score
    FROM fts
    FULL OUTER JOIN vec ON fts.claim_id = vec.claim_id AND fts.claim_version = vec.claim_version
)
SELECT
    cv.claim_id,
    cv.claim_version,
    cv.title,
    cv.effective_status,
    cv.verification_types,
    cv.holds_on,
    cv.discharged_by,
    combined.score AS rrf_score
FROM combined
JOIN omega_memory.claim_versions cv ON cv.claim_id = combined.cid AND cv.claim_version = combined.cver
ORDER BY combined.score DESC
LIMIT match_count;
$$;

-- =============================================================================
-- 11. Access Control & Row-Level Security (RLS) for Hosted Supabase Deployments
-- =============================================================================
-- Revoke ambient PUBLIC/anon write access; enable RLS on every table in omega_memory;
-- allow read-only SELECT to authenticated readers; restrict INSERT/UPDATE/DELETE to service_role.
REVOKE ALL ON SCHEMA omega_memory FROM PUBLIC;
REVOKE ALL ON ALL TABLES IN SCHEMA omega_memory FROM PUBLIC;

DO $$
BEGIN
    IF EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'anon') THEN
        EXECUTE 'REVOKE ALL ON SCHEMA omega_memory FROM anon';
        EXECUTE 'REVOKE ALL ON ALL TABLES IN SCHEMA omega_memory FROM anon';
    END IF;
    IF EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'authenticated') THEN
        EXECUTE 'GRANT USAGE ON SCHEMA omega_memory TO authenticated';
        EXECUTE 'GRANT SELECT ON ALL TABLES IN SCHEMA omega_memory TO authenticated';
        EXECUTE 'GRANT EXECUTE ON FUNCTION omega_memory.hybrid_search_claims(TEXT, vector, TEXT, INT, INT) TO authenticated';
    END IF;
    IF EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'service_role') THEN
        EXECUTE 'GRANT USAGE, CREATE ON SCHEMA omega_memory TO service_role';
        EXECUTE 'GRANT ALL PRIVILEGES ON ALL TABLES IN SCHEMA omega_memory TO service_role';
        EXECUTE 'GRANT EXECUTE ON FUNCTION omega_memory.hybrid_search_claims(TEXT, vector, TEXT, INT, INT) TO service_role';
    END IF;
END
$$;

ALTER TABLE omega_memory.snapshots ENABLE ROW LEVEL SECURITY;
ALTER TABLE omega_memory.storage_objects ENABLE ROW LEVEL SECURITY;
ALTER TABLE omega_memory.term_versions ENABLE ROW LEVEL SECURITY;
ALTER TABLE omega_memory.claim_versions ENABLE ROW LEVEL SECURITY;
ALTER TABLE omega_memory.claim_subjects ENABLE ROW LEVEL SECURITY;
ALTER TABLE omega_memory.claim_version_terms ENABLE ROW LEVEL SECURITY;
ALTER TABLE omega_memory.inference_steps ENABLE ROW LEVEL SECURITY;
ALTER TABLE omega_memory.step_premises ENABLE ROW LEVEL SECURITY;
ALTER TABLE omega_memory.motivation_links ENABLE ROW LEVEL SECURITY;
ALTER TABLE omega_memory.evidence_links ENABLE ROW LEVEL SECURITY;
ALTER TABLE omega_memory.verification_runs ENABLE ROW LEVEL SECURITY;
ALTER TABLE omega_memory.research_notes ENABLE ROW LEVEL SECURITY;
ALTER TABLE omega_memory.retrieval_chunks ENABLE ROW LEVEL SECURITY;

DO $$
DECLARE
    tbl TEXT;
BEGIN
    IF EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'authenticated') THEN
        FOREACH tbl IN ARRAY ARRAY[
            'snapshots',
            'storage_objects',
            'term_versions',
            'claim_versions',
            'claim_subjects',
            'claim_version_terms',
            'inference_steps',
            'step_premises',
            'motivation_links',
            'evidence_links',
            'verification_runs',
            'research_notes',
            'retrieval_chunks'
        ]
        LOOP
            EXECUTE format('DROP POLICY IF EXISTS authenticated_read_%I ON omega_memory.%I', tbl, tbl);
            EXECUTE format(
                'CREATE POLICY authenticated_read_%I ON omega_memory.%I FOR SELECT TO authenticated USING (true)',
                tbl,
                tbl
            );
        END LOOP;
    END IF;
END
$$;
