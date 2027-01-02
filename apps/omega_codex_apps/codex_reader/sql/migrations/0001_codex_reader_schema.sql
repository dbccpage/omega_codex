-- =============================================================================
-- Omega Codex Reader · Migration 0001: Core Schema & Atlas Tables
-- =============================================================================
-- Dedicated schema `codex_reader` (no pgvector / no 115k-chunk tables in v1).
-- Preserves PR 515 invariants: composite snapshot keys, term_versions,
-- deductive vs motivation edge separation, and atomic snapshot publishing.
-- =============================================================================

CREATE SCHEMA IF NOT EXISTS codex_reader;

-- 1. Snapshots (Git revision anchors; atomic publish pointer via is_published)
CREATE TABLE IF NOT EXISTS codex_reader.snapshots (
    snapshot_id BIGSERIAL PRIMARY KEY,
    git_revision TEXT NOT NULL UNIQUE,
    claim_map_revision TEXT,
    preferred_path_rule TEXT NOT NULL DEFAULT 'non_tfqm_shortest_lexicographic',
    is_published BOOLEAN NOT NULL DEFAULT FALSE,
    node_count INTEGER NOT NULL DEFAULT 0,
    edge_count INTEGER NOT NULL DEFAULT 0,
    file_count INTEGER NOT NULL DEFAULT 0,
    blob_uploaded_count INTEGER NOT NULL DEFAULT 0,
    blob_omitted_count INTEGER NOT NULL DEFAULT 0,
    created_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
);

CREATE UNIQUE INDEX IF NOT EXISTS uq_codex_reader_one_published_snapshot
    ON codex_reader.snapshots (is_published)
    WHERE is_published = TRUE;

-- 2. Terms Catalog (Agreement contracts / holds_on suppliers from dag.terms_catalog)
CREATE TABLE IF NOT EXISTS codex_reader.terms (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    term_name TEXT NOT NULL,
    supplier_claim_id TEXT NOT NULL,
    PRIMARY KEY (snapshot_id, term_name)
);

-- 3. Claims (Compact DAG claim cards with generated FTS vector)
CREATE TABLE IF NOT EXISTS codex_reader.claims (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    id TEXT NOT NULL,
    code TEXT NOT NULL,
    title TEXT NOT NULL,
    statement TEXT NOT NULL,
    bucket TEXT NOT NULL,
    status_detail TEXT NOT NULL,
    status_category TEXT NOT NULL,
    is_open_obligation BOOLEAN NOT NULL DEFAULT FALSE,
    layer TEXT NOT NULL DEFAULT '',
    place TEXT NOT NULL DEFAULT 'Unplaced',
    holds_on TEXT[] NOT NULL DEFAULT '{}',
    defines_terms TEXT[] NOT NULL DEFAULT '{}',
    statement_sha256 TEXT NOT NULL,
    metadata JSONB NOT NULL DEFAULT '{}'::jsonb,
    fts_doc TSVECTOR GENERATED ALWAYS AS (
        setweight(to_tsvector('english', coalesce(id, '') || ' ' || coalesce(code, '')), 'A') ||
        setweight(to_tsvector('english', coalesce(title, '')), 'A') ||
        setweight(to_tsvector('english', coalesce(statement, '')), 'B')
    ) STORED,
    PRIMARY KEY (snapshot_id, id)
);

CREATE INDEX IF NOT EXISTS idx_claims_fts ON codex_reader.claims USING GIN (fts_doc);
CREATE INDEX IF NOT EXISTS idx_claims_bucket_status ON codex_reader.claims (snapshot_id, bucket, status_detail);
CREATE INDEX IF NOT EXISTS idx_claims_place ON codex_reader.claims (snapshot_id, place);
CREATE INDEX IF NOT EXISTS idx_claims_holds_on ON codex_reader.claims USING GIN (holds_on);

-- 4. Edges (Indexed at both endpoints; distinguishes deductive/terms vs motivates_bridge)
CREATE TABLE IF NOT EXISTS codex_reader.edges (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    edge_ordinal INTEGER NOT NULL,
    from_id TEXT NOT NULL,
    to_id TEXT NOT NULL,
    kind TEXT NOT NULL,
    is_deductive BOOLEAN NOT NULL DEFAULT TRUE,
    note TEXT NOT NULL DEFAULT '',
    PRIMARY KEY (snapshot_id, edge_ordinal),
    FOREIGN KEY (snapshot_id, from_id) REFERENCES codex_reader.claims(snapshot_id, id) ON DELETE CASCADE,
    FOREIGN KEY (snapshot_id, to_id) REFERENCES codex_reader.claims(snapshot_id, id) ON DELETE CASCADE
);

CREATE INDEX IF NOT EXISTS idx_edges_from ON codex_reader.edges (snapshot_id, from_id, kind);
CREATE INDEX IF NOT EXISTS idx_edges_to ON codex_reader.edges (snapshot_id, to_id, kind);

-- 5. Evidence (All 15 DAG artifact roles normalized through ACL)
CREATE TABLE IF NOT EXISTS codex_reader.evidence (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    evidence_ordinal INTEGER NOT NULL,
    claim_id TEXT NOT NULL,
    role TEXT NOT NULL,
    raw_ref TEXT NOT NULL,
    resolved_path TEXT,
    fragment TEXT,
    symbol TEXT,
    annotation TEXT,
    path_exists BOOLEAN NOT NULL DEFAULT FALSE,
    PRIMARY KEY (snapshot_id, evidence_ordinal),
    FOREIGN KEY (snapshot_id, claim_id) REFERENCES codex_reader.claims(snapshot_id, id) ON DELETE CASCADE
);

CREATE INDEX IF NOT EXISTS idx_evidence_claim ON codex_reader.evidence (snapshot_id, claim_id, role);
CREATE INDEX IF NOT EXISTS idx_evidence_path ON codex_reader.evidence (snapshot_id, resolved_path)
    WHERE resolved_path IS NOT NULL;

-- 6. Blobs (Content-addressed Git blobs shared across snapshots; bounded excerpt when > 256 KB)
CREATE TABLE IF NOT EXISTS codex_reader.blobs (
    git_blob TEXT PRIMARY KEY,
    byte_size BIGINT NOT NULL,
    content_type TEXT NOT NULL,
    storage_key TEXT,
    body_omitted BOOLEAN NOT NULL DEFAULT FALSE,
    head_excerpt TEXT,
    head_excerpt_lines INTEGER NOT NULL DEFAULT 0,
    created_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
);

-- 7. Tracked DAG Files (from derivation_files.tsv / git ls-tree + derivation_layout.tsv)
CREATE TABLE IF NOT EXISTS codex_reader.files (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    path TEXT NOT NULL,
    git_mode TEXT NOT NULL,
    git_blob TEXT NOT NULL,
    bytes BIGINT NOT NULL,
    topic TEXT NOT NULL,
    kind TEXT NOT NULL,
    preferred_path TEXT NOT NULL,
    same_blob_paths INTEGER NOT NULL DEFAULT 1,
    owner_ids TEXT[] NOT NULL DEFAULT '{}',
    previous_paths TEXT[] NOT NULL DEFAULT '{}',
    PRIMARY KEY (snapshot_id, path)
);

CREATE INDEX IF NOT EXISTS idx_files_blob ON codex_reader.files (snapshot_id, git_blob);
CREATE INDEX IF NOT EXISTS idx_files_owners ON codex_reader.files USING GIN (owner_ids);
CREATE INDEX IF NOT EXISTS idx_files_topic_kind ON codex_reader.files (snapshot_id, topic, kind);

-- 8. Rungs & Spine Metadata (from dag/codex_spine.json)
CREATE TABLE IF NOT EXISTS codex_reader.rungs (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    rung_key TEXT NOT NULL,
    rung_order INTEGER NOT NULL,
    name TEXT NOT NULL,
    about TEXT NOT NULL,
    exit_test TEXT NOT NULL,
    status TEXT NOT NULL,
    forced_summary TEXT NOT NULL DEFAULT '',
    admitted_summary TEXT NOT NULL DEFAULT '',
    missing_summary TEXT NOT NULL DEFAULT '',
    PRIMARY KEY (snapshot_id, rung_key)
);

-- 9. Reading Steps (from reconstruction_steps.tsv — preserves closure, priced steps, captions)
CREATE TABLE IF NOT EXISTS codex_reader.reading_steps (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    rung TEXT NOT NULL,
    step_in_rung INTEGER NOT NULL,
    dag_id TEXT NOT NULL,
    caption TEXT NOT NULL DEFAULT '',
    price_or_result_on_terms TEXT NOT NULL DEFAULT '',
    rung_section TEXT NOT NULL DEFAULT '',
    open_obligations_in_closure TEXT[] NOT NULL DEFAULT '{}',
    input_closure_dag_ids TEXT[] NOT NULL DEFAULT '{}',
    priced_intermediate_steps JSONB NOT NULL DEFAULT '[]'::jsonb,
    direct_terms_and_suppliers JSONB NOT NULL DEFAULT '[]'::jsonb,
    inherited_terms_and_suppliers JSONB NOT NULL DEFAULT '[]'::jsonb,
    ledger_gap TEXT NOT NULL DEFAULT '',
    remaining_obligation TEXT NOT NULL DEFAULT '',
    PRIMARY KEY (snapshot_id, rung, step_in_rung),
    UNIQUE (snapshot_id, dag_id),
    FOREIGN KEY (snapshot_id, dag_id) REFERENCES codex_reader.claims(snapshot_id, id) ON DELETE CASCADE
);

-- 10. Rung Micro-Steps (Absorbs reconstruction_{floor,distinction,succession,information}.tsv)
CREATE TABLE IF NOT EXISTS codex_reader.rung_micro_steps (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    rung TEXT NOT NULL,
    row_ordinal INTEGER NOT NULL,
    section TEXT NOT NULL,
    dag_id TEXT NOT NULL,
    step_in_record INTEGER NOT NULL,
    step_label TEXT NOT NULL,
    price TEXT NOT NULL,
    direct_terms TEXT NOT NULL DEFAULT '',
    dag_status TEXT NOT NULL DEFAULT '',
    PRIMARY KEY (snapshot_id, rung, row_ordinal)
);

-- 11. Open Obligations Queue (Absorbs reconstruction_open.tsv + all non-discharged OWED)
CREATE TABLE IF NOT EXISTS codex_reader.open_obligations (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    dag_id TEXT NOT NULL,
    place TEXT NOT NULL,
    place_group TEXT NOT NULL,
    dag_status TEXT NOT NULL,
    status_category TEXT NOT NULL,
    title TEXT NOT NULL,
    statement TEXT NOT NULL,
    source_documents TEXT[] NOT NULL DEFAULT '{}',
    local_followup TEXT NOT NULL DEFAULT '',
    PRIMARY KEY (snapshot_id, dag_id),
    FOREIGN KEY (snapshot_id, dag_id) REFERENCES codex_reader.claims(snapshot_id, id) ON DELETE CASCADE
);

CREATE INDEX IF NOT EXISTS idx_open_obligations_place ON codex_reader.open_obligations (snapshot_id, place_group, place);

-- 12. Claim Map Crosswalk & Atlas Passages (Absorbs atlas/atlas_claim_map.yaml)
CREATE TABLE IF NOT EXISTS codex_reader.claim_map_links (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    link_ordinal INTEGER NOT NULL,
    dag_id TEXT NOT NULL,
    ledger_claim_id TEXT NOT NULL,
    link_strength TEXT NOT NULL,
    ledger_status TEXT NOT NULL DEFAULT '',
    ledger_lines TEXT NOT NULL DEFAULT '',
    has_atlas_prose BOOLEAN NOT NULL DEFAULT FALSE,
    atlas_prose_lines INTEGER[] NOT NULL DEFAULT '{}',
    PRIMARY KEY (snapshot_id, link_ordinal)
);

CREATE INDEX IF NOT EXISTS idx_claim_map_dag ON codex_reader.claim_map_links (snapshot_id, dag_id);

CREATE TABLE IF NOT EXISTS codex_reader.atlas_passages (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    source_line INTEGER NOT NULL,
    heading TEXT NOT NULL DEFAULT '',
    body TEXT NOT NULL,
    PRIMARY KEY (snapshot_id, source_line)
);

-- 13. Atlas Monograph Sections (Absorbs atlas/atlas.md)
CREATE TABLE IF NOT EXISTS codex_reader.atlas_sections (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    section_ordinal INTEGER NOT NULL,
    level INTEGER NOT NULL,
    anchor TEXT NOT NULL,
    heading TEXT NOT NULL,
    line_start INTEGER NOT NULL,
    line_end INTEGER NOT NULL,
    body TEXT NOT NULL,
    referenced_ids TEXT[] NOT NULL DEFAULT '{}',
    fts_doc TSVECTOR GENERATED ALWAYS AS (
        setweight(to_tsvector('english', coalesce(heading, '')), 'A') ||
        setweight(to_tsvector('english', coalesce(body, '')), 'B')
    ) STORED,
    PRIMARY KEY (snapshot_id, section_ordinal)
);

CREATE INDEX IF NOT EXISTS idx_atlas_sections_fts ON codex_reader.atlas_sections USING GIN (fts_doc);

-- 14. Atlas Change Log (Absorbs atlas/atlas_change_log.md)
CREATE TABLE IF NOT EXISTS codex_reader.changelog_entries (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    entry_ordinal INTEGER NOT NULL,
    heading TEXT NOT NULL,
    line_start INTEGER NOT NULL,
    body TEXT NOT NULL,
    referenced_ids TEXT[] NOT NULL DEFAULT '{}',
    PRIMARY KEY (snapshot_id, entry_ordinal)
);

-- 15. Source Custody & Provenance (Absorbs atlas/PROVENANCE.json)
CREATE TABLE IF NOT EXISTS codex_reader.provenance_entries (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    entry_ordinal INTEGER NOT NULL,
    current_path TEXT NOT NULL,
    source_path TEXT NOT NULL DEFAULT '',
    sha256 TEXT NOT NULL DEFAULT '',
    size_bytes BIGINT NOT NULL DEFAULT 0,
    edited_after_copy BOOLEAN NOT NULL DEFAULT FALSE,
    category TEXT NOT NULL DEFAULT 'imported',
    PRIMARY KEY (snapshot_id, entry_ordinal)
);

CREATE INDEX IF NOT EXISTS idx_provenance_path ON codex_reader.provenance_entries (snapshot_id, current_path);

-- 16. TFQM Source Graph Records (Absorbs atlas/reconstruction_tfqm.tsv & tfqm_migration.md)
CREATE TABLE IF NOT EXISTS codex_reader.tfqm_records (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    record_ordinal INTEGER NOT NULL,
    source_revision TEXT NOT NULL,
    record_type TEXT NOT NULL,
    record_id TEXT NOT NULL,
    stage TEXT NOT NULL,
    status TEXT NOT NULL,
    joint_inputs TEXT[] NOT NULL DEFAULT '{}',
    output_id TEXT NOT NULL DEFAULT '',
    summary TEXT NOT NULL DEFAULT '',
    PRIMARY KEY (snapshot_id, record_ordinal)
);

CREATE INDEX IF NOT EXISTS idx_tfqm_stage_type ON codex_reader.tfqm_records (snapshot_id, stage, record_type);

-- 17. Wall Poster Assets (Absorbs reconstruction_*wall.{svg,pdf} & reconstruction_map.svg)
CREATE TABLE IF NOT EXISTS codex_reader.wall_assets (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    asset_key TEXT NOT NULL,
    title TEXT NOT NULL,
    rung TEXT,
    media_type TEXT NOT NULL,
    byte_size BIGINT NOT NULL,
    storage_key TEXT NOT NULL,
    PRIMARY KEY (snapshot_id, asset_key)
);

-- 18. Companion Corpus Docs (tfqm_migration.md, atlas/README.md)
CREATE TABLE IF NOT EXISTS codex_reader.corpus_docs (
    snapshot_id BIGINT NOT NULL REFERENCES codex_reader.snapshots(snapshot_id) ON DELETE CASCADE,
    doc_key TEXT NOT NULL,
    body TEXT NOT NULL,
    PRIMARY KEY (snapshot_id, doc_key)
);
