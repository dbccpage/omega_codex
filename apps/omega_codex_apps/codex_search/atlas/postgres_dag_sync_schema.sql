-- Additive support for direct, sealed Git DAG editions. No library tables change.
ALTER TABLE omega_memory.claim_versions ADD COLUMN IF NOT EXISTS card_json JSONB;
ALTER TABLE omega_memory.claim_versions ADD COLUMN IF NOT EXISTS packet_context JSONB;

CREATE TABLE IF NOT EXISTS omega_memory.claim_sections (
    snapshot_revision TEXT NOT NULL REFERENCES omega_memory.snapshots(snapshot_revision),
    section_id TEXT NOT NULL,
    source_path TEXT NOT NULL,
    section_json JSONB NOT NULL,
    PRIMARY KEY (snapshot_revision, section_id),
    CHECK (section_json->>'source_path' = source_path),
    CHECK (section_json->>'snapshot_revision' = snapshot_revision)
);
CREATE INDEX IF NOT EXISTS idx_claim_sections_source
    ON omega_memory.claim_sections (snapshot_revision, source_path);

CREATE TABLE IF NOT EXISTS omega_memory.dag_receipt_blobs (
    content_sha256 TEXT PRIMARY KEY CHECK (content_sha256 ~ '^[0-9a-f]{64}$'),
    body BYTEA NOT NULL CHECK (octet_length(body) <= 33554432),
    CHECK (encode(sha256(body), 'hex') = content_sha256)
);
CREATE TABLE IF NOT EXISTS omega_memory.dag_receipt_refs (
    snapshot_revision TEXT NOT NULL REFERENCES omega_memory.snapshots(snapshot_revision),
    source_path TEXT NOT NULL,
    content_sha256 TEXT NOT NULL REFERENCES omega_memory.dag_receipt_blobs(content_sha256),
    PRIMARY KEY (snapshot_revision, source_path)
);
CREATE TABLE IF NOT EXISTS omega_memory.git_dag_sync_manifests (
    snapshot_revision TEXT PRIMARY KEY REFERENCES omega_memory.snapshots(snapshot_revision),
    projection_version TEXT NOT NULL,
    input_sha256 TEXT NOT NULL CHECK (input_sha256 ~ '^[0-9a-f]{64}$'),
    projection_sha256 TEXT NOT NULL CHECK (projection_sha256 ~ '^[0-9a-f]{64}$'),
    database_sha256 TEXT NOT NULL CHECK (database_sha256 ~ '^[0-9a-f]{64}$'),
    studio_rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
    studio_sha256 TEXT NOT NULL CHECK (studio_sha256 ~ '^[0-9a-f]{64}$'),
    counts JSONB NOT NULL,
    recorded_at TIMESTAMPTZ NOT NULL DEFAULT now()
);
CREATE INDEX IF NOT EXISTS idx_dag_claim_content
    ON omega_memory.claim_versions (content_sha256) WHERE embedding IS NOT NULL;
CREATE INDEX IF NOT EXISTS idx_dag_edges_revision
    ON omega_memory.edge_transitions (snapshot_revision, edge_id);
