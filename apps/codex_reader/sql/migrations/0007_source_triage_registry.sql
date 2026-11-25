-- =============================================================================
-- Omega Codex Reader · Migration 0007: External Ingestion Source Triage Registry
-- =============================================================================
-- Additive, idempotent migration recording external source triage and CAS
-- deduplication metadata (`source_triage_registry`) with closed-door RLS.
-- =============================================================================

CREATE TABLE IF NOT EXISTS codex_reader.source_triage_registry (
    source_sha256 TEXT PRIMARY KEY,
    embedding_text_sha256 TEXT,
    source_name TEXT NOT NULL,
    storage_key TEXT NOT NULL,
    disposition TEXT NOT NULL DEFAULT 'CONTEXT_ONLY',
    note TEXT NOT NULL DEFAULT '',
    defect_notes JSONB NOT NULL DEFAULT '[]'::jsonb,
    defect_reproduced BOOLEAN NOT NULL DEFAULT FALSE,
    triage_metadata JSONB NOT NULL DEFAULT '{}'::jsonb,
    created_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
    updated_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
    CONSTRAINT chk_source_triage_disposition CHECK (
        disposition IN ('CONTEXT_ONLY', 'DEFECT_NOTE', 'ADMITTED_REFERENCE', 'QUARANTINED')
    )
);

CREATE INDEX IF NOT EXISTS idx_source_triage_embedding_sha
    ON codex_reader.source_triage_registry (embedding_text_sha256)
    WHERE embedding_text_sha256 IS NOT NULL;

CREATE INDEX IF NOT EXISTS idx_source_triage_disposition
    ON codex_reader.source_triage_registry (disposition);

REVOKE ALL ON TABLE codex_reader.source_triage_registry FROM PUBLIC;

ALTER TABLE codex_reader.source_triage_registry ENABLE ROW LEVEL SECURITY;

DO $$
BEGIN
    IF EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'anon') THEN
        EXECUTE 'REVOKE ALL ON TABLE codex_reader.source_triage_registry FROM anon';
    END IF;

    IF EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'authenticated') THEN
        EXECUTE 'GRANT SELECT ON TABLE codex_reader.source_triage_registry TO authenticated';
        EXECUTE 'DROP POLICY IF EXISTS authenticated_select_source_triage_registry ON codex_reader.source_triage_registry';
        EXECUTE 'CREATE POLICY authenticated_select_source_triage_registry ON codex_reader.source_triage_registry FOR SELECT TO authenticated USING ((SELECT auth.uid()) IS NOT NULL)';
    END IF;

    IF EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'service_role') THEN
        EXECUTE 'GRANT ALL PRIVILEGES ON TABLE codex_reader.source_triage_registry TO service_role';
    END IF;
END
$$;
