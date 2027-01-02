-- =============================================================================
-- Omega Codex Reader · Migration 0006: DAG v2 Search RPC, Lease RPC & Closed-Door RLS
-- =============================================================================
-- Enforces:
--   - `SET search_path = ''` on all functions
--   - Pre-LIMIT `eligible_claims` subject filtering across all 7+ taxonomy systems
--   - Atomic `(claim_id, snapshot_revision)` lease acquisition (`claim_work_lease`)
--   - Closed-door RLS (`anon` revoked, `authenticated` SELECT-only with
--     initPlan-safe `((SELECT auth.uid()) IS NOT NULL)`, `service_role` sole writer)
-- =============================================================================

CREATE OR REPLACE FUNCTION codex_reader.search_claims_v2(
    query_text TEXT,
    target_snapshot_id BIGINT DEFAULT NULL,
    subject_filter TEXT DEFAULT NULL,
    bucket_filter TEXT DEFAULT NULL,
    result_limit INTEGER DEFAULT 20
)
RETURNS TABLE (
    id TEXT,
    code TEXT,
    title TEXT,
    bucket TEXT,
    status_detail TEXT,
    status_category TEXT,
    gate_status TEXT,
    primary_subject_code TEXT,
    match_kind TEXT,
    rank_score DOUBLE PRECISION
)
LANGUAGE sql STABLE
SET search_path = ''
AS $$
WITH resolved AS (
    SELECT COALESCE(
        target_snapshot_id,
        (
            SELECT s.snapshot_id
            FROM codex_reader.snapshots s
            WHERE s.is_published = TRUE
            ORDER BY s.created_at DESC, s.snapshot_seq DESC, s.snapshot_id DESC
            LIMIT 1
        )
    ) AS sid,
    BTRIM(COALESCE(query_text, '')) AS q,
    NULLIF(LOWER(BTRIM(COALESCE(subject_filter, ''))), '') AS subj,
    NULLIF(UPPER(BTRIM(COALESCE(bucket_filter, ''))), '') AS bkt
),
eligible_claims AS (
    SELECT c.snapshot_id, c.id
    FROM codex_reader.claims c
    CROSS JOIN resolved r
    WHERE c.snapshot_id = r.sid
      AND (r.bkt IS NULL OR UPPER(c.bucket) = r.bkt)
      AND (
          r.subj IS NULL
          OR LOWER(COALESCE(c.primary_subject_key, '')) = r.subj
          OR LOWER(COALESCE(c.primary_subject_code, '')) = r.subj
          OR EXISTS (
              SELECT 1
              FROM codex_reader.claim_subjects cs
              WHERE cs.snapshot_id = c.snapshot_id
                AND cs.claim_id = c.id
                AND (
                    LOWER(cs.subject_key) = r.subj
                    OR LOWER(cs.subject_system) = r.subj
                    OR LOWER(cs.subject_code) = r.subj
                    OR LOWER(cs.subject_system || ' ' || cs.subject_code) = r.subj
                    OR LOWER(cs.subject_system || ':' || cs.subject_code) = r.subj
                    OR POSITION(r.subj IN LOWER(cs.subject_label)) > 0
                    OR (
                        cs.subject_system = 'MSC2020'
                        AND CHAR_LENGTH(r.subj) >= 2
                        AND SUBSTRING(r.subj FROM 1 FOR 1) ~ '^[0-9]$'
                        AND LOWER(cs.subject_code) LIKE r.subj || '%'
                    )
                    OR (
                        cs.subject_system = 'ACM_CCS'
                        AND r.subj ~ '^[0-9]{4,8}$'
                        AND LOWER(cs.subject_code) LIKE r.subj || '%'
                    )
                    OR (
                        cs.subject_system = 'MeSH'
                        AND CHAR_LENGTH(r.subj) >= 3
                        AND LOWER(cs.subject_code) LIKE r.subj || '%'
                    )
                )
          )
      )
),
exact_hits AS (
    SELECT
        c.id,
        c.code,
        c.title,
        c.bucket,
        c.status_detail,
        c.status_category,
        c.gate_status,
        c.primary_subject_code,
        'exact_id'::TEXT AS match_kind,
        1000.0::DOUBLE PRECISION AS rank_score
    FROM codex_reader.claims c
    JOIN eligible_claims ec ON ec.snapshot_id = c.snapshot_id AND ec.id = c.id
    CROSS JOIN resolved r
    WHERE r.q <> ''
      AND (UPPER(c.id) = UPPER(r.q) OR UPPER(c.code) = UPPER(r.q))
),
fts_hits AS (
    SELECT
        c.id,
        c.code,
        c.title,
        c.bucket,
        c.status_detail,
        c.status_category,
        c.gate_status,
        c.primary_subject_code,
        'full_text'::TEXT AS match_kind,
        ts_rank_cd(c.fts_doc, websearch_to_tsquery('english', r.q))::DOUBLE PRECISION AS rank_score
    FROM codex_reader.claims c
    JOIN eligible_claims ec ON ec.snapshot_id = c.snapshot_id AND ec.id = c.id
    CROSS JOIN resolved r
    WHERE r.q <> ''
      AND c.fts_doc @@ websearch_to_tsquery('english', r.q)
      AND NOT EXISTS (SELECT 1 FROM exact_hits eh WHERE eh.id = c.id)
),
wildcard_hits AS (
    SELECT
        c.id,
        c.code,
        c.title,
        c.bucket,
        c.status_detail,
        c.status_category,
        c.gate_status,
        c.primary_subject_code,
        'subject_filter'::TEXT AS match_kind,
        1.0::DOUBLE PRECISION AS rank_score
    FROM codex_reader.claims c
    JOIN eligible_claims ec ON ec.snapshot_id = c.snapshot_id AND ec.id = c.id
    CROSS JOIN resolved r
    WHERE r.q = ''
)
SELECT * FROM (
    SELECT * FROM exact_hits
    UNION ALL
    SELECT * FROM fts_hits
    UNION ALL
    SELECT * FROM wildcard_hits
) combined
ORDER BY rank_score DESC, id ASC
LIMIT GREATEST(1, LEAST(result_limit, 100));
$$;

CREATE OR REPLACE FUNCTION codex_reader.claim_work_lease(
    p_claim_id TEXT,
    p_snapshot_revision BIGINT,
    p_holder_id TEXT,
    p_queue_kind TEXT,
    p_ttl_seconds INTEGER DEFAULT 300
)
RETURNS TABLE (
    acquired BOOLEAN,
    claim_id TEXT,
    snapshot_revision BIGINT,
    holder_id TEXT,
    lease_token TEXT,
    queue_kind TEXT,
    expires_at TIMESTAMPTZ
)
LANGUAGE plpgsql
SET search_path = ''
AS $$
#variable_conflict use_column
DECLARE
    v_token TEXT := md5(random()::text || clock_timestamp()::text || p_claim_id || p_holder_id);
    v_expires TIMESTAMPTZ := NOW() + make_interval(secs => GREATEST(10, LEAST(p_ttl_seconds, 86400)));
    v_row codex_reader.work_queue_leases%ROWTYPE;
BEGIN
    INSERT INTO codex_reader.work_queue_leases (
        claim_id, snapshot_revision, holder_id, lease_token, queue_kind, expires_at, acquired_at
    )
    VALUES (
        p_claim_id, p_snapshot_revision, p_holder_id, v_token, p_queue_kind, v_expires, NOW()
    )
    ON CONFLICT (claim_id, snapshot_revision) DO UPDATE
       SET holder_id = EXCLUDED.holder_id,
           lease_token = EXCLUDED.lease_token,
           queue_kind = EXCLUDED.queue_kind,
           expires_at = EXCLUDED.expires_at,
           acquired_at = NOW()
     WHERE codex_reader.work_queue_leases.expires_at < NOW()
        OR codex_reader.work_queue_leases.holder_id = EXCLUDED.holder_id;

    SELECT *
      INTO v_row
      FROM codex_reader.work_queue_leases w
     WHERE w.claim_id = p_claim_id
       AND w.snapshot_revision = p_snapshot_revision;

    RETURN QUERY SELECT
        (v_row.holder_id = p_holder_id AND v_row.lease_token = v_token),
        v_row.claim_id,
        v_row.snapshot_revision,
        v_row.holder_id,
        CASE WHEN v_row.holder_id = p_holder_id THEN v_row.lease_token ELSE '' END,
        v_row.queue_kind,
        v_row.expires_at;
END;
$$;

REVOKE ALL ON ALL TABLES IN SCHEMA codex_reader FROM PUBLIC;
REVOKE ALL ON ALL FUNCTIONS IN SCHEMA codex_reader FROM PUBLIC;

DO $$
BEGIN
    IF EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'anon') THEN
        EXECUTE 'REVOKE ALL ON SCHEMA codex_reader FROM anon';
        EXECUTE 'REVOKE ALL ON ALL TABLES IN SCHEMA codex_reader FROM anon';
        EXECUTE 'REVOKE ALL ON ALL FUNCTIONS IN SCHEMA codex_reader FROM anon';
    END IF;

    IF EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'authenticated') THEN
        EXECUTE 'GRANT USAGE ON SCHEMA codex_reader TO authenticated';
        EXECUTE 'GRANT SELECT ON ALL TABLES IN SCHEMA codex_reader TO authenticated';
        EXECUTE 'GRANT EXECUTE ON FUNCTION codex_reader.search_claims_v2(TEXT, BIGINT, TEXT, TEXT, INTEGER) TO authenticated';
    END IF;

    IF EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'service_role') THEN
        EXECUTE 'GRANT USAGE, CREATE ON SCHEMA codex_reader TO service_role';
        EXECUTE 'GRANT ALL PRIVILEGES ON ALL TABLES IN SCHEMA codex_reader TO service_role';
        EXECUTE 'GRANT ALL PRIVILEGES ON ALL SEQUENCES IN SCHEMA codex_reader TO service_role';
        EXECUTE 'GRANT EXECUTE ON ALL FUNCTIONS IN SCHEMA codex_reader TO service_role';
    END IF;
END
$$;

DO $$
DECLARE
    tbl TEXT;
BEGIN
    FOREACH tbl IN ARRAY ARRAY[
        'subject_systems',
        'claim_subjects',
        'edge_transitions',
        'edge_terms_docs',
        'artifact_locators',
        'gate_receipts',
        'proposals',
        'work_queue_leases'
    ]
    LOOP
        EXECUTE format('ALTER TABLE codex_reader.%I ENABLE ROW LEVEL SECURITY', tbl);
        IF EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'authenticated') THEN
            EXECUTE format('DROP POLICY IF EXISTS authenticated_select_%I ON codex_reader.%I', tbl, tbl);
            EXECUTE format(
                'CREATE POLICY authenticated_select_%I ON codex_reader.%I FOR SELECT TO authenticated USING ((SELECT auth.uid()) IS NOT NULL)',
                tbl,
                tbl
            );
        END IF;
    END LOOP;
END
$$;
