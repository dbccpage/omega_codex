-- =============================================================================
-- Omega Codex Reader · Migration 0002: Read Views & Parameterized RPCs
-- =============================================================================

-- Published snapshot helper view (invoker-rights so caller RLS is always enforced)
CREATE OR REPLACE VIEW codex_reader.published_snapshot
WITH (security_invoker = true) AS
SELECT
    snapshot_id,
    git_revision,
    claim_map_revision,
    preferred_path_rule,
    node_count,
    edge_count,
    file_count,
    blob_uploaded_count,
    blob_omitted_count,
    created_at
FROM codex_reader.snapshots
WHERE is_published = TRUE
LIMIT 1;

-- Compact claim card view (invoker-rights so caller RLS is always enforced)
CREATE OR REPLACE VIEW codex_reader.claim_card
WITH (security_invoker = true) AS
SELECT
    c.snapshot_id,
    s.git_revision,
    c.id,
    c.code,
    c.title,
    c.statement,
    c.bucket,
    c.status_detail,
    c.status_category,
    c.is_open_obligation,
    c.layer,
    c.place,
    c.holds_on,
    c.defines_terms,
    c.statement_sha256,
    c.metadata,
    (SELECT COUNT(*) FROM codex_reader.edges e WHERE e.snapshot_id = c.snapshot_id AND e.to_id = c.id) AS incoming_edge_count,
    (SELECT COUNT(*) FROM codex_reader.edges e WHERE e.snapshot_id = c.snapshot_id AND e.from_id = c.id) AS outgoing_edge_count,
    EXISTS (
        SELECT 1
        FROM codex_reader.claims prev
        WHERE prev.id = c.id
          AND prev.snapshot_id = (
              SELECT MAX(s2.snapshot_id)
              FROM codex_reader.snapshots s2
              WHERE s2.snapshot_id < c.snapshot_id
          )
          AND prev.statement_sha256 <> c.statement_sha256
    ) AS statement_changed_from_previous
FROM codex_reader.claims c
JOIN codex_reader.snapshots s ON s.snapshot_id = c.snapshot_id;

-- Exact-ID-first + Full-Text Search RPC
CREATE OR REPLACE FUNCTION codex_reader.search_claims(
    query_text TEXT,
    target_snapshot_id BIGINT DEFAULT NULL,
    result_limit INTEGER DEFAULT 20
)
RETURNS TABLE (
    id TEXT,
    code TEXT,
    title TEXT,
    bucket TEXT,
    status_detail TEXT,
    status_category TEXT,
    place TEXT,
    match_kind TEXT,
    rank_score DOUBLE PRECISION
)
LANGUAGE sql STABLE
SET search_path = ''
AS $$
WITH resolved AS (
    SELECT COALESCE(
        target_snapshot_id,
        (SELECT snapshot_id FROM codex_reader.snapshots WHERE is_published = TRUE LIMIT 1)
    ) AS sid,
    BTRIM(COALESCE(query_text, '')) AS q
),
exact_hits AS (
    SELECT
        c.id,
        c.code,
        c.title,
        c.bucket,
        c.status_detail,
        c.status_category,
        c.place,
        'exact_id'::TEXT AS match_kind,
        1000.0::DOUBLE PRECISION AS rank_score
    FROM codex_reader.claims c
    CROSS JOIN resolved r
    WHERE c.snapshot_id = r.sid
      AND r.q <> ''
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
        c.place,
        'full_text'::TEXT AS match_kind,
        ts_rank_cd(c.fts_doc, websearch_to_tsquery('english', r.q))::DOUBLE PRECISION AS rank_score
    FROM codex_reader.claims c
    CROSS JOIN resolved r
    WHERE c.snapshot_id = r.sid
      AND r.q <> ''
      AND c.fts_doc @@ websearch_to_tsquery('english', r.q)
      AND NOT EXISTS (SELECT 1 FROM exact_hits eh WHERE eh.id = c.id)
)
SELECT * FROM (
    SELECT * FROM exact_hits
    UNION ALL
    SELECT * FROM fts_hits
) combined
ORDER BY rank_score DESC, id ASC
LIMIT GREATEST(1, LEAST(result_limit, 100));
$$;

-- Parameterized Obligation Check RPC (reading_path_closure vs incoming_depth_2)
-- Separates deductive/terms edges from motivates_bridge edges and guards cycles.
CREATE OR REPLACE FUNCTION codex_reader.obligation_check(
    target_claim_id TEXT,
    target_snapshot_id BIGINT DEFAULT NULL,
    include_motivation_edges BOOLEAN DEFAULT FALSE
)
RETURNS TABLE (
    check_kind TEXT,
    target_id TEXT,
    title TEXT,
    bucket TEXT,
    status_detail TEXT,
    status_category TEXT,
    is_open_obligation BOOLEAN,
    hop_depth INTEGER,
    edge_kind TEXT
)
LANGUAGE sql STABLE
SET search_path = ''
AS $$
WITH resolved AS (
    SELECT COALESCE(
        target_snapshot_id,
        (SELECT snapshot_id FROM codex_reader.snapshots WHERE is_published = TRUE LIMIT 1)
    ) AS sid
),
step_row AS (
    SELECT rs.open_obligations_in_closure, rs.input_closure_dag_ids
    FROM codex_reader.reading_steps rs
    CROSS JOIN resolved r
    WHERE rs.snapshot_id = r.sid
      AND rs.dag_id = target_claim_id
),
on_path AS (
    SELECT
        'reading_path_closure'::TEXT AS check_kind,
        c.id AS target_id,
        c.title,
        c.bucket,
        c.status_detail,
        c.status_category,
        c.is_open_obligation,
        0 AS hop_depth,
        CASE
            WHEN c.id = ANY(sr.open_obligations_in_closure) THEN 'open_closure'
            ELSE 'input_closure'
        END AS edge_kind
    FROM step_row sr
    CROSS JOIN resolved r
    JOIN codex_reader.claims c
      ON c.snapshot_id = r.sid
     AND (
         c.id = ANY(sr.open_obligations_in_closure)
         OR (c.id = ANY(sr.input_closure_dag_ids) AND c.bucket = 'OWED' AND c.status_detail <> 'DISCHARGED_PROOF_OBLIGATION')
     )
),
hop1 AS (
    SELECT
        e.from_id AS node_id,
        1 AS hop_depth,
        e.kind AS edge_kind
    FROM codex_reader.edges e
    CROSS JOIN resolved r
    WHERE e.snapshot_id = r.sid
      AND e.to_id = target_claim_id
      AND e.from_id <> target_claim_id
      AND (include_motivation_edges OR e.is_deductive)
      AND NOT EXISTS (SELECT 1 FROM step_row)
),
hop2 AS (
    SELECT
        e.from_id AS node_id,
        2 AS hop_depth,
        e.kind AS edge_kind
    FROM codex_reader.edges e
    JOIN hop1 h1 ON e.to_id = h1.node_id
    CROSS JOIN resolved r
    WHERE e.snapshot_id = r.sid
      AND e.from_id <> target_claim_id
      AND e.from_id <> h1.node_id
      AND (include_motivation_edges OR e.is_deductive)
      AND NOT EXISTS (SELECT 1 FROM step_row)
),
off_path_dedup AS (
    SELECT DISTINCT ON (node_id)
        node_id,
        hop_depth,
        edge_kind
    FROM (
        SELECT * FROM hop1
        UNION ALL
        SELECT * FROM hop2
    ) u
    ORDER BY node_id, hop_depth ASC, edge_kind ASC
),
off_path AS (
    SELECT
        'incoming_depth_2'::TEXT AS check_kind,
        c.id AS target_id,
        c.title,
        c.bucket,
        c.status_detail,
        c.status_category,
        c.is_open_obligation,
        d.hop_depth,
        d.edge_kind
    FROM off_path_dedup d
    CROSS JOIN resolved r
    JOIN codex_reader.claims c
      ON c.snapshot_id = r.sid
     AND c.id = d.node_id
)
SELECT * FROM on_path
UNION ALL
SELECT * FROM off_path
ORDER BY is_open_obligation DESC, hop_depth ASC, target_id ASC;
$$;

-- Aggregated dashboard breakdown RPC for ECharts visualizations
CREATE OR REPLACE FUNCTION codex_reader.status_breakdown(
    target_snapshot_id BIGINT DEFAULT NULL
)
RETURNS JSONB
LANGUAGE sql STABLE
SET search_path = ''
AS $$
WITH resolved AS (
    SELECT COALESCE(
        target_snapshot_id,
        (SELECT snapshot_id FROM codex_reader.snapshots WHERE is_published = TRUE LIMIT 1)
    ) AS sid
),
by_bs AS (
    SELECT bucket, status_detail, COUNT(*)::INT AS count
    FROM codex_reader.claims c, resolved r
    WHERE c.snapshot_id = r.sid
    GROUP BY bucket, status_detail
    ORDER BY count DESC
),
by_pg AS (
    SELECT place_group, COUNT(*)::INT AS count
    FROM codex_reader.open_obligations o, resolved r
    WHERE o.snapshot_id = r.sid
    GROUP BY place_group
),
by_rung AS (
    SELECT
        rk.rung,
        COALESCE(SUM(CASE WHEN c.bucket = 'DERIVED' THEN 1 ELSE 0 END), 0)::INT AS derived,
        COALESCE(SUM(CASE WHEN c.bucket = 'OWED' THEN 1 ELSE 0 END), 0)::INT AS owed,
        COALESCE(SUM(CASE WHEN c.bucket = 'IMAGINED' THEN 1 ELSE 0 END), 0)::INT AS imagined
    FROM (VALUES ('R1'),('R2'),('R3'),('R4'),('R5'),('R6'),('R7')) AS rk(rung)
    CROSS JOIN resolved r
    LEFT JOIN codex_reader.claims c ON c.snapshot_id = r.sid AND c.place = rk.rung
    GROUP BY rk.rung
    ORDER BY rk.rung
)
SELECT jsonb_build_object(
    'by_bucket_status', COALESCE((SELECT jsonb_agg(row_to_json(by_bs)) FROM by_bs), '[]'::jsonb),
    'by_place_group', COALESCE((SELECT jsonb_agg(row_to_json(by_pg)) FROM by_pg), '[]'::jsonb),
    'by_rung_bucket', COALESCE((SELECT jsonb_agg(row_to_json(by_rung)) FROM by_rung), '[]'::jsonb)
);
$$;
