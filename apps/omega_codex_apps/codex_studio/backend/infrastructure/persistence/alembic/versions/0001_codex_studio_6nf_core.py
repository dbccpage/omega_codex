"""Initial Codd 6NF + Zero-NULL + Zero-Trigger schema for Codex Studio.

Revision ID: 0001_codex_studio_6nf_core
Revises:
Create Date: 2026-11-28
"""

from __future__ import annotations

from alembic import op

revision = "0001_codex_studio_6nf_core"
down_revision = None
branch_labels = None
depends_on = None


def upgrade() -> None:
    """Create extensions, DKNF domain catalogs, 6NF temporal relvars, and live views."""
    op.execute(
        """
        CREATE EXTENSION IF NOT EXISTS btree_gist;
        CREATE EXTENSION IF NOT EXISTS vector;
        CREATE SCHEMA IF NOT EXISTS codex_studio;

        -- 1. DKNF Closed Domain Catalogs (Zero NULL, Zero ARRAY, Zero Triggers)
        CREATE TABLE codex_studio.stage_catalog (
            stage_key TEXT PRIMARY KEY,
            display_name TEXT NOT NULL CHECK (display_name <> ''),
            sort_order INTEGER NOT NULL CHECK (sort_order > 0),
            rail_kind TEXT NOT NULL CHECK (rail_kind IN ('spine', 'side_rail')),
            is_single_stage BOOLEAN NOT NULL
        );

        INSERT INTO codex_studio.stage_catalog
            (stage_key, display_name, sort_order, rail_kind, is_single_stage)
        VALUES
            ('s01_floor', 'Stage 01: Floor & Substrate', 10, 'spine', TRUE),
            ('s02_distinction', 'Stage 02: Distinction', 20, 'spine', TRUE),
            ('s03_operations', 'Stage 03: Operations & Composition', 30, 'spine', TRUE),
            ('s04_stabilization', 'Stage 04: Stabilization', 40, 'spine', TRUE),
            ('s05_information', 'Stage 05: Information & Measurement', 50, 'spine', TRUE),
            ('s06_geometry_metric', 'Stage 06: Geometry & Metric', 60, 'spine', TRUE),
            ('s07_dynamics_action', 'Stage 07: Dynamics & Action', 70, 'spine', TRUE),
            ('s08_gauge_symmetry', 'Stage 08: Gauge & Symmetry', 80, 'spine', TRUE),
            ('s09_finite_physics_quantum', 'Stage 09: Finite Physics & Quantum', 90, 'spine', TRUE),
            ('s10_relativity_causal', 'Stage 10: Relativity & Causal Cone', 100, 'spine', TRUE),
            ('s11_cosmos_horizon', 'Stage 11: Cosmos & Horizon', 110, 'spine', TRUE),
            ('x01_branches', 'Rail X01: Active Branches', 210, 'side_rail', TRUE),
            ('x02_open_obligations', 'Rail X02: Open Obligations', 220, 'side_rail', TRUE),
            ('x03_counters', 'Rail X03: Counterexamples & Obstructions', 230, 'side_rail', TRUE),
            ('x04_intake', 'Rail X04: Research Intake', 240, 'side_rail', TRUE);

        CREATE TABLE codex_studio.readiness_color_catalog (
            color_code TEXT PRIMARY KEY CHECK (color_code IN ('green', 'yellow', 'red', 'gray')),
            label TEXT NOT NULL CHECK (label <> ''),
            rank_order INTEGER NOT NULL CHECK (rank_order > 0)
        );

        INSERT INTO codex_studio.readiness_color_catalog (color_code, label, rank_order) VALUES
            ('green', 'Freshly Verified', 1),
            ('yellow', 'Stale Receipt / Unrechecked Upstream Change', 2),
            ('red', 'Failed Check or Active Obstruction', 3),
            ('gray', 'Unverified / No Receipt', 4);

        CREATE TABLE codex_studio.bucket_catalog (
            bucket_code TEXT PRIMARY KEY CHECK (bucket_code ~ '^[A-Z][0-9]$'),
            description TEXT NOT NULL CHECK (description <> '')
        );

        INSERT INTO codex_studio.bucket_catalog (bucket_code, description) VALUES
            ('A1', 'Base'),
            ('A2', 'Canonical Definition'),
            ('A3', 'Terms Declaration'),
            ('B1', 'Primary Theorem'),
            ('B2', 'Lemma / Corollary'),
            ('C1', 'Lean 4 Mechanized Claim'),
            ('C2', 'Rust / Python Operational Witness'),
            ('D1', 'Counterexample / Obstruction'),
            ('D2', 'Empirical / Numerical Check'),
            ('U1', 'Unplaced Intake Node');

        CREATE TABLE codex_studio.edge_kind_catalog (
            edge_kind TEXT PRIMARY KEY CONSTRAINT chk_edge_kind_catalog_allowed CHECK (edge_kind IN (
                'proves', 'supplies_terms', 'refines', 'obstructs', 'next_in_spine', 'cites'
            )),
            description TEXT NOT NULL CHECK (description <> '')
        );

        INSERT INTO codex_studio.edge_kind_catalog (edge_kind, description) VALUES
            ('proves', 'Parent statement contributes directly to proving child'),
            ('supplies_terms', 'Parent supplies required Terms held on child'),
            ('refines', 'Child specializes or sharpens parent claim'),
            ('obstructs', 'Parent supplies a countermodel or structural obstruction against child'),
            ('next_in_spine', 'Canonical spine reading and derivation order'),
            ('cites', 'Literature or external corpus citation edge');

        CREATE TABLE codex_studio.receipt_status_catalog (
            status_code TEXT PRIMARY KEY CHECK (status_code IN ('PASS', 'FAIL', 'WARN', 'ERROR')),
            description TEXT NOT NULL CHECK (description <> '')
        );

        INSERT INTO codex_studio.receipt_status_catalog (status_code, description) VALUES
            ('PASS', 'All assertions in scoped run passed'),
            ('FAIL', 'One or more assertions failed'),
            ('WARN', 'Passed with non-blocking warnings'),
            ('ERROR', 'Execution aborted before completing checks');

        CREATE TABLE codex_studio.tool_kind_catalog (
            tool_kind TEXT PRIMARY KEY CHECK (tool_kind IN (
                'lean4', 'cargo_test', 'pytest', 'alembic', 'validator', 'python_oracle'
            )),
            description TEXT NOT NULL CHECK (description <> '')
        );

        INSERT INTO codex_studio.tool_kind_catalog (tool_kind, description) VALUES
            ('lean4', 'Lake / Lean 4 proof kernel check'),
            ('cargo_test', 'Rust Cargo test runner'),
            ('pytest', 'Python pytest verification suite'),
            ('alembic', 'PostgreSQL schema migration verifier'),
            ('validator', 'Deterministic contract or receipt validator'),
            ('python_oracle', 'Exact rational Python reference oracle');

        -- 2. Entity & Revision Identity
        CREATE TABLE codex_studio.snapshot_rev (
            rev_seq BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            rev_sha256 TEXT NOT NULL CHECK (rev_sha256 ~ '^[0-9a-f]{64}$'),
            parent_rev_seq BIGINT NOT NULL CHECK (parent_rev_seq >= 0),
            recorded_at TIMESTAMPTZ NOT NULL DEFAULT now() CHECK (isfinite(recorded_at))
        );

        CREATE INDEX ix_snapshot_rev_sha256 ON codex_studio.snapshot_rev (rev_sha256);

        CREATE TABLE codex_studio.dag_node (
            dag_id TEXT PRIMARY KEY CHECK (
                dag_id ~ '^[A-Za-z0-9][A-Za-z0-9._:-]{1,127}$' AND POSITION('..' IN dag_id) = 0
            ),
            created_at TIMESTAMPTZ NOT NULL DEFAULT now()
        );

        CREATE TABLE codex_studio.term (
            term_id TEXT PRIMARY KEY CHECK (term_id <> ''),
            statement TEXT NOT NULL CHECK (statement <> ''),
            source_rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            created_at TIMESTAMPTZ NOT NULL DEFAULT now()
        );

        -- 3. 6NF Temporal Relvars (SCD Type 2 via valid_during TSTZRANGE + btree_gist EXCLUDE)
        CREATE TABLE codex_studio.node_presence (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_node_presence_temporal EXCLUDE USING gist (dag_id WITH =, valid_during WITH &&)
        );

        CREATE TABLE codex_studio.node_stage (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            stage_key TEXT NOT NULL REFERENCES codex_studio.stage_catalog(stage_key),
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_node_stage_temporal EXCLUDE USING gist (dag_id WITH =, valid_during WITH &&)
        );

        CREATE TABLE codex_studio.node_statement (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            statement TEXT NOT NULL CHECK (statement <> ''),
            statement_tsv TSVECTOR GENERATED ALWAYS AS (to_tsvector('english', statement)) STORED NOT NULL,
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_node_statement_temporal EXCLUDE USING gist (dag_id WITH =, valid_during WITH &&)
        );
        CREATE INDEX ix_node_statement_tsv ON codex_studio.node_statement USING gin (statement_tsv);

        CREATE TABLE codex_studio.node_bucket (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            bucket_code TEXT NOT NULL REFERENCES codex_studio.bucket_catalog(bucket_code),
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_node_bucket_temporal EXCLUDE USING gist (dag_id WITH =, valid_during WITH &&)
        );

        CREATE TABLE codex_studio.node_readiness (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            readiness_color TEXT NOT NULL REFERENCES codex_studio.readiness_color_catalog(color_code),
            rationale TEXT NOT NULL,
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_node_readiness_temporal EXCLUDE USING gist (dag_id WITH =, valid_during WITH &&)
        );

        CREATE TABLE codex_studio.node_embedding (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            embedding_model TEXT NOT NULL CHECK (embedding_model <> ''),
            embedding public.vector(384) NOT NULL,
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_node_embedding_temporal EXCLUDE USING gist (dag_id WITH =, valid_during WITH &&)
        );
        CREATE INDEX ix_node_embedding_hnsw
            ON codex_studio.node_embedding
            USING hnsw (embedding public.vector_cosine_ops);

        CREATE TABLE codex_studio.dag_edge (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            parent_dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            child_dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            edge_kind TEXT NOT NULL REFERENCES codex_studio.edge_kind_catalog(edge_kind),
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CHECK (parent_dag_id <> child_dag_id),
            CONSTRAINT uq_dag_edge_temporal EXCLUDE USING gist (
                parent_dag_id WITH =, child_dag_id WITH =, edge_kind WITH =, valid_during WITH &&
            )
        );

        CREATE TABLE codex_studio.node_term_link (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            term_id TEXT NOT NULL REFERENCES codex_studio.term(term_id),
            role_kind TEXT NOT NULL CHECK (role_kind IN ('holds_on', 'supplies_terms')),
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_node_term_link_temporal EXCLUDE USING gist (
                dag_id WITH =, term_id WITH =, role_kind WITH =, valid_during WITH &&
            )
        );

        CREATE TABLE codex_studio.node_obligation (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            obligation_id TEXT NOT NULL CHECK (obligation_id <> ''),
            dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            deficit_kind TEXT NOT NULL CHECK (deficit_kind <> ''),
            blocking_reason TEXT NOT NULL CHECK (blocking_reason <> ''),
            priority_rank INTEGER NOT NULL CHECK (priority_rank >= 1),
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_node_obligation_temporal EXCLUDE USING gist (
                obligation_id WITH =, valid_during WITH &&
            )
        );

        CREATE TABLE codex_studio.proof_anchor (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            anchor_id TEXT NOT NULL CHECK (anchor_id <> ''),
            dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            anchor_kind TEXT NOT NULL CHECK (anchor_kind IN ('lean4', 'rust', 'python', 'paper')),
            target_ref TEXT NOT NULL CHECK (target_ref <> ''),
            locator_sha256 TEXT NOT NULL CHECK (locator_sha256 ~ '^[0-9a-f]{64}$'),
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_proof_anchor_temporal EXCLUDE USING gist (
                anchor_id WITH =, valid_during WITH &&
            )
        );

        -- 4. Temporal Artifacts + Monthly Range-Partitioned Immutable Receipt Ledger
        CREATE TABLE codex_studio.artifact (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            artifact_id TEXT NOT NULL CHECK (artifact_id <> ''),
            dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            artifact_kind TEXT NOT NULL CHECK (artifact_kind <> ''),
            content_sha256 TEXT NOT NULL CHECK (content_sha256 ~ '^[0-9a-f]{64}$'),
            closure_sha256 TEXT NOT NULL CHECK (closure_sha256 ~ '^[0-9a-f]{64}$'),
            toolchain_sha256 TEXT NOT NULL CHECK (toolchain_sha256 ~ '^[0-9a-f]{64}$'),
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_artifact_temporal EXCLUDE USING gist (
                artifact_id WITH =, valid_during WITH &&
            )
        );

        CREATE TABLE codex_studio.receipt (
            receipt_id UUID NOT NULL,
            artifact_id TEXT NOT NULL CHECK (artifact_id <> ''),
            dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            tool_kind TEXT NOT NULL REFERENCES codex_studio.tool_kind_catalog(tool_kind),
            status_code TEXT NOT NULL REFERENCES codex_studio.receipt_status_catalog(status_code),
            verified_closure_sha256 TEXT NOT NULL CHECK (verified_closure_sha256 ~ '^[0-9a-f]{64}$'),
            toolchain_sha256 TEXT NOT NULL CHECK (toolchain_sha256 ~ '^[0-9a-f]{64}$'),
            command_line TEXT NOT NULL CHECK (command_line <> ''),
            exit_code INTEGER NOT NULL,
            verified_at TIMESTAMPTZ NOT NULL,
            PRIMARY KEY (receipt_id, verified_at)
        ) PARTITION BY RANGE (verified_at);

        CREATE TABLE codex_studio.receipt_2026_10 PARTITION OF codex_studio.receipt
            FOR VALUES FROM ('2026-10-01 00:00:00+00') TO ('2026-11-01 00:00:00+00');
        CREATE TABLE codex_studio.receipt_2026_11 PARTITION OF codex_studio.receipt
            FOR VALUES FROM ('2026-11-01 00:00:00+00') TO ('2026-12-01 00:00:00+00');
        CREATE TABLE codex_studio.receipt_2026_12 PARTITION OF codex_studio.receipt
            FOR VALUES FROM ('2026-12-01 00:00:00+00') TO ('2027-01-01 00:00:00+00');
        CREATE TABLE codex_studio.receipt_2027_01 PARTITION OF codex_studio.receipt
            FOR VALUES FROM ('2027-01-01 00:00:00+00') TO ('2027-02-01 00:00:00+00');
        CREATE TABLE codex_studio.receipt_default PARTITION OF codex_studio.receipt
            DEFAULT;

        CREATE INDEX ix_receipt_artifact_verified_at
            ON codex_studio.receipt (artifact_id, dag_id, verified_at DESC, receipt_id DESC);

        -- 5. Zero-NULL Operational Views & AS OF Time-Travel Function
        CREATE FUNCTION codex_studio.artifact_receipt_freshness_at(p_as_of TIMESTAMPTZ)
        RETURNS TABLE (
            artifact_id TEXT,
            dag_id TEXT,
            artifact_kind TEXT,
            expected_closure_sha256 TEXT,
            expected_toolchain_sha256 TEXT,
            verified_closure_sha256 TEXT,
            verified_toolchain_sha256 TEXT,
            latest_status TEXT,
            freshness_state TEXT,
            is_fresh BOOLEAN
        )
        LANGUAGE SQL STABLE
        AS $$
        SELECT
            a.artifact_id,
            a.dag_id,
            a.artifact_kind,
            a.closure_sha256 AS expected_closure_sha256,
            a.toolchain_sha256 AS expected_toolchain_sha256,
            COALESCE(r.verified_closure_sha256, repeat('0', 64)) AS verified_closure_sha256,
            COALESCE(r.toolchain_sha256, repeat('0', 64)) AS verified_toolchain_sha256,
            COALESCE(r.status_code, 'NONE') AS latest_status,
            CASE
                WHEN r.receipt_id IS NULL THEN 'MISSING_RECEIPT'
                WHEN r.status_code <> 'PASS' THEN 'FAILED_RECEIPT'
                WHEN r.verified_closure_sha256 <> a.closure_sha256
                  OR r.toolchain_sha256 <> a.toolchain_sha256 THEN 'STALE_CLOSURE'
                ELSE 'FRESH'
            END AS freshness_state,
            (
                r.receipt_id IS NOT NULL
                AND r.status_code = 'PASS'
                AND r.verified_closure_sha256 = a.closure_sha256
                AND r.toolchain_sha256 = a.toolchain_sha256
            ) AS is_fresh
        FROM codex_studio.artifact a
        LEFT JOIN LATERAL (
            SELECT rec.receipt_id, rec.status_code, rec.verified_closure_sha256, rec.toolchain_sha256
            FROM codex_studio.receipt rec
            WHERE rec.artifact_id = a.artifact_id
              AND rec.dag_id = a.dag_id
              AND rec.verified_at <= p_as_of
            ORDER BY rec.verified_at DESC, rec.receipt_id DESC
            LIMIT 1
        ) r ON TRUE
        WHERE a.valid_during @> p_as_of;
        $$;

        CREATE VIEW codex_studio.v_artifact_receipt_freshness AS
        SELECT * FROM codex_studio.artifact_receipt_freshness_at(now());

        CREATE FUNCTION codex_studio.kwik_kwio_as_of(p_as_of TIMESTAMPTZ)
        RETURNS TABLE (
            dag_id TEXT,
            stage_key TEXT,
            bucket_code TEXT,
            readiness_color TEXT,
            statement TEXT,
            proof_anchor_count INTEGER,
            fresh_receipt_count INTEGER,
            stale_receipt_count INTEGER
        )
        LANGUAGE SQL
        STABLE
        AS $$
            WITH artifact_agg AS (
                SELECT
                    dag_id,
                    COUNT(*) FILTER (WHERE is_fresh)::INTEGER AS fresh_count,
                    COUNT(*) FILTER (WHERE NOT is_fresh)::INTEGER AS stale_count
                FROM codex_studio.artifact_receipt_freshness_at(p_as_of)
                GROUP BY dag_id
            ),
            anchor_agg AS (
                SELECT dag_id, COUNT(*)::INTEGER AS anchor_count
                FROM codex_studio.proof_anchor
                WHERE valid_during @> p_as_of
                GROUP BY dag_id
            )
            SELECT
                dn.dag_id,
                COALESCE(ns.stage_key, 'x04_intake') AS stage_key,
                COALESCE(nb.bucket_code, 'U1') AS bucket_code,
                CASE
                    WHEN COALESCE(nr.readiness_color, 'gray') = 'green'
                     AND COALESCE(aa.stale_count, 0) > 0 THEN 'yellow'
                    ELSE COALESCE(nr.readiness_color, 'gray')
                END AS readiness_color,
                COALESCE(nst.statement, '(unrecorded statement)') AS statement,
                COALESCE(anc.anchor_count, 0)::INTEGER AS proof_anchor_count,
                COALESCE(aa.fresh_count, 0)::INTEGER AS fresh_receipt_count,
                COALESCE(aa.stale_count, 0)::INTEGER AS stale_receipt_count
            FROM codex_studio.node_presence dn
            LEFT JOIN codex_studio.node_stage ns
                ON ns.dag_id = dn.dag_id AND ns.valid_during @> p_as_of
            LEFT JOIN codex_studio.node_bucket nb
                ON nb.dag_id = dn.dag_id AND nb.valid_during @> p_as_of
            LEFT JOIN codex_studio.node_readiness nr
                ON nr.dag_id = dn.dag_id AND nr.valid_during @> p_as_of
            LEFT JOIN codex_studio.node_statement nst
                ON nst.dag_id = dn.dag_id AND nst.valid_during @> p_as_of
            LEFT JOIN anchor_agg anc ON anc.dag_id = dn.dag_id
            LEFT JOIN artifact_agg aa ON aa.dag_id = dn.dag_id
            WHERE dn.valid_during @> p_as_of
            ORDER BY dn.dag_id ASC;
        $$;

        CREATE VIEW codex_studio.v_kwik_node_knowledge AS
        SELECT * FROM codex_studio.kwik_kwio_as_of(now());

        CREATE VIEW codex_studio.v_kwio_node_obligations AS
        SELECT
            no_tbl.dag_id,
            COALESCE(ns.stage_key, 'x04_intake') AS stage_key,
            no_tbl.deficit_kind,
            no_tbl.blocking_reason,
            no_tbl.priority_rank
        FROM codex_studio.node_obligation no_tbl
        LEFT JOIN codex_studio.node_stage ns
            ON ns.dag_id = no_tbl.dag_id AND ns.valid_during @> now()
        WHERE no_tbl.valid_during @> now()
        UNION ALL
        SELECT
            v.dag_id,
            COALESCE(ns.stage_key, 'x04_intake') AS stage_key,
            v.freshness_state AS deficit_kind,
            'Artifact ' || v.artifact_id || ' has receipt state ' || v.freshness_state AS blocking_reason,
            2 AS priority_rank
        FROM codex_studio.v_artifact_receipt_freshness v
        LEFT JOIN codex_studio.node_stage ns
            ON ns.dag_id = v.dag_id AND ns.valid_during @> now()
        WHERE NOT v.is_fresh;

        CREATE VIEW codex_studio.v_kwio_llm_gap_queue AS
        SELECT
            dag_id,
            stage_key,
            deficit_kind,
            blocking_reason,
            priority_rank
        FROM codex_studio.v_kwio_node_obligations
        ORDER BY priority_rank ASC, dag_id ASC, deficit_kind ASC;

        CREATE VIEW codex_studio.v_long_rectangle_live AS
        SELECT
            sc.stage_key,
            COUNT(vk.dag_id)::INTEGER AS node_count,
            COUNT(*) FILTER (WHERE vk.readiness_color = 'green')::INTEGER AS green_count,
            COUNT(*) FILTER (WHERE vk.readiness_color = 'yellow')::INTEGER AS yellow_count,
            COUNT(*) FILTER (WHERE vk.readiness_color = 'red')::INTEGER AS red_count,
            COUNT(*) FILTER (WHERE vk.readiness_color = 'gray')::INTEGER AS gray_count,
            COALESCE(ob.open_obligation_count, 0)::INTEGER AS open_obligation_count
        FROM codex_studio.stage_catalog sc
        LEFT JOIN codex_studio.v_kwik_node_knowledge vk
            ON vk.stage_key = sc.stage_key
        LEFT JOIN (
            SELECT stage_key, COUNT(*)::INTEGER AS open_obligation_count
            FROM codex_studio.v_kwio_node_obligations
            GROUP BY stage_key
        ) ob ON ob.stage_key = sc.stage_key
        GROUP BY sc.stage_key, sc.sort_order, ob.open_obligation_count
        ORDER BY sc.sort_order ASC;

        """
    )


def downgrade() -> None:
    """Drop application objects and leave Alembic's version table in place.

    Alembic deletes this revision's row after downgrade() returns. Dropping
    the schema here removes codex_studio.alembic_version before that delete.
    """
    op.execute(
        """
        DROP VIEW IF EXISTS codex_studio.v_long_rectangle_live;
        DROP VIEW IF EXISTS codex_studio.v_kwio_llm_gap_queue;
        DROP VIEW IF EXISTS codex_studio.v_kwio_node_obligations;
        DROP VIEW IF EXISTS codex_studio.v_kwik_node_knowledge;
        DROP VIEW IF EXISTS codex_studio.v_artifact_receipt_freshness;
        DROP FUNCTION IF EXISTS codex_studio.kwik_kwio_as_of(TIMESTAMPTZ);
        DROP FUNCTION IF EXISTS codex_studio.artifact_receipt_freshness_at(TIMESTAMPTZ);
        DROP TABLE IF EXISTS codex_studio.receipt;
        DROP TABLE IF EXISTS codex_studio.artifact;
        DROP TABLE IF EXISTS codex_studio.proof_anchor;
        DROP TABLE IF EXISTS codex_studio.node_obligation;
        DROP TABLE IF EXISTS codex_studio.node_term_link;
        DROP TABLE IF EXISTS codex_studio.dag_edge;
        DROP TABLE IF EXISTS codex_studio.node_embedding;
        DROP TABLE IF EXISTS codex_studio.node_readiness;
        DROP TABLE IF EXISTS codex_studio.node_bucket;
        DROP TABLE IF EXISTS codex_studio.node_statement;
        DROP TABLE IF EXISTS codex_studio.node_stage;
        DROP TABLE IF EXISTS codex_studio.node_presence;
        DROP TABLE IF EXISTS codex_studio.term;
        DROP TABLE IF EXISTS codex_studio.dag_node;
        DROP TABLE IF EXISTS codex_studio.snapshot_rev;
        DROP TABLE IF EXISTS codex_studio.tool_kind_catalog;
        DROP TABLE IF EXISTS codex_studio.receipt_status_catalog;
        DROP TABLE IF EXISTS codex_studio.edge_kind_catalog;
        DROP TABLE IF EXISTS codex_studio.bucket_catalog;
        DROP TABLE IF EXISTS codex_studio.readiness_color_catalog;
        DROP TABLE IF EXISTS codex_studio.stage_catalog;
        """
    )
