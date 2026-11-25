#!/usr/bin/env python3
"""Verify PostgreSQL + pgvector upgrade and repeat-application idempotency for `supabase_research_memory_schema.sql`.

AuthorityEffect: None.

Exercises:
1. Applying the pinned pre-taxonomy schema (`269e72a22`) to a fresh PostgreSQL + `pgvector` database.
2. Populating multi-snapshot rows (`d023168a7...` and `16be51860...` inside one transaction), terms,
   claims (including 205 higher-ranked `03B` decoy claims ahead of 1 target `68Q45` claim `DER-206`),
   inference steps, premises, chunks, and 384-d `pgvector` embeddings.
3. Applying the current `supabase_research_memory_schema.sql` (1st upgrade pass) and verifying:
   - `snapshot_seq` and all five subject-taxonomy columns are added,
   - `fts_doc` generated expression is upgraded to index `primary_subject_code` and `descriptive_slug`,
   - `omega_memory.claim_subjects` and all GIN/B-tree indexes exist and are selected by the query planner,
   - backfilling taxonomy columns on existing rows updates `fts_doc` and makes `68Q45` and
     `behavioral quotient` searchable on the latest snapshot (`16be51860...`, breaking `NOW()` ties via `snapshot_seq`),
   - `hybrid_search_claims_filtered(..., subject_filter => '68Q45', match_count => 5)` finds `DER-206`
     even when ranked behind >200 claims in another subject.
4. Re-applying `supabase_research_memory_schema.sql` a second time and verifying strict idempotence:
   - `fts_doc` `attnum` and expression are unchanged (the generated column is NOT dropped/rebuilt),
   - all index OIDs are unchanged (zero index rebuild churn),
   - existing populated rows, search results, and non-superuser RLS boundaries (`anon` denied,
     `authenticated` read-only, `service_role` full write including identity sequences without `BYPASSRLS`)
     hold intact.
5. Negative-control mutation checks (verifying detector sensitivity in both polarities):
   - Mutating out the `fts_doc` upgrade block triggers an explicit `AssertionError`.
   - Making `DROP COLUMN fts_doc` unconditional on the 2nd application triggers an explicit `AssertionError`.
   - Reverting `s.snapshot_seq DESC` in `resolved_snapshot` triggers an explicit `AssertionError`.

Usage:
  uv run --offline --python 3.12 --with pgserver --with "psycopg[binary]" python apps/codex_search/atlas/verify_postgres_schema_migration.py --ephemeral
  python apps/codex_search/atlas/verify_postgres_schema_migration.py --postgres-uri postgresql://...
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import shutil
import sys
import tempfile
from typing import Any

ATLAS_DIR = Path(__file__).resolve().parent
CURRENT_SCHEMA_PATH = ATLAS_DIR / "supabase_research_memory_schema.sql"
PRE_TAXONOMY_SCHEMA_PATH = ATLAS_DIR / "tests" / "fixtures" / "pre_taxonomy_supabase_schema_269e72a22.sql"


def _vec_literal(first_coord: float) -> str:
    coords = [round(first_coord if i == 0 else (0.01 if i == 1 else 0.0), 4) for i in range(384)]
    return "[" + ",".join(str(v) for v in coords) + "]"


def run_migration_verification_on_uri(
    postgres_uri: str,
    pre_schema_sql: str | None = None,
    current_schema_sql: str | None = None,
) -> dict[str, Any]:
    """Execute the 2-pass PostgreSQL upgrade and idempotency verification on `postgres_uri`."""
    import psycopg

    pre_sql = pre_schema_sql if pre_schema_sql is not None else PRE_TAXONOMY_SCHEMA_PATH.read_text(encoding="utf-8")
    cur_sql = current_schema_sql if current_schema_sql is not None else CURRENT_SCHEMA_PATH.read_text(encoding="utf-8")

    snap_older = "d023168a7ae5dd27ca54a8a3a3f08b3fe89d5640"
    snap_newer = "16be518603589ed8c2fe41f70e364b0760d57b91"

    with psycopg.connect(postgres_uri, autocommit=True) as conn:
        pg_version = str(conn.execute("SELECT version()").fetchone()[0])

        conn.execute("DROP SCHEMA IF EXISTS omega_memory CASCADE;")
        conn.execute(
            """
            DO $$
            BEGIN
                IF NOT EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'anon') THEN
                    CREATE ROLE anon NOLOGIN NOSUPERUSER NOBYPASSRLS;
                END IF;
                IF NOT EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'authenticated') THEN
                    CREATE ROLE authenticated NOLOGIN NOSUPERUSER NOBYPASSRLS;
                END IF;
                IF NOT EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'service_role') THEN
                    CREATE ROLE service_role NOLOGIN NOSUPERUSER NOBYPASSRLS;
                END IF;
            END
            $$;
            """
        )

        # Pass 0: Apply pre-taxonomy schema and populate multi-snapshot data in a single transaction
        conn.execute(pre_sql)

        pre_cols = [
            r[0]
            for r in conn.execute(
                """
                SELECT column_name
                  FROM information_schema.columns
                 WHERE table_schema = 'omega_memory' AND table_name = 'claim_versions'
                 ORDER BY ordinal_position
                """
            ).fetchall()
        ]
        if "primary_subject_code" in pre_cols:
            raise AssertionError(f"Pre-taxonomy schema unexpectedly contained primary_subject_code: {pre_cols}")

        with conn.transaction():
            # Insert older snapshot ('d023...') BEFORE newer snapshot ('16be...') in the SAME transaction
            # so `created_at` (`NOW()`) is identical for both rows.
            conn.execute(
                """
                INSERT INTO omega_memory.snapshots (snapshot_revision, declared_input_scope, total_cards, total_sections, total_chunks, is_published)
                VALUES (%s, 'pre_taxonomy_fixture', 2, 0, 1, TRUE)
                """,
                (snap_older,),
            )
            conn.execute(
                """
                INSERT INTO omega_memory.snapshots (snapshot_revision, declared_input_scope, total_cards, total_sections, total_chunks, is_published)
                VALUES (%s, 'pre_taxonomy_fixture', 207, 0, 1, TRUE)
                """,
                (snap_newer,),
            )

            for snap in (snap_older, snap_newer):
                conn.execute(
                    """
                    INSERT INTO omega_memory.term_versions (
                        term_id, term_version, defining_claim_id, title, definition_statement, content_sha256
                    ) VALUES ('term_automata', %s, 'OWE-01', 'Automata Terms', 'Total labelled transition carrier.', 'sha_term')
                    """,
                    (snap,),
                )
                conn.execute(
                    """
                    INSERT INTO omega_memory.claim_versions (
                        claim_id, claim_version, code, title, layer, bucket, status_detail, effective_status,
                        tripartite_classification, human_reviewed, verification_types, evidence_state,
                        statement, holds_on, defines_terms, discharged_by, receipt_binding_scope,
                        counterexamples, content_sha256, embedding
                    ) VALUES (
                        'DER-39', %s, 'DER-39', 'Observable Transition Merge', '4_WDP', 'DERIVED',
                        'LEAN4_AND_RUST_VERIFIED', 'ESTABLISHED', 'PERFECTED', FALSE,
                        ARRAY['formally_checked', 'numerically_tested'], '{"lean_receipt_verified": true}'::jsonb,
                        'Total labelled actions with exact readout equality admit a greatest invariant relation.',
                        ARRAY['term_automata'], ARRAY[]::text[], ARRAY[]::text[],
                        'TOP_LEVEL_TEST_AND_LEAN_INPUTS_ONLY', ARRAY[]::text[], 'sha_der39', %s::vector
                    )
                    """,
                    (snap, _vec_literal(0.92)),
                )
                conn.execute(
                    """
                    INSERT INTO omega_memory.claim_version_terms (claim_id, claim_version, term_id, term_version, term_role)
                    VALUES ('DER-39', %s, 'term_automata', %s, 'holds_on')
                    """,
                    (snap, snap),
                )
                conn.execute(
                    """
                    INSERT INTO omega_memory.inference_steps (
                        step_id, conclusion_claim_id, conclusion_version, method, grouping_origin,
                        applicable_terms, verification_type
                    ) VALUES (
                        'step:DER-39:primary', 'DER-39', %s, 'lean4_constructive_derivation',
                        'declared_derivation', ARRAY['term_automata'], 'formally_checked'
                    )
                    """,
                    (snap,),
                )
                conn.execute(
                    """
                    INSERT INTO omega_memory.retrieval_chunks (
                        chunk_id, snapshot_revision, parent_section_id, doc_id, chunk_ordinal, total_chunks_in_section,
                        source_path, source_blob_sha256, source_category, role, edition, section_status,
                        line_start, line_end, asserted_claims, holds_on, word_count, embedding_text_sha256,
                        record_sha256, raw_body, text, embedding
                    ) VALUES (
                        'chk:der_39.md#s0001:c001', %s, 'sec:der_39.md#s0001', 'doc:der_39.md', 1, 1,
                        'dag/derivations/06_wdp/der_39.md', 'blobsha', 'current_derivations', 'derivation_text',
                        'active_codex', 'DERIVED', 1, 15, ARRAY['DER-39'], ARRAY['term_automata'], 18,
                        'embsha_der39', 'recsha_' || %s, 'Observable merge body.', 'Observable merge full text.', %s::vector
                    )
                    """,
                    (snap, snap[:8], _vec_literal(0.88)),
                )

            for idx in range(1, 206):
                cid = f"DER-{1000 + idx}"
                conn.execute(
                    """
                    INSERT INTO omega_memory.claim_versions (
                        claim_id, claim_version, code, title, layer, bucket, status_detail, effective_status,
                        statement, receipt_binding_scope, content_sha256, embedding
                    ) VALUES (
                        %s, %s, %s, %s, '1_LOGIC', 'DERIVED', 'DERIVED', 'ESTABLISHED',
                        'witness witness witness', 'LEAN_OR_PROSE_ONLY', 'sha_decoy', %s::vector
                    )
                    """,
                    (cid, snap_newer, cid, f"Logic witness {idx}", _vec_literal(0.75)),
                )
            conn.execute(
                """
                INSERT INTO omega_memory.claim_versions (
                    claim_id, claim_version, code, title, layer, bucket, status_detail, effective_status,
                    statement, receipt_binding_scope, content_sha256, embedding
                ) VALUES (
                    'DER-206', %s, 'DER-206', 'Deep Automata Witness Claim', '4_WDP', 'DERIVED', 'DERIVED', 'ESTABLISHED',
                    %s, 'LEAN_OR_PROSE_ONLY', 'sha_der206', %s::vector
                )
                """,
                (snap_newer, "witness " + ("fillerword " * 160), _vec_literal(0.15)),
            )

        pre_fts_info = conn.execute(
            """
            SELECT a.attnum, pg_get_expr(d.adbin, d.adrelid)
              FROM pg_attribute a
              JOIN pg_attrdef d ON d.adrelid = a.attrelid AND d.adnum = a.attnum
              JOIN pg_class c ON c.oid = a.attrelid
              JOIN pg_namespace n ON n.oid = c.relnamespace
             WHERE n.nspname = 'omega_memory'
               AND c.relname = 'claim_versions'
               AND a.attname = 'fts_doc'
               AND NOT a.attisdropped
            """
        ).fetchone()
        assert pre_fts_info is not None

        # Pass 1: Upgrade populated pre-taxonomy database with current schema
        conn.execute(cur_sql)

        conn.execute(
            """
            UPDATE omega_memory.claim_versions
               SET primary_subject_key = 'finite-state-behavior',
                   primary_subject_code = '68Q45',
                   claim_role = 'characterization',
                   descriptive_slug = 'behavioral-quotient',
                   subject_taxonomy = '{"topic_review": "statement-reviewed", "primary_subject": {"system": "MSC2020", "code": "68Q45"}}'::jsonb
             WHERE claim_id = 'DER-39'
            """
        )
        conn.execute(
            """
            UPDATE omega_memory.claim_versions
               SET primary_subject_key = 'finite-state-behavior',
                   primary_subject_code = '68Q45',
                   claim_role = 'characterization',
                   descriptive_slug = 'deep-automata-witness'
             WHERE claim_id = 'DER-206' AND claim_version = %s
            """,
            (snap_newer,),
        )
        conn.execute(
            """
            UPDATE omega_memory.claim_versions
               SET primary_subject_key = 'logic',
                   primary_subject_code = '03B',
                   claim_role = 'theorem'
             WHERE claim_id LIKE 'DER-1%%' AND claim_version = %s
            """,
            (snap_newer,),
        )
        for snap in (snap_older, snap_newer):
            conn.execute(
                """
                INSERT INTO omega_memory.claim_subjects (
                    claim_id, claim_version, subject_role, subject_key, subject_system, subject_code, subject_label
                ) VALUES ('DER-39', %s, 'primary', 'finite-state-behavior', 'MSC2020', '68Q45', 'Formal languages and automata')
                ON CONFLICT DO NOTHING
                """,
                (snap,),
            )
        conn.execute(
            """
            INSERT INTO omega_memory.claim_subjects (
                claim_id, claim_version, subject_role, subject_key, subject_system, subject_code, subject_label
            ) VALUES ('DER-206', %s, 'primary', 'finite-state-behavior', 'MSC2020', '68Q45', 'Formal languages and automata')
            ON CONFLICT DO NOTHING
            """,
            (snap_newer,),
        )

        pass1_fts_info = conn.execute(
            """
            SELECT a.attnum, pg_get_expr(d.adbin, d.adrelid)
              FROM pg_attribute a
              JOIN pg_attrdef d ON d.adrelid = a.attrelid AND d.adnum = a.attnum
              JOIN pg_class c ON c.oid = a.attrelid
              JOIN pg_namespace n ON n.oid = c.relnamespace
             WHERE n.nspname = 'omega_memory'
               AND c.relname = 'claim_versions'
               AND a.attname = 'fts_doc'
               AND NOT a.attisdropped
            """
        ).fetchone()
        assert pass1_fts_info is not None
        if pass1_fts_info[0] == pre_fts_info[0]:
            raise AssertionError("Expected fts_doc attnum to advance on 1st upgrade pass")
        if "primary_subject_code" not in pass1_fts_info[1] or "descriptive_slug" not in pass1_fts_info[1]:
            raise AssertionError(f"Upgraded fts_doc missing taxonomy fields: {pass1_fts_info[1]}")

        target_indexes = (
            "idx_claim_versions_fts",
            "idx_claim_versions_subj_code",
            "idx_claim_subjects_key",
            "idx_claim_subjects_code",
        )
        pass1_index_oids = dict(
            conn.execute(
                """
                SELECT c.relname, c.oid
                  FROM pg_class c
                  JOIN pg_namespace n ON n.oid = c.relnamespace
                 WHERE n.nspname = 'omega_memory' AND c.relname = ANY(%s)
                """,
                (list(target_indexes),),
            ).fetchall()
        )
        if set(pass1_index_oids) != set(target_indexes):
            raise AssertionError(f"Missing expected indexes after 1st upgrade: {pass1_index_oids}")

        # Verify default latest snapshot resolution picks snap_newer ('16be...') over snap_older ('d023...')
        default_slug_hits = conn.execute(
            "SELECT claim_id, claim_version FROM omega_memory.hybrid_search_claims('behavioral quotient', NULL, NULL, 10, 60)"
        ).fetchall()
        if default_slug_hits != [("DER-39", snap_newer)]:
            raise AssertionError(f"Expected latest snapshot {snap_newer} for default search, got {default_slug_hits}")

        code_hits = conn.execute(
            "SELECT claim_id, claim_version FROM omega_memory.hybrid_search_claims('68Q45', NULL, %s, 10, 60)",
            (snap_newer,),
        ).fetchall()
        if code_hits != [("DER-206", snap_newer), ("DER-39", snap_newer)]:
            raise AssertionError(
                f"Expected deterministic [('DER-206', snap_newer), ('DER-39', snap_newer)] on 68Q45 FTS search, got {code_hits}"
            )

        # Verify pre-LIMIT subject filtering finds DER-206 behind 205 higher-ranked '03B' witness claims
        deep_filtered = conn.execute(
            "SELECT claim_id, primary_subject_code FROM omega_memory.hybrid_search_claims_filtered('witness', NULL, %s, '68Q45', 5, 60)",
            (snap_newer,),
        ).fetchall()
        if deep_filtered != [("DER-206", "68Q45")]:
            raise AssertionError(f"Expected [('DER-206', '68Q45')] from filtered search, got {deep_filtered}")

        # Pass 2: Re-apply current schema a second time and verify strict idempotence
        conn.execute(cur_sql)

        pass2_fts_info = conn.execute(
            """
            SELECT a.attnum, pg_get_expr(d.adbin, d.adrelid)
              FROM pg_attribute a
              JOIN pg_attrdef d ON d.adrelid = a.attrelid AND d.adnum = a.attnum
              JOIN pg_class c ON c.oid = a.attrelid
              JOIN pg_namespace n ON n.oid = c.relnamespace
             WHERE n.nspname = 'omega_memory'
               AND c.relname = 'claim_versions'
               AND a.attname = 'fts_doc'
               AND NOT a.attisdropped
            """
        ).fetchone()
        pass2_index_oids = dict(
            conn.execute(
                """
                SELECT c.relname, c.oid
                  FROM pg_class c
                  JOIN pg_namespace n ON n.oid = c.relnamespace
                 WHERE n.nspname = 'omega_memory' AND c.relname = ANY(%s)
                """,
                (list(target_indexes),),
            ).fetchall()
        )
        if pass2_fts_info != pass1_fts_info:
            raise AssertionError(f"2nd schema application mutated fts_doc: {pass1_fts_info} -> {pass2_fts_info}")
        if pass2_index_oids != pass1_index_oids:
            raise AssertionError(f"2nd schema application churned index OIDs: {pass1_index_oids} -> {pass2_index_oids}")

        with conn.transaction():
            conn.execute("SET LOCAL enable_seqscan = off")
            plan_subj = "\n".join(
                r[0]
                for r in conn.execute(
                    "EXPLAIN SELECT claim_id FROM omega_memory.claim_versions WHERE primary_subject_code = '68Q45'"
                ).fetchall()
            )
            plan_fts = "\n".join(
                r[0]
                for r in conn.execute(
                    "EXPLAIN SELECT claim_id FROM omega_memory.claim_versions WHERE fts_doc @@ websearch_to_tsquery('english', '68Q45')"
                ).fetchall()
            )
        if "idx_claim_versions_subj_code" not in plan_subj:
            raise AssertionError(f"Planner did not use idx_claim_versions_subj_code:\n{plan_subj}")
        if "idx_claim_versions_fts" not in plan_fts:
            raise AssertionError(f"Planner did not use idx_claim_versions_fts:\n{plan_fts}")

        # Verify non-superuser, non-bypassrls RLS & sequence privileges across anon / authenticated / service_role
        with conn.transaction():
            conn.execute("SET LOCAL ROLE service_role")
            conn.execute(
                """
                INSERT INTO omega_memory.snapshots (snapshot_revision, declared_input_scope, total_cards, total_sections, total_chunks, is_published)
                VALUES ('ffffffff00000000111111112222222233333333', 'rls_write_probe', 0, 0, 0, FALSE)
                """
            )
            conn.execute(
                "DELETE FROM omega_memory.snapshots WHERE snapshot_revision = 'ffffffff00000000111111112222222233333333'"
            )

        with conn.transaction():
            conn.execute("SET LOCAL ROLE authenticated")
            auth_filtered = conn.execute(
                "SELECT claim_id FROM omega_memory.hybrid_search_claims_filtered('witness', NULL, %s, '68Q45', 5, 60)",
                (snap_newer,),
            ).fetchall()
            if auth_filtered != [("DER-206",)]:
                raise AssertionError(f"authenticated role filtered search failed: {auth_filtered}")

        auth_write_blocked = False
        try:
            with conn.transaction():
                conn.execute("SET LOCAL ROLE authenticated")
                conn.execute("DELETE FROM omega_memory.claim_subjects")
        except psycopg.errors.InsufficientPrivilege:
            auth_write_blocked = True
        if not auth_write_blocked:
            raise AssertionError("authenticated role was unexpectedly allowed to DELETE from omega_memory.claim_subjects")

        anon_read_blocked = False
        try:
            with conn.transaction():
                conn.execute("SET LOCAL ROLE anon")
                conn.execute("SELECT claim_id FROM omega_memory.claim_versions LIMIT 1").fetchall()
        except psycopg.errors.InsufficientPrivilege:
            anon_read_blocked = True
        if not anon_read_blocked:
            raise AssertionError("anon role was unexpectedly allowed to SELECT from omega_memory.claim_versions")

        return {
            "status": "PASS",
            "postgres_version": pg_version,
            "pre_upgrade_fts_attnum": pre_fts_info[0],
            "pass1_fts_attnum": pass1_fts_info[0],
            "pass2_fts_attnum": pass2_fts_info[0],
            "index_oids_stable_across_reapply": pass1_index_oids == pass2_index_oids,
            "latest_snapshot_resolved": default_slug_hits[0][1],
            "deep_subject_filtered_hit": deep_filtered[0][0],
            "rls_checks": {
                "anon_read_blocked": anon_read_blocked,
                "authenticated_read_allowed": True,
                "authenticated_write_blocked": auth_write_blocked,
                "service_role_identity_insert_and_delete_allowed": True,
            },
        }


def run_negative_control_mutations_on_uri(postgres_uri: str) -> dict[str, str]:
    """Verify the PostgreSQL migration harness rejects broken schema mutations (both-polarity check)."""
    pre_sql = PRE_TAXONOMY_SCHEMA_PATH.read_text(encoding="utf-8")
    cur_sql = CURRENT_SCHEMA_PATH.read_text(encoding="utf-8")

    mutations = {
        "missing_fts_upgrade_guard": cur_sql.replace(
            "position('primary_subject_code' IN cur_fts_expr) = 0",
            "FALSE",
        ),
        "unconditional_reapply_drop": cur_sql.replace(
            "position('primary_subject_code' IN cur_fts_expr) = 0",
            "TRUE",
        ),
        "missing_snapshot_seq_tiebreaker": cur_sql.replace(
            "ORDER BY s.created_at DESC, s.snapshot_seq DESC, s.snapshot_revision DESC",
            "ORDER BY s.created_at DESC, s.snapshot_revision DESC",
        ),
    }

    caught: dict[str, str] = {}
    for name, mutated_sql in mutations.items():
        if mutated_sql == cur_sql:
            raise AssertionError(f"Mutation {name} did not alter current schema SQL")
        try:
            run_migration_verification_on_uri(postgres_uri, pre_schema_sql=pre_sql, current_schema_sql=mutated_sql)
        except AssertionError as exc:
            caught[name] = str(exc)
            continue
        raise AssertionError(f"Negative-control mutation {name!r} unexpectedly passed verification")
    return caught


def run_ephemeral_verification(include_negative_controls: bool = True) -> dict[str, Any]:
    """Start an ephemeral local `pgserver` PostgreSQL + `pgvector` instance and run verification."""
    import pgserver

    tmp_dir = Path(tempfile.mkdtemp(prefix="omega_pg_verify_"))
    try:
        with pgserver.get_server(tmp_dir) as server:
            uri = server.get_uri()
            report = run_migration_verification_on_uri(uri)
            if include_negative_controls:
                report["negative_controls_caught"] = run_negative_control_mutations_on_uri(uri)
            return report
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify PostgreSQL upgrade and repeat-application idempotency for supabase_research_memory_schema.sql."
    )
    parser.add_argument("--postgres-uri", default=None, help="Existing PostgreSQL connection URI to test against")
    parser.add_argument(
        "--ephemeral",
        action="store_true",
        help="Start an ephemeral local PostgreSQL + pgvector instance via `pgserver`",
    )
    parser.add_argument(
        "--skip-negative-controls",
        action="store_true",
        help="Skip schema mutation negative-control checks (useful when pointing at a shared staging DB)",
    )
    parser.add_argument("--output", default=None, help="Optional JSON report path outside tracked source trees")
    args = parser.parse_args(argv)

    if args.postgres_uri:
        report = run_migration_verification_on_uri(args.postgres_uri)
        if not args.skip_negative_controls:
            report["negative_controls_caught"] = run_negative_control_mutations_on_uri(args.postgres_uri)
    else:
        report = run_ephemeral_verification(include_negative_controls=not args.skip_negative_controls)

    rendered = json.dumps(report, indent=2, sort_keys=True)
    if args.output:
        out_path = Path(args.output)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered + "\n", encoding="utf-8")
    print(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
