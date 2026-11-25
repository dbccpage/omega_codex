#!/usr/bin/env python3
"""Verify PostgreSQL + pgvector upgrade and repeat-application idempotency for `supabase_research_memory_schema.sql`.

AuthorityEffect: None.

Isolation & Safety Guarantee:
- In `--ephemeral` mode (default), starts a disposable local `pgserver` PostgreSQL + `pgvector` cluster
  in a temporary directory and removes it on exit.
- In `--postgres-uri` mode, creates an isolated temporary database (`omega_pg_verify_<hex>`) by default
  and drops that scratch database on exit—leaving the supplied URI's own database and any existing
  `omega_memory` schema untouched.
- If `--use-empty-target-db` is explicitly passed (for hosts without `CREATEDB`), checks
  `information_schema.schemata` BEFORE executing any DDL, refuses with `RuntimeError` if `omega_memory`
  already exists, and drops the temporary fixture `omega_memory` schema in `finally:` so neither synthetic
  fixtures nor negative-control mutations ever remain installed.

Exercises:
1. Applying the pinned pre-taxonomy schema (`269e72a22`) and populating two snapshots (`000...1` and
   `fff...f`) in one transaction (`created_at` equal), then updating `000...1` before migration so its
   physical heap tuple moves after `fff...f`.
2. Applying current `supabase_research_memory_schema.sql` (Pass 1) and verifying:
   - `snapshot_seq` backfills legacy rows in pre-migration deterministic order (`000...1 -> 1`, `fff...f -> 2`),
     preserving `fff...f` as the default snapshot across the upgrade despite the prior heap-reordering `UPDATE`;
   - inserting a post-migration snapshot (`16be...`, alphabetically `< fff...f`) with matching `created_at`
     receives `snapshot_seq = 3` and becomes the resolved default snapshot;
   - `fts_doc` `attnum` advances once to include `primary_subject_code` and `descriptive_slug`;
   - BOTH the lexical (`fts`) branch AND the vector (`vec`) branch of `hybrid_search_claims_filtered`
     find `DER-206` (`68Q45`) when ranked behind 205 higher-scoring `03B` claims;
   - four tracked index OIDs exist and `EXPLAIN` (with `enable_seqscan = off`) selects
     `idx_claim_versions_subj_code` and `idx_claim_versions_fts`.
3. Re-applying `supabase_research_memory_schema.sql` a second time (Pass 2) and verifying:
   - `fts_doc` `attnum` and expression do not change,
   - the four tracked index OIDs do not change,
   - post-migration `snapshot_seq` ordering (`16be...`) is preserved without re-backfilling,
   - verified role attributes (`rolsuper`, `rolbypassrls`) and RLS checks hold across `anon`,
     `authenticated`, and `service_role`.
4. Four negative-control schema mutations (`missing_fts_upgrade_guard`, `unconditional_reapply_drop`,
   `unbackfilled_legacy_heap_order`, `missing_snapshot_seq_tiebreaker`) each fail closed with `AssertionError`
   inside disposable isolation without leaving mutated schemas behind.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import secrets
import shutil
import sys
import tempfile
from typing import Any

ATLAS_DIR = Path(__file__).resolve().parent
CURRENT_SCHEMA_PATH = ATLAS_DIR / "supabase_research_memory_schema.sql"
PRE_TAXONOMY_SCHEMA_PATH = ATLAS_DIR / "tests" / "fixtures" / "pre_taxonomy_supabase_schema_269e72a22.sql"


def _vec_literal(first_coord: float, second_coord: float = 0.01) -> str:
    coords = [round(first_coord if i == 0 else (second_coord if i == 1 else 0.0), 4) for i in range(384)]
    return "[" + ",".join(str(v) for v in coords) + "]"


def _create_temp_database(admin_uri: str, prefix: str) -> tuple[str, str]:
    """Create a fresh disposable database on the target server without touching the admin database's schemas."""
    import psycopg
    from psycopg import sql
    from psycopg.conninfo import conninfo_to_dict, make_conninfo

    temp_db = f"{prefix}_{secrets.token_hex(6)}"
    with psycopg.connect(admin_uri, autocommit=True) as admin_conn:
        admin_conn.execute(sql.SQL("CREATE DATABASE {}").format(sql.Identifier(temp_db)))
    params = conninfo_to_dict(admin_uri)
    params["dbname"] = temp_db
    return temp_db, make_conninfo(**params)


def _drop_temp_database(admin_uri: str, temp_db: str) -> None:
    import psycopg
    from psycopg import sql

    with psycopg.connect(admin_uri, autocommit=True) as admin_conn:
        admin_conn.execute(sql.SQL("DROP DATABASE IF EXISTS {} WITH (FORCE)").format(sql.Identifier(temp_db)))


def _assert_no_existing_omega_memory_schema(conn: Any) -> None:
    exists = bool(
        conn.execute(
            "SELECT EXISTS (SELECT 1 FROM information_schema.schemata WHERE schema_name = 'omega_memory')"
        ).fetchone()[0]
    )
    if exists:
        raise RuntimeError(
            "Refusing to run destructive fixture verification on target database because schema "
            "'omega_memory' already exists. Omit --use-empty-target-db to run inside an isolated "
            "temporary database, or provide an empty database."
        )


def _execute_core_verification(
    conn: Any,
    pre_sql: str,
    cur_sql: str,
) -> dict[str, Any]:
    """Run the 2-pass upgrade, legacy-heap-order check, lexical+vector search checks, and RLS checks."""
    import psycopg

    pg_version = str(conn.execute("SELECT version()").fetchone()[0])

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

    role_attrs = {
        name: {"rolsuper": bool(r_sup), "rolbypassrls": bool(r_byp)}
        for name, r_sup, r_byp in conn.execute(
            """
            SELECT rolname, rolsuper, rolbypassrls
              FROM pg_roles
             WHERE rolname IN ('anon', 'authenticated', 'service_role')
             ORDER BY rolname
            """
        ).fetchall()
    }

    snap_legacy_low = "0000000000000000000000000000000000000001"
    snap_legacy_high = "ffffffffffffffffffffffffffffffffffffffff"
    snap_post_mig = "16be518603589ed8c2fe41f70e364b0760d57b91"

    # Pass 0: Apply pre-taxonomy schema (269e72a22) and populate two legacy snapshots in one transaction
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

    fixed_ts = "2026-11-24T12:00:00+00:00"
    with conn.transaction():
        conn.execute(
            """
            INSERT INTO omega_memory.snapshots (
                snapshot_revision, declared_input_scope, total_cards, total_sections, total_chunks, is_published, created_at
            ) VALUES
                (%s, 'legacy_initial_scope', 1, 0, 0, TRUE, %s::timestamptz),
                (%s, 'legacy_newer_scope', 207, 0, 1, TRUE, %s::timestamptz)
            """,
            (snap_legacy_low, fixed_ts, snap_legacy_high, fixed_ts),
        )
        for snap in (snap_legacy_low, snap_legacy_high):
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
                (snap, _vec_literal(0.85, 0.52)),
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
                'embsha_der39', 'recsha_fff', 'Observable merge body.', 'Observable merge full text.', %s::vector
            )
            """,
            (snap_legacy_high, _vec_literal(0.88, 0.45)),
        )

        # Populate 205 high-scoring '03B' decoy claims (both lexically dense for 'witness' AND closer
        # in cosine similarity to query vector [1, 0, ...]) ahead of 1 target '68Q45' claim 'DER-206'.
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
                (cid, snap_legacy_high, cid, f"Logic witness {idx}", _vec_literal(0.99, 0.14)),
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
            (snap_legacy_high, "witness " + ("fillerword " * 160), _vec_literal(0.45, 0.89)),
        )

    # Critical PR #572 review reproduction:
    # Update ONLY the older snapshot (`000...1`) BEFORE migration so its physical heap tuple moves AFTER `fff...f`.
    conn.execute(
        "UPDATE omega_memory.snapshots SET declared_input_scope = 'updated_before_migration' WHERE snapshot_revision = %s",
        (snap_legacy_low,),
    )
    base_default_hits = conn.execute(
        "SELECT claim_id, claim_version FROM omega_memory.hybrid_search_claims('Observable Transition Merge', NULL, NULL, 5, 60)"
    ).fetchall()
    if base_default_hits != [("DER-39", snap_legacy_high)]:
        raise AssertionError(f"Expected pre-upgrade default snapshot {snap_legacy_high}, got {base_default_hits}")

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

    # Verify legacy snapshot resolution did NOT flip to `000...1` despite physical heap reordering before upgrade!
    upg_legacy_default = conn.execute(
        "SELECT claim_id, claim_version FROM omega_memory.hybrid_search_claims('Observable Transition Merge', NULL, NULL, 5, 60)"
    ).fetchall()
    if upg_legacy_default != [("DER-39", snap_legacy_high)]:
        raise AssertionError(
            f"Legacy snapshot order regressed after upgrade (expected {snap_legacy_high}, got {upg_legacy_default})"
        )
    upg_legacy_filtered_default = conn.execute(
        "SELECT claim_id, claim_version FROM omega_memory.hybrid_search_claims_filtered('Observable Transition Merge', NULL, NULL, NULL, 5, 60)"
    ).fetchall()
    if upg_legacy_filtered_default != [("DER-39", snap_legacy_high)]:
        raise AssertionError(
            f"Filtered default snapshot regressed after upgrade (expected {snap_legacy_high}, got {upg_legacy_filtered_default})"
        )

    # Backfill taxonomy metadata onto existing rows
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
        (snap_legacy_high,),
    )
    conn.execute(
        """
        UPDATE omega_memory.claim_versions
           SET primary_subject_key = 'logic',
               primary_subject_code = '03B',
               claim_role = 'theorem'
         WHERE claim_id LIKE 'DER-1%%' AND claim_version = %s
        """,
        (snap_legacy_high,),
    )
    for snap in (snap_legacy_low, snap_legacy_high):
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
        (snap_legacy_high,),
    )

    # Now insert a post-migration snapshot (`16be...`, alphabetically `< fff...f`) with the SAME `created_at`
    # to verify `snapshot_seq` monotonically advances past backfilled legacy rows for new insertions.
    conn.execute(
        """
        INSERT INTO omega_memory.snapshots (
            snapshot_revision, declared_input_scope, total_cards, total_sections, total_chunks, is_published, created_at
        ) VALUES (%s, 'post_migration_snapshot', 1, 0, 0, TRUE, %s::timestamptz)
        """,
        (snap_post_mig, fixed_ts),
    )
    conn.execute(
        """
        INSERT INTO omega_memory.claim_versions (
            claim_id, claim_version, code, title, layer, bucket, status_detail, effective_status,
            statement, receipt_binding_scope, primary_subject_key, primary_subject_code, claim_role,
            descriptive_slug, content_sha256, embedding
        ) VALUES (
            'DER-39', %s, 'DER-39', 'Observable Transition Merge', '4_WDP', 'DERIVED',
            'LEAN4_AND_RUST_VERIFIED', 'ESTABLISHED',
            'Total labelled actions with exact readout equality admit a greatest invariant relation.',
            'TOP_LEVEL_TEST_AND_LEAN_INPUTS_ONLY', 'finite-state-behavior', '68Q45',
            'characterization', 'behavioral-quotient', 'sha_der39', %s::vector
        )
        """,
        (snap_post_mig, _vec_literal(0.85, 0.52)),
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

    tracked_indexes = (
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
            (list(tracked_indexes),),
        ).fetchall()
    )
    if set(pass1_index_oids) != set(tracked_indexes):
        raise AssertionError(f"Missing expected tracked indexes after 1st upgrade: {pass1_index_oids}")

    # Verify post-migration insertion (`16be...`) wins default latest resolution over `fff...f`
    default_slug_hits = conn.execute(
        "SELECT claim_id, claim_version FROM omega_memory.hybrid_search_claims('behavioral quotient', NULL, NULL, 10, 60)"
    ).fetchall()
    if default_slug_hits != [("DER-39", snap_post_mig)]:
        raise AssertionError(f"Expected post-migration snapshot {snap_post_mig} for default search, got {default_slug_hits}")

    code_hits = conn.execute(
        "SELECT claim_id, claim_version FROM omega_memory.hybrid_search_claims('68Q45', NULL, %s, 10, 60)",
        (snap_legacy_high,),
    ).fetchall()
    if code_hits != [("DER-206", snap_legacy_high), ("DER-39", snap_legacy_high)]:
        raise AssertionError(
            f"Expected [('DER-206', snap_legacy_high), ('DER-39', snap_legacy_high)] on 68Q45 FTS search, got {code_hits}"
        )

    # Lexical branch pre-LIMIT subject restriction check (205 '03B' decoys outrank DER-206 on 'witness')
    deep_lexical_filtered = conn.execute(
        "SELECT claim_id, primary_subject_code FROM omega_memory.hybrid_search_claims_filtered('witness', NULL, %s, '68Q45', 5, 60)",
        (snap_legacy_high,),
    ).fetchall()
    if deep_lexical_filtered != [("DER-206", "68Q45")]:
        raise AssertionError(f"Expected [('DER-206', '68Q45')] from lexical filtered search, got {deep_lexical_filtered}")

    # Vector branch (`vec` CTE) pre-LIMIT subject restriction check:
    # Query text matches 0 rows lexically ('nonmatchinglexicaltoken'), while 205 '03B' decoys have closer
    # cosine distance (`[0.99, 0.14, ...]`) to `[1.0, 0.0, ...]` than '68Q45' claims (`DER-39` and `DER-206`).
    deep_vector_filtered = conn.execute(
        "SELECT claim_id, primary_subject_code FROM omega_memory.hybrid_search_claims_filtered('nonmatchinglexicaltoken', %s::vector, %s, '68Q45', 5, 60)",
        (_vec_literal(1.0, 0.0), snap_legacy_high),
    ).fetchall()
    if deep_vector_filtered != [("DER-39", "68Q45"), ("DER-206", "68Q45")]:
        raise AssertionError(
            f"Expected [('DER-39', '68Q45'), ('DER-206', '68Q45')] from vector-branch filtered search, got {deep_vector_filtered}"
        )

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
            (list(tracked_indexes),),
        ).fetchall()
    )
    if pass2_fts_info != pass1_fts_info:
        raise AssertionError(f"2nd schema application mutated fts_doc: {pass1_fts_info} -> {pass2_fts_info}")
    if pass2_index_oids != pass1_index_oids:
        raise AssertionError(f"2nd schema application churned tracked index OIDs: {pass1_index_oids} -> {pass2_index_oids}")

    # Verify Pass 2 did NOT overwrite post-migration `snapshot_seq` ordering (`16be...` still wins over `fff...f`)
    pass2_default_hits = conn.execute(
        "SELECT claim_id, claim_version FROM omega_memory.hybrid_search_claims('behavioral quotient', NULL, NULL, 10, 60)"
    ).fetchall()
    if pass2_default_hits != [("DER-39", snap_post_mig)]:
        raise AssertionError(f"Pass 2 corrupted post-migration snapshot order: {pass2_default_hits}")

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

    with conn.transaction():
        conn.execute("SET LOCAL ROLE service_role")
        conn.execute(
            """
            INSERT INTO omega_memory.snapshots (snapshot_revision, declared_input_scope, total_cards, total_sections, total_chunks, is_published)
            VALUES ('eeeeeeee00000000111111112222222233333333', 'rls_write_probe', 0, 0, 0, FALSE)
            """
        )
        conn.execute(
            "DELETE FROM omega_memory.snapshots WHERE snapshot_revision = 'eeeeeeee00000000111111112222222233333333'"
        )

    with conn.transaction():
        conn.execute("SET LOCAL ROLE authenticated")
        auth_filtered = conn.execute(
            "SELECT claim_id FROM omega_memory.hybrid_search_claims_filtered('witness', NULL, %s, '68Q45', 5, 60)",
            (snap_legacy_high,),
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

    all_roles_non_bypass = all(
        not attrs["rolsuper"] and not attrs["rolbypassrls"] for attrs in role_attrs.values()
    )

    return {
        "status": "PASS",
        "postgres_version": pg_version,
        "pre_upgrade_fts_attnum": pre_fts_info[0],
        "pass1_fts_attnum": pass1_fts_info[0],
        "pass2_fts_attnum": pass2_fts_info[0],
        "tracked_index_oids_stable_across_reapply": pass1_index_oids == pass2_index_oids,
        "planner_index_capable_with_seqscan_off": True,
        "legacy_snapshot_preserved_after_pre_upgrade_update": snap_legacy_high,
        "post_migration_snapshot_resolved": snap_post_mig,
        "lexical_branch_subject_filtered_hit": deep_lexical_filtered[0][0],
        "vector_branch_subject_filtered_hits": [r[0] for r in deep_vector_filtered],
        "role_attributes": role_attrs,
        "role_attributes_verified_non_bypass": all_roles_non_bypass,
        "rls_checks": {
            "anon_read_blocked": anon_read_blocked,
            "authenticated_read_allowed": True,
            "authenticated_write_blocked": auth_write_blocked,
            "service_role_identity_insert_and_delete_allowed": True,
        },
    }


def run_migration_verification_on_uri(
    postgres_uri: str,
    pre_schema_sql: str | None = None,
    current_schema_sql: str | None = None,
    use_target_db_directly: bool = False,
) -> dict[str, Any]:
    """Verify schema upgrade & idempotency safely.

    By default (`use_target_db_directly=False`), creates and drops an isolated temporary database so
    `postgres_uri`'s own schemas and data are never touched. When `use_target_db_directly=True`,
    refuses immediately if `omega_memory` already exists and cleans up the fixture schema on exit.
    """
    import psycopg

    pre_sql = pre_schema_sql if pre_schema_sql is not None else PRE_TAXONOMY_SCHEMA_PATH.read_text(encoding="utf-8")
    cur_sql = current_schema_sql if current_schema_sql is not None else CURRENT_SCHEMA_PATH.read_text(encoding="utf-8")

    if not use_target_db_directly:
        temp_db, scratch_uri = _create_temp_database(postgres_uri, "omega_pg_verify")
        try:
            with psycopg.connect(scratch_uri, autocommit=True) as conn:
                return _execute_core_verification(conn, pre_sql, cur_sql)
        finally:
            _drop_temp_database(postgres_uri, temp_db)

    with psycopg.connect(postgres_uri, autocommit=True) as conn:
        _assert_no_existing_omega_memory_schema(conn)
        try:
            return _execute_core_verification(conn, pre_sql, cur_sql)
        finally:
            conn.execute("DROP SCHEMA IF EXISTS omega_memory CASCADE;")


def run_negative_control_mutations_on_uri(
    postgres_uri: str,
    use_target_db_directly: bool = False,
) -> dict[str, str]:
    """Verify broken schema mutations fail closed without touching existing data or leaving mutated schemas."""
    import psycopg

    pre_sql = PRE_TAXONOMY_SCHEMA_PATH.read_text(encoding="utf-8")
    cur_sql = CURRENT_SCHEMA_PATH.read_text(encoding="utf-8")

    legacy_backfill_block = """        WITH ordered_legacy AS (
            SELECT
                snapshot_revision,
                ROW_NUMBER() OVER (ORDER BY created_at ASC, snapshot_revision ASC) AS assigned_seq
            FROM omega_memory.snapshots
        )
        UPDATE omega_memory.snapshots AS s
           SET snapshot_seq = o.assigned_seq
          FROM ordered_legacy AS o
         WHERE s.snapshot_revision = o.snapshot_revision;"""

    mutations = {
        "missing_fts_upgrade_guard": cur_sql.replace(
            "position('primary_subject_code' IN cur_fts_expr) = 0",
            "FALSE",
        ),
        "unconditional_reapply_drop": cur_sql.replace(
            "position('primary_subject_code' IN cur_fts_expr) = 0",
            "TRUE",
        ),
        "unbackfilled_legacy_heap_order": cur_sql.replace(legacy_backfill_block, ""),
        "missing_snapshot_seq_tiebreaker": cur_sql.replace(
            "ORDER BY s.created_at DESC, s.snapshot_seq DESC, s.snapshot_revision DESC",
            "ORDER BY s.created_at DESC, s.snapshot_revision DESC",
        ),
    }

    def _run_mutations_in_empty_conn(conn: Any) -> dict[str, str]:
        _assert_no_existing_omega_memory_schema(conn)
        caught: dict[str, str] = {}
        for name, mutated_sql in mutations.items():
            if mutated_sql == cur_sql:
                raise AssertionError(f"Mutation {name} did not alter current schema SQL")
            try:
                _execute_core_verification(conn, pre_sql, mutated_sql)
            except AssertionError as exc:
                caught[name] = str(exc)
                continue
            finally:
                conn.execute("DROP SCHEMA IF EXISTS omega_memory CASCADE;")
            raise AssertionError(f"Negative-control mutation {name!r} unexpectedly passed verification")
        return caught

    if not use_target_db_directly:
        temp_db, scratch_uri = _create_temp_database(postgres_uri, "omega_pg_mut")
        try:
            with psycopg.connect(scratch_uri, autocommit=True) as conn:
                return _run_mutations_in_empty_conn(conn)
        finally:
            _drop_temp_database(postgres_uri, temp_db)

    with psycopg.connect(postgres_uri, autocommit=True) as conn:
        return _run_mutations_in_empty_conn(conn)


def run_ephemeral_verification(include_negative_controls: bool = True) -> dict[str, Any]:
    """Start an ephemeral local `pgserver` PostgreSQL + `pgvector` instance and run verification."""
    import pgserver

    tmp_dir = Path(tempfile.mkdtemp(prefix="omega_pg_verify_"))
    try:
        with pgserver.get_server(tmp_dir) as server:
            uri = server.get_uri()
            report = run_migration_verification_on_uri(uri, use_target_db_directly=False)
            if include_negative_controls:
                report["negative_controls_caught"] = run_negative_control_mutations_on_uri(
                    uri, use_target_db_directly=False
                )
            return report
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify PostgreSQL upgrade and repeat-application idempotency for supabase_research_memory_schema.sql."
    )
    parser.add_argument(
        "--postgres-uri",
        default=None,
        help="PostgreSQL admin URI; creates and drops an isolated temporary database unless --use-empty-target-db is set",
    )
    parser.add_argument(
        "--ephemeral",
        action="store_true",
        help="Start an ephemeral local PostgreSQL + pgvector instance via `pgserver`",
    )
    parser.add_argument(
        "--use-empty-target-db",
        action="store_true",
        help="Run directly inside --postgres-uri ONLY if schema 'omega_memory' is absent (refuses existing omega_memory)",
    )
    parser.add_argument(
        "--skip-negative-controls",
        action="store_true",
        help="Skip the four negative-control schema mutation checks",
    )
    parser.add_argument("--output", default=None, help="Optional JSON report path outside tracked source trees")
    args = parser.parse_args(argv)

    if args.postgres_uri:
        report = run_migration_verification_on_uri(
            args.postgres_uri,
            use_target_db_directly=args.use_empty_target_db,
        )
        if not args.skip_negative_controls:
            report["negative_controls_caught"] = run_negative_control_mutations_on_uri(
                args.postgres_uri,
                use_target_db_directly=args.use_empty_target_db,
            )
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
