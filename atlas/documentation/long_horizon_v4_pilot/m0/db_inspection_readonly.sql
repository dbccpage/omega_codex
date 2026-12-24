-- M0 DB inspection: READ-ONLY. Original run BLOCKED; live inspection later
-- executed read-only 2026-12-24 (see DB_LIVE_INSPECTION.md). This corrected
-- script as a file has NOT been re-run live; catalog counts are observed
-- evidence from that session, not output of this exact file.
-- Run only in a read-only transaction on an authorized replica/snapshot.
-- Supplied catalog (historical, Appendix A): SHA-256 8324c54f9d130d4f2bec7a2b49de6a310261072938e58c6b3ce951ab950ffbb5
-- Supplied catalog said 15 codex_derivations, 23 omega_memory, 9 eschaton_lean
-- tables; all three verified exact live 2026-12-24 (DB_LIVE_INSPECTION.md).
BEGIN TRANSACTION READ ONLY;
SET LOCAL statement_timeout = '60s';
SELECT version() AS server_version, current_database() AS db, current_user AS role,
       pg_is_in_recovery() AS in_recovery, now() AS observed_at;
SELECT extname, extversion FROM pg_extension ORDER BY 1;
-- Schemas of interest: documented vs deployed. Observed live 2026-12-24:
-- codex_derivations 15 tables, codex_studio 36+1 partitioned, eschaton_lean 9,
-- omega_library 9, omega_memory 23; codex_search 0 tables/6 functions (not in
-- table queries below), public empty.
SELECT nspname FROM pg_namespace
 WHERE nspname IN ('codex_studio','omega_memory','codex_derivations','eschaton_lean','omega_library')
 ORDER BY 1;
-- Tables/views/functions, exact catalog inventory (not row counts)
SELECT table_schema, table_name, table_type FROM information_schema.tables
 WHERE table_schema IN ('codex_studio','omega_memory','codex_derivations','eschaton_lean','omega_library')
 ORDER BY 1,2;
SELECT n.nspname AS schemaname, c.relname AS tablename,
       c.reltuples::bigint AS est_rows_label_estimate_only
  FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace
 WHERE n.nspname IN ('codex_studio','omega_memory','codex_derivations','eschaton_lean','omega_library')
   AND c.relkind IN ('r','p') ORDER BY 1,2;
-- Constraints incl. FK to Studio lead; indexes; triggers; RLS/permissions
SELECT connamespace::regnamespace AS schema, conrelid::regclass AS tbl, conname, contype,
       pg_get_constraintdef(oid) AS def FROM pg_constraint
 WHERE connamespace::regnamespace::text IN ('codex_studio','omega_memory','codex_derivations','eschaton_lean','omega_library')
 ORDER BY 1,2,3;
SELECT schemaname, tablename, indexname, indexdef FROM pg_indexes
 WHERE schemaname IN ('codex_studio','omega_memory','codex_derivations','eschaton_lean','omega_library') ORDER BY 1,2,3;
SELECT event_object_schema, event_object_table, trigger_name, action_timing, event_manipulation
  FROM information_schema.triggers
 WHERE event_object_schema IN ('codex_studio','omega_memory','codex_derivations','eschaton_lean','omega_library') ORDER BY 1,2,3;
SELECT schemaname, tablename, rowsecurity FROM pg_tables
 WHERE schemaname IN ('codex_studio','omega_memory','codex_derivations','eschaton_lean','omega_library') ORDER BY 1,2;
SELECT n.nspname AS schema, p.proname, pg_get_function_identity_arguments(p.oid) AS args, l.lanname
  FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace JOIN pg_language l ON l.oid=p.prolang
 WHERE n.nspname IN ('codex_studio','omega_memory','codex_derivations','eschaton_lean','omega_library') ORDER BY 1,2;
-- Scoped exact counts: uncomment per-table after inventory confirms existence (template).
-- SELECT 'omega_memory.claim_versions' AS rel, count(*) AS exact_rows,
--        count(DISTINCT claim_id) AS distinct_claims FROM omega_memory.claim_versions;
-- Questions (§2): claim/term/snapshot revisions & unchanged payloads; inference_steps grouping
-- origins & set-key loss; evidence_links/verification_runs/gate_receipts version joins;
-- codex_derivations truncation/path-reuse; eschaton_lean source/decl coverage & overlap;
-- Studio snapshot as-of semantics; sync/seal/embedding scope. Each needs column names from
-- the inventory above first -- do not guess columns. Estimates (reltuples) != exact counts;
-- zero estimate != empty relation.
ROLLBACK;
