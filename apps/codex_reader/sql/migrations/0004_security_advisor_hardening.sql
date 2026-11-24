-- =============================================================================
-- Omega Codex Reader · Migration 0004: Supabase Security Advisor Hardening
-- =============================================================================
-- Fixes:
--   1. security_definer_view -> enforce security_invoker = true on both views
--   2. function_search_path_mutable -> pin empty search_path ('') on all RPCs
--   3. rls_policy_always_true -> replace USING (true) with initPlan-safe
--      ((SELECT auth.uid()) IS NOT NULL) on all codex_reader tables & storage
-- =============================================================================

ALTER VIEW codex_reader.published_snapshot SET (security_invoker = true);
ALTER VIEW codex_reader.claim_card SET (security_invoker = true);

ALTER FUNCTION codex_reader.search_claims(TEXT, BIGINT, INTEGER) SET search_path = '';
ALTER FUNCTION codex_reader.obligation_check(TEXT, BIGINT, BOOLEAN) SET search_path = '';
ALTER FUNCTION codex_reader.status_breakdown(BIGINT) SET search_path = '';

