# DB role recommendation — replace `BYPASSRLS` on `arlo_ro` with a narrow audit role

Status: recommendation only. Arlo made no DB writes. Every statement
below is for Jeremy to review and execute himself, as a superuser or
role-admin, on the target database.

## Situation

On 2026-12-24 Jeremy granted `BYPASSRLS` to `arlo_ro` so the
`omega_memory` RLS-protected tables could be read for the M0 inspection
(the staged `db_inspection_readonly.sql` had previously been BLOCKED
for lack of DB access; catalog figures in the staged docs, e.g. 23
`omega_memory` tables, are supplied, not recomputed).

`BYPASSRLS` is far broader than that need:

- It bypasses **every** row-level security policy in **every** schema,
  including `FORCE ROW LEVEL SECURITY` tables, and applies to tables
  created in the future — not just `omega_memory`, not just today.
- It is a role attribute, so it silently travels with every session,
  script, and tool that connects as `arlo_ro`, with no per-query trace
  of when the bypass was actually needed.
- It does not by itself grant table privileges, but combined with
  whatever `SELECT` grants `arlo_ro` holds (or later receives), it
  removes the row-level fence entirely.

The read need is real but narrow: catalog/RLS inventory plus `SELECT`
on named schemas for a bounded audit window. That is expressible
without `BYPASSRLS`.

## Recommendation

Create a dedicated **audit group role** with all of:

1. **SELECT-only** — `USAGE` on the named schemas, `SELECT` on their
   tables (and default privileges so new tables in those schemas are
   covered deliberately, not accidentally — see the fence in §2).
   No `INSERT`/`UPDATE`/`DELETE`, no DDL, no function execution beyond
   what `PUBLIC` already has.
2. **No `BYPASSRLS`, no `SUPERUSER`, no `CREATEDB`/`CREATEROLE`,
   no replication.** RLS applies to it normally.
3. **Per-schema SELECT policies** naming the audit role explicitly
   (`FOR SELECT TO omega_audit_ro USING (true)`), added only to the
   RLS-enabled tables in the named schemas. `USING (true)` is the
   honest form of "audit read of this schema": the breadth is visible
   in `pg_policies`, scoped to named schemas, and droppable in one
   statement per table — unlike `BYPASSRLS`, which is invisible at the
   table. Where a schema holds rows the audit should not see, narrow
   the `USING` predicate or drop that table from the list; do not
   widen the role instead.
   - Alternative where adding policies to production tables is
     unwanted: **security-definer views** in a separate `audit` schema
     (one view per table, owned by a dedicated non-login owner role),
     granting the audit role `SELECT` on the views only. Fences: a view
     normally runs with its owner's rights and the owner is exempt from
     RLS unless `FORCE ROW LEVEL SECURITY` is set, so the view owner
     must be a purpose-built role and each view's column list is the
     real access decision; on PostgreSQL 15+ prefer
     `security_invoker = true` views plus policies if the point is to
     keep RLS in force rather than route around it. The policy route
     above is simpler and keeps one access mechanism; views are the
     fallback if policy changes on live tables are the blocker.
4. **Time-boxed.** Membership in the audit role is granted for the
   audit window and revoked at its end (§5). PostgreSQL has no expiry
   on role membership, so the box is enforced by the revoke step —
   put it on the calendar when granting, or use the dedicated-login
   variant in §4 with `VALID UNTIL`, which the server enforces.
5. **`BYPASSRLS` revoked from `arlo_ro`** once the audit role is
   verified working (§3, then §5). Order matters: verify the narrow
   path first, then remove the broad one, so access is never silently
   broken nor silently left broad.

Schemas named below are the M0 inspection set
(`codex_studio`, `omega_memory`, `codex_derivations`, `eschaton_lean`,
`omega_library`). Trim the list to what the current audit actually
needs — `omega_memory` alone may suffice — before executing.

## 1. Pre-checks (read-only)

```sql
-- Current attributes of arlo_ro and anything it inherits from.
SELECT rolname, rolsuper, rolbypassrls, rolcanlogin, rolvaliduntil
FROM pg_roles
WHERE rolname = 'arlo_ro'
   OR oid IN (SELECT roleid FROM pg_auth_members
              WHERE member = 'arlo_ro'::regrole);

-- Which tables in the audit schemas actually have RLS on.
SELECT schemaname, tablename, rowsecurity, forcerowsecurity
FROM pg_tables
WHERE schemaname IN ('omega_memory','codex_studio','codex_derivations',
                     'eschaton_lean','omega_library')
ORDER BY 1, 2;

-- Existing policies on those tables (so the audit policy is additive
-- and its name does not collide).
SELECT schemaname, tablename, policyname, cmd, roles, qual
FROM pg_policies
WHERE schemaname IN ('omega_memory','codex_studio','codex_derivations',
                     'eschaton_lean','omega_library')
ORDER BY 1, 2, 3;
```

If `arlo_ro` inherits `BYPASSRLS`/`SUPERUSER` through a membership
rather than holding it directly, the revoke in §5 must target that
membership/role instead — check the first query's output before
assuming.

## 2. Create the audit role and grants

```sql
BEGIN;

-- Group role: cannot log in, no bypass, nothing extra.
CREATE ROLE omega_audit_ro
  NOLOGIN NOSUPERUSER NOBYPASSRLS NOCREATEDB NOCREATEROLE NOREPLICATION;

-- Schema access + SELECT on existing tables, per named schema.
-- Repeat/trim per schema actually needed.
GRANT USAGE ON SCHEMA omega_memory TO omega_audit_ro;
GRANT SELECT ON ALL TABLES IN SCHEMA omega_memory TO omega_audit_ro;

-- Fence: default privileges make FUTURE tables in the schema
-- audit-readable automatically. Include only if that is intended;
-- otherwise omit and grant per-table as new tables appear.
-- ALTER DEFAULT PRIVILEGES IN SCHEMA omega_memory
--   GRANT SELECT ON TABLES TO omega_audit_ro;

COMMIT;
```

Then the per-table SELECT policies for RLS-enabled tables. Run once
per schema (shown for `omega_memory`); it creates one clearly-named
policy per RLS-enabled table and skips tables that already have it:

```sql
DO $$
DECLARE r record;
BEGIN
  FOR r IN
    SELECT schemaname, tablename
    FROM pg_tables
    WHERE schemaname = 'omega_memory' AND rowsecurity
  LOOP
    IF NOT EXISTS (SELECT 1 FROM pg_policies
                   WHERE schemaname = r.schemaname
                     AND tablename  = r.tablename
                     AND policyname = 'omega_audit_ro_select') THEN
      EXECUTE format(
        'CREATE POLICY omega_audit_ro_select ON %I.%I '
        'FOR SELECT TO omega_audit_ro USING (true)',
        r.schemaname, r.tablename);
    END IF;
  END LOOP;
END $$;
```

Note: tables **without** RLS enabled need no policy — the `SELECT`
grant alone governs them, which is itself worth noticing in the
pre-check output: if a sensitive table has `rowsecurity = false`, the
grant in §2 already exposes it to the audit role, policy or not.

Grant membership for the audit window:

```sql
GRANT omega_audit_ro TO arlo_ro;
```

## 3. Verify before revoking anything

```sql
-- Attributes: audit role must show bypass = false, super = false.
SELECT rolname, rolsuper, rolbypassrls, rolcanlogin
FROM pg_roles WHERE rolname IN ('arlo_ro', 'omega_audit_ro');

-- Policies created, and only where intended.
SELECT schemaname, tablename, policyname, cmd, roles
FROM pg_policies WHERE policyname = 'omega_audit_ro_select'
ORDER BY 1, 2;

-- Privilege shape: SELECT yes, writes no (sample per schema/table).
SELECT has_table_privilege('omega_audit_ro', 'omega_memory.claim_versions', 'SELECT') AS can_select,
       has_table_privilege('omega_audit_ro', 'omega_memory.claim_versions', 'INSERT') AS can_insert,
       has_table_privilege('omega_audit_ro', 'omega_memory.claim_versions', 'UPDATE') AS can_update,
       has_table_privilege('omega_audit_ro', 'omega_memory.claim_versions', 'DELETE') AS can_delete;
-- (Substitute a table confirmed to exist by the §1 inventory;
--  claim_versions is a supplied name from the staged docs.)
```

Functional test as the audit role, in a transaction that rolls back.
Note `SET ROLE` drops `BYPASSRLS`-style attributes of the session role
for privilege purposes, so this genuinely exercises the policy path
even while `arlo_ro` still holds `BYPASSRLS`:

```sql
BEGIN TRANSACTION READ ONLY;
SET LOCAL ROLE omega_audit_ro;
SELECT current_user, session_user;
-- The actual audit read that motivated the grant, e.g.:
SELECT count(*) FROM omega_memory.claim_versions;
ROLLBACK;
```

Negative test — a write attempt must fail with permission denied
(run in its own transaction; expect an error, then roll back):

```sql
BEGIN;
SET LOCAL ROLE omega_audit_ro;
INSERT INTO omega_memory.claim_versions DEFAULT VALUES;  -- expect: permission denied
ROLLBACK;
```

## 4. Time-boxing

Preferred enforcement is a dedicated login whose password expiry the
server checks, instead of membership on the standing `arlo_ro` login:

```sql
CREATE ROLE arlo_audit LOGIN NOSUPERUSER NOBYPASSRLS
  NOCREATEDB NOCREATEROLE NOREPLICATION
  VALID UNTIL '2026-12-31 23:59:59 America/New_York';  -- set the real window end
GRANT omega_audit_ro TO arlo_audit;
-- Set its password interactively; never in a script or doc:
--   \password arlo_audit
```

If membership on `arlo_ro` (§2) is used instead, the time box is the
§5 revoke executed at the window's end — schedule it at grant time.
Either way, record the window end next to the grant; an audit role
with no recorded end date is a standing grant.

## 5. Revoke `BYPASSRLS` and close the window

Once §3 passes, remove the broad attribute (this is the point of the
exercise; do not leave it "just in case"):

```sql
ALTER ROLE arlo_ro NOBYPASSRLS;
```

At the end of the audit window, remove the audit access itself —
membership first, then, if the audit is fully closed, the policies
and role:

```sql
-- End of window: cut access.
REVOKE omega_audit_ro FROM arlo_ro;
-- and/or, for the dedicated login:
ALTER ROLE arlo_audit NOLOGIN;
REVOKE omega_audit_ro FROM arlo_audit;

-- Full teardown (only when no further audit is planned):
DO $$
DECLARE r record;
BEGIN
  FOR r IN
    SELECT schemaname, tablename FROM pg_policies
    WHERE policyname = 'omega_audit_ro_select'
  LOOP
    EXECUTE format('DROP POLICY omega_audit_ro_select ON %I.%I',
                   r.schemaname, r.tablename);
  END LOOP;
END $$;
REVOKE SELECT ON ALL TABLES IN SCHEMA omega_memory FROM omega_audit_ro;
REVOKE USAGE ON SCHEMA omega_memory FROM omega_audit_ro;
DROP ROLE omega_audit_ro;
-- DROP ROLE arlo_audit;  -- if the dedicated login was created
```

Final verification after revoke/teardown:

```sql
SELECT rolname, rolsuper, rolbypassrls FROM pg_roles
WHERE rolname IN ('arlo_ro', 'omega_audit_ro', 'arlo_audit');
-- Expect: arlo_ro bypass = false; audit roles absent or NOLOGIN.

SELECT count(*) AS audit_policies_remaining FROM pg_policies
WHERE policyname = 'omega_audit_ro_select';
-- Expect 0 after full teardown.
```

## What this does not establish

- That the live schema matches the staged M0 inventory (table counts
  and names such as `omega_memory.claim_versions` are supplied from
  the staged docs, not recomputed here; §1 re-derives them live).
- That `USING (true)` is the right row scope for every table — that is
  Jeremy's call per schema/table at execution time.
- Anything about application roles' own RLS policies; this only
  replaces the audit read path that `BYPASSRLS` was covering.
