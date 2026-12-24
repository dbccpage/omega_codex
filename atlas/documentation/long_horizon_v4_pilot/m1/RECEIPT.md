# M1 receipt — PR1590 SQL P0/P1 repair

Repair staged at
`~/workspace/long_horizon_v4_repair/stage/atlas/documentation/long_horizon_v4_pilot/m1/`
(`sql/`, `tests/`, this receipt only), from sources in
`~/workspace/long_horizon_v4/stage/atlas/documentation/long_horizon_v4_pilot/m1/`.
No push, no migration, no database writes, no live/Jeremy database
touched. The M1 prose docs `01_`–`05_` are restaged and synced to
the repaired SQL (35 tables, `alternative_target` signature,
fidelity admissibility, transitive retraction); README is not
restaged.

## Repairs

1. **Nonempty accepted alternative, both tables.** Deferred
   constraint triggers `alternative_nonempty_on_alternative` and
   `alternative_nonempty_on_target`, each
   `AFTER INSERT OR UPDATE OR DELETE ... DEFERRABLE INITIALLY
   DEFERRED`, sharing `require_nonempty_alternative()` scoped to the
   touched alternative(s) (OLD and NEW on UPDATE). Deleting or
   moving away the last target of an accepted alternative fails at
   commit; delete-and-replace inside one transaction passes;
   deleting the alternative itself passes.
2. **Ownership/revision consistency.** `alternative_target` gains
   `unit_id` with composite FK
   `(alternative_id, unit_id) -> registration_alternative
   (alternative_id, unit_id)`, so a target naming another unit than
   its alternative's owner is unrepresentable. `fidelity` and
   `direction` get CHECK vocabularies (fidelity: `exact`, `stronger`
   = stronger with checked entailment, `specialization`,
   `finite_instance`, `integer_reformulation`,
   `implementation_check`, `countermodel`, `unresolved_candidate`;
   direction: `equivalent`, `target_implies_unit`,
   `unit_implies_target`, `target_refutes_unit`, `unresolved`).
   `required_scope` (same weaker-scope vocabulary, default `exact`)
   lives on `asserted_unit`, not the alternative, so an alternative
   cannot downgrade the demand it is judged against.
3. **Fidelity admissibility.** `fidelity_admissibility_policy` holds
   14 explicit admissible `(fidelity, direction, required_scope)`
   rows; absence is inadmissible, including unknown/NULL vocabulary
   and every direction mismatch. `fidelity_admissible(fidelity,
   direction, required_scope)` is an EXISTS over that table.
   `exact`/`equivalent` and `stronger`/`target_implies_unit` are
   admissible for `exact` scope (and every weaker scope, which they
   entail); `specialization`/`finite_instance`/
   `integer_reformulation`/`implementation_check` only for their
   matching `required_scope`; `countermodel` and
   `unresolved_candidate` never. `missing_units_composite` now
   requires every target of the registering alternative to be both
   in the release at the bound revision and fidelity-admissible;
   `accepted_exact_link` likewise requires an admissible direction.
4. **Transitive retraction closure.** `claim_dependency_edge` view
   (inference premise edges, release-independent; accepted-route
   obligation and route-premise edges, release-scoped) plus a
   `WITH RECURSIVE` closure in `routes_surviving_retraction`, seeded
   per candidate route from its own premises/obligations (candidate
   routes stay distinct: a clean sibling route survives), expanding
   through `premise_use -> inference conclusion -> premise_use ...`
   with obligations entering at every level. Recursive `UNION`
   deduplication makes cycles terminate. Target revision itself
   retracted returns no routes.
5. **Tests.** `tests/check_m1_finite.py` extended (below).

Also: SQL functions pin `SET search_path = m1_candidate, public`;
table count 34 → 35 (`fidelity_admissibility_policy`).

## Run

`python3 tests/check_m1_finite.py` → **84 PASS, 0 failures, exit 0**
(20 pre-existing checks unchanged + 64 new). Evidence classes, kept
separate:

- *Pure-Python finite models*: fidelity accept/reject combos (20,
  incl. direction mismatches, countermodel, unknown/NULL fail-closed);
  composite antijoin with fidelity (specialization/finite-instance
  target in release does not register an exact-scope unit, stronger
  does, matching weaker scope does, joint exact+specialization does
  not); nonempty-alternative at commit granularity (empty-after-delete
  fails, delete+replace passes, move-away fails, accept-empty fails,
  delete-alternative passes); ownership insertability; transitive
  retraction (A<-B<-retracted killed, direct-only predicate shown
  false-surviving it, level-2 obligation, three-level chain, cycles
  with/without retracted, self-loop, target-retracted).
- *In-memory SQLite mirror* of the relational subset (adapted syntax
  only: placeholders, policy EXISTS inlined): composite-FK mismatch
  rejected, bogus fidelity/direction/`required_scope` rejected by
  CHECK, policy predicate, composite antijoin end-to-end, recursive
  CTE closure (transitive + level-2 obligation killed, clean sibling
  and clean cycle survive, direct-only false-survivors shown, cycle
  reaching retracted killed).
- *Source-text drift guards*: seeded policy rows in `001` equal the
  Python `POLICY` set; both deferred triggers, composite FK,
  `fidelity_admissible` use and `WITH RECURSIVE` present in the SQL
  text. Text checks, not execution.

## Not run / fences

- **PostgreSQL DDL still unexecuted**: no PostgreSQL server in this
  environment (`psql`/`postgres` absent), and none was installed.
  Deferred constraint triggers firing at commit and the plpgsql body
  are modelled in Python, not executed; SQLite execution above is
  not PostgreSQL execution. Syntax was hand-reviewed only. Do not
  apply without an isolated-DB test (apply `001`, then `002`, then
  exercise: delete-last-target commit failure, delete+replace commit
  success, composite-FK mismatch, specialization-vs-exact-scope
  antijoin, A<-B<-retracted closure).
- Conservative-union fence on retraction: below the candidate route,
  the closure unions every inference concluding a reached revision
  and every accepted route for it in the release, because
  `premise_use` does not record which sub-support it selects. A
  route reachable to the retracted revision only through an
  alternative sub-support with a clean sibling is reported
  non-surviving — false kill, never false survivor. Recording the
  selected sub-support per `premise_use` is the refining schema
  change; not smuggled into this repair. Obligations count whether
  or not a binder discharges them (as before); loosening is policy.
- `fidelity_admissibility_policy` is writable data: who may change
  policy rows (grants/roles) is unaddressed in the candidate schema.
- Existing-schema state was observed read-only 2026-12-24
  (../m0/DB_LIVE_INSPECTION.md); crosswalk names came from the prompt
  and remain unreconciled cell-by-cell against observed relations.
  Named gaps there (Q13 license/origin, temporal exclusion,
  `authority:%` convention, span-interval completeness) are unchanged.
- Disposable-PostgreSQL execution owed, exact command (isolated DB only,
  never production): `createdb m1_candidate_test && psql -v ON_ERROR_STOP=1
  -d m1_candidate_test -f sql/001_candidate_additive.sql -f sql/002_queries.sql`
  then exercise delete-last-target commit failure, delete+replace success,
  composite-FK mismatch, specialization-vs-exact antijoin, retraction
  closure; also run `../m0/db_staging_fixture.sql` and the corrected
  `../m0/db_inspection_readonly.sql` there. No psql/postgres/docker in
  this environment 2026-12-24, so none of that ran here.
- Nothing here registers, verifies, or covers any real claim.
