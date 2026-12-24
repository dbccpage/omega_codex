# PR #1592 repair receipt

Verified against staged pilot at `e4817b17` before repair: mapping.tsv
253/253 rows empty `claim_rev_id`; Q1.1 accepted-any-row gate; DAG-side
counted individual accepted rows; no group relation; mirror query keyed
on `ledger_blob` only. All five findings confirmed in source.

## Changes (changed files only; dag_nodes.tsv etc. unchanged on branch)
- `mapping.tsv`: `claim_rev_id` populated from ledger for all 253 rows;
  `expected_target_count=1` added (singleton alternative groups).
  review_status unchanged: candidate 253, accepted 0.
- `check_claims_map.py`: mandatory revision binding (unbound ≠ current);
  alternative-group consistency rejection; single completeness predicate
  computing complete registrations first; claim disposition and DAG-side
  mapped nodes both derived from complete registrations only; new
  disposition classes `rev_unbound_only`, `inconsistent_group_only`;
  `complete_registrations` / `unbound_mappings` in report.
- `claims_map.sql`: `mapping_alternative` group relation (shape/revision/
  expected/status/reviewer structural, claim_rev_id NOT NULL non-empty);
  target rows carry target facts only; shape↔target triggers;
  `paper_document.document_id` + `ledger_entry.source_document_id`
  rendering identity; PARITY-marked predicate views
  (`registration_group_state`, `complete_registration`,
  `dispositioned_claim`, `mapped_node`).
- `antijoin_queries.sql`: every gate derives from the predicate views;
  Q3.1 within-rendering duplicates vs Q3.3 cross-rendering mirror drift.
- `test_check_claims_map.py`: +11 adversarial tests (missing bound/ledger
  revision, incomplete joint maps neither side, extra target, mixed
  shape/status/expected/revision groups, missing expected, complete
  joint). Helper defaults expected_target_count by shape.
- `test_sql_parity.py` (new): extracts PARITY views verbatim from
  claims_map.sql, executes in SQLite, 8 fixtures vs Python checker.
- `checker_report.json`: regenerated. candidate_only 86/86, complete
  registrations 0, integrity findings 0, unbound 0, DAG 700/700 without
  complete mapping. `--strict` exit 1 (correct until human review).
- `README.md`: repair section + fences.

## Verification actually run
- `python3 -m unittest test_check_claims_map test_sql_parity` — 35 OK.
- pglast (libpg_query) parse: claims_map.sql 34 statements OK;
  antijoin_queries.sql 23 statements OK (psql vars replaced by literals
  for parse check only).
- Checker on real TSVs: exit 0; `--strict` exit 1.

## Fences / not established
- No PostgreSQL execution: no local PostgreSQL available; Jeremy's DB
  not written. SQLite parity covers predicate views only, not triggers/
  constraints/FKs. Isolated-PostgreSQL run still owed.
- Candidates remain unaccepted (253 candidate, 0 accepted); no claim
  promoted by this repair.
- CI `pr-fast` anomalon import failure is the shared stale workflow
  path — separate change, not repaired or weakened here.
- AuthorityEffect: None.

## Round 2 (registration integrity, head 84eab399 review)

Reproduced before repair: (1) accepted unmapped group with zero
carrier rows complete in SQL, incomplete in Python; (2) conflicting
current revisions r1+r2 complete in SQL and in Python when bound row
first, incomplete when reversed (order-dependent); (3) alternative
expected=1 with 2 targets complete in SQL, rejected in Python;
(4) ledger_projection/ledger_entry FKs referenced document_id alone
(cross-paper provenance representable); (5) concatenated target
identity counted ('a/b','c') and ('a','b/c') as one; (6) blank
reviewer accepted group complete in Python (SQL CHECK allowed
whitespace). PR-body checker count 23/23 was stale vs 35 tests.

Changes (claims_map/ only): claims_map.sql (composite FKs +
UNIQUE(paper_id,document_id), reviewer btrim CHECK, predicate view
restructured: carrier_rows/valid_unmapped_carriers, unique-current-
revision currency, alternative upper bound, composite-pair target
counting); check_claims_map.py (revision set per claim,
ambiguous_revision_only + ambiguous_mappings + conflict finding,
blank/mixed reviewer group rejection, alternative present-count
bound, explicit unmapped carrier rule); test_sql_parity.py (15
fixtures with explicit expected complete sets asserted per
implementation, static composite-FK/reviewer/no-concat assertions);
test_check_claims_map.py (+4 round-2 tests);
test_postgres_execution.py (new, optional pgserver/psycopg, skips
without them); checker_report.json regenerated; README updated.
mapping.tsv untouched: 253 candidate, 0 accepted, none promoted.

Verification actually run:
- Baseline at 84eab399: 35 tests OK. After repair:
  `python3 -m unittest test_check_claims_map test_sql_parity
  test_postgres_execution` — 41 tests, OK (skipped=1, no pgserver in
  system python). Same suite under venv with pgserver+psycopg+pglast:
  41 OK, no skips.
- Disposable PostgreSQL 16.2 (pgserver bundle, temp dir/socket,
  discarded; production DB not touched): full claims_map.sql DDL
  executes; cross-paper projection/entry inserts FK-rejected; blank
  reviewer CHECK-rejected; reasonless unmapped carrier
  trigger-rejected; registration_group_state complete set exactly
  {C4 joint collision-pair (present=2), C5 valid unmapped, C6 exact},
  empty-unmapped/conflicting-revision/over-cardinality incomplete;
  antijoin_queries.sql executes (psql vars substituted).
- pglast parse: claims_map.sql 34 statements, antijoin 23, OK.
- Checker on real TSVs exit 0, --strict exit 1; candidate_only
  86/86, complete 0, findings 0.

Fences: PostgreSQL execution is disposable-instance only (16.2
bundle), not Jeremy's production DB and not a deployment; candidate
mappings remain unreviewed assertions, AuthorityEffect: None; CI
state as observed on push, not claimed.
