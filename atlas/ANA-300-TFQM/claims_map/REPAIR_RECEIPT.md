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
