# ANA-300-TFQM claims-map pilot

AuthorityEffect: None. Candidate mappings only; no accepted registration,
no verification, no Lean migration, no DB write.

Pin: main `abd3e1832081` (paper blob `1e2e01ec…`, ledger blob
`f316f291…`, byte-verbatim). DAG v2 manifest seq 51: 4,802 nodes /
11,231 edges; DB snapshot seq 40 (2026-12-07) counts agree.

## Denominators

| Fact | Count |
|---|---|
| Ledger rows TFQM-01..86 | 86, no duplicates, none missing |
| Paper units (whole paper, structural, unreviewed) | 506; bounded region L1–98: 68 units |
| Paper TFQM mentions | 167 occurrences, all 86 IDs present |
| DAG TFQ- nodes | 173/4,802 |
| DAG nodes mentioning TFQM (upper) | 55; strict pool TFQ∪TFQM-upper 227 |
| Exact TFQM-nn ID in DAG cards/locators/edges | **0** — no exact-ID mapping possible |
| Candidate mapping rows (TF-IDF top-3, cosine≥0.08) | 253, covering 86/86 claims |
| Accepted mappings | **0** (candidate ≠ accepted) |
| Checker disposition | candidate_only 86/86, complete registrations 0, integrity findings 0 |
| DAG-side antijoin (700-node union pool) | 700/700 without complete mapping — classification, not defect |

Top-1 TF-IDF cosine range 0.107–0.325: text similarity is weak evidence;
candidates are review queue, not correspondence. Numeric join TFQM-nn →
TFQ-00nn is a trap (only TFQ-0003 ≤86).

## PR #1592 review repair

1. **Revision binding (P0):** all 253 mapping rows now carry the ledger
   `claim_rev_id` (populated from ledger.tsv; candidates remain
   candidate). Checker: missing bound or ledger revision = `unbound`,
   never current, acceptance fails (`rev_unbound_only`). SQL:
   `mapping_alternative.claim_rev_id NOT NULL CHECK (<> '')`.
2. **One completeness predicate (P1):** SQL views
   `registration_group_state` / `complete_registration` /
   `dispositioned_claim` / `mapped_node` are the single definition;
   every antijoin gate derives from them, and `check_claims_map.py`
   mirrors it. `test_sql_parity.py` extracts the views verbatim,
   executes them in SQLite, and asserts SQL/Python agreement on 8
   fixtures. Fence: SQLite predicate execution ≠ PostgreSQL execution;
   full DDL is pglast parse-checked only, unexecuted against PostgreSQL.
3. **DAG side (P1):** a node is mapped only as a target of a complete
   registration; present targets of incomplete joint groups are
   unmapped on both sides.
4. **Group consistency (P1):** group facts (shape, bound revision,
   expected count, review status, reviewer) live on
   `mapping_alternative`, one row per group — mixed groups
   unrepresentable in SQL, rejected as `inconsistent_alternative_group`
   in the checker. Shape↔target consistency by trigger.
5. **Rendering identity (P2):** `paper_document.document_id` +
   `ledger_entry.source_document_id`; mirror-drift query Q3.3 joins on
   distinct renderings, Q3.1 owns within-rendering duplicates.
6. **Tests:** 34 checker tests (11 new adversarial) + 1 parity test
   (8 fixtures) = 35 OK. `--strict` still exits 1 until human review.
7. CI `pr-fast` `ModuleNotFoundError: anomalon` is the shared stale
   workflow path, separate change, not weakened here.

## Files
ledger.tsv, mapping.tsv, dag_nodes.tsv, dag_tfq.tsv (700-row union),
paper_units.jsonl, mentions.tsv, claims_map.sql (additive, unexecuted
against PostgreSQL), antijoin_queries.sql, check_claims_map.py,
test_check_claims_map.py, test_sql_parity.py, checker_report.json,
REPAIR_RECEIPT.md.

Run: `python3 check_claims_map.py --ledger ledger.tsv --mapping mapping.tsv --dag-nodes dag_nodes.tsv`
Tests: `python3 -m unittest test_check_claims_map test_sql_parity`

## Findings / residuals
- Ledger vocabulary shifts at TFQM-81; 5 rows unescaped `|`; TFQM-11
  statement truncated mid-formula in source; front-matter Package Path
  still old atlas/papers path (historical, preserved).
- Next: human review of 253 candidates → accepted/unmapped-with-reason;
  isolated-PostgreSQL DDL execution; shared CI import repair.
