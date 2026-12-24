# ANA-300-TFQM claims-map pilot

AuthorityEffect: None. Candidate mappings only; no accepted registration,
no verification, no Lean migration, no DB write. SQL unexecuted.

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
| Checker disposition | candidate_only 86/86, undispositioned 0, duplicates 0 |
| DAG-side antijoin (700-node union pool) | 700/700 without accepted mapping — classification, not defect |

Top-1 TF-IDF cosine range 0.107–0.325: text similarity is weak evidence;
candidates are review queue, not correspondence. Numeric join TFQM-nn →
TFQ-00nn is a trap (only TFQ-0003 ≤86).

## Files
ledger.tsv, mapping.tsv, dag_nodes.tsv, dag_tfq.tsv (700-row union),
paper_units.jsonl, mentions.tsv, claims_map.sql (additive, unexecuted),
antijoin_queries.sql, check_claims_map.py + tests (23 OK),
checker_report.json.

Run: `python3 check_claims_map.py --ledger ledger.tsv --mapping mapping.tsv --dag-nodes dag_nodes.tsv`
`--strict` exits 1 until human review accepts/unmaps each claim.

## Findings / residuals
- Ledger vocabulary shifts at TFQM-81; 5 rows unescaped `|`; TFQM-11
  statement truncated mid-formula in source; front-matter Package Path
  still old atlas/papers path (historical, preserved).
- Next: human review of 253 candidates → accepted/unmapped-with-reason;
  widen pool to 473 provenance nodes where top-1 margin weak; shared
  Lean/doc locator upgrade; isolated-DB DDL test.
