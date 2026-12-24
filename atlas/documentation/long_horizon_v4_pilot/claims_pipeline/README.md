# Claims pipeline — bounded audit + design slice

Jeremy's fundamental goal, restated as the contract: every claim in a paper
exists in that paper's claim ledger; each paper preferably carries
`paper.md` + `paper_claim_ledger.md`; ledger claims map 1–1 or 1–many to
the DAG; the DAG is larger than the paper claims (papers seeded the
project, they do not bound it); SQL schema and naming map to the JSON DAG
in `dag/`; the whole mapping is verifiable by antijoin. Lean migration is
explicitly **not** in this slice. No mass rename today.

Pin: `dbccpage/omega_codex` main `abd3e1832081` (2026-12-24). DB read-only
(`arlo_ro`), latest snapshot 2026-12-07. Nothing pushed by this slice;
parent pushes to `muse/long-horizon-v4-pilot` (PR #1590).

## Files

- `INVENTORY.md` — 41 ANA dirs, top level FULL, nested PARTIAL.
- `DAG_SQL_NAMESPACES.md` — DAG/JSON/SQL namespaces, recomputed counts.
- `DESIGN.md` — canonical naming, ID convention, ledger schema, mapping
  cardinality, additive SQL, antijoin queries, per-paper migration.

## Headline denominators

| Fact | Count |
|---|---|
| ANA dirs under `atlas/` | 41 |
| Canonical pair `paper.md`+`paper_claim_ledger.md` (top level) | 14/41 |
| Variant stem ledger `<stem>_claim_ledger.md`, no canonical pair | 21/41 |
| No top-level ledger (containers, nested ledgers exist) | 6/41 |
| DAG nodes / edges | 4,802 / 11,231 (manifest + 3 SQL schemas agree exactly) |
| DAG ID prefixes | `OWE-` 2,696, `DER-` 1,923, `TFQ-` 173, `IMG-` 10; `ANA-` 0 |
| Edges attested | 0/11,231 (`LEGACY_UNATTESTED`, `gate_receipts`=0) |

## What this establishes

1. **The naming gap is mostly mechanical.** 19 of 21 variant ledgers are
   stem-matched manuscript/ledger pairs — rename candidates when their
   paper is migrated, subject to deposit-manifest regeneration (LGGR/CODA).
   The 6 containers have no top-level paper unit; register their nested
   sub-papers instead of forcing a synthetic pair.
2. **ANA is not a DAG join key.** Zero DAG nodes carry `ANA-` IDs. The
   ledger↔DAG mapping must be an explicit relation (candidate vs accepted,
   fidelity class), never ID-prefix inference. Local claim IDs are not
   globally unique (`P01`–`P29` in ANA-200); uniqueness is scoped
   `(paper_path, claim_id)`, existing IDs never renumbered or reused.
3. **DAG ⊋ paper claims is structural, and that is fine.** Sampled
   ledgers: ANA-000 196 ID rows/191 unique, ANA-300 `TFQM-01..86`,
   ANA-200 29 active. Against 4,802 DAG nodes the
   DAG-without-paper-claim antijoin is expected large; it is classified
   (seeded-by-paper / DAG-native / unmapped-with-reason), not repaired.
4. **Verification is antijoin, both directions.** Unmapped ledger claims,
   DAG nodes without paper claim, duplicate IDs (within-paper,
   cross-paper, md/yaml drift), stale revision pins. Queries in DESIGN.md;
   SQL additive (`claims_map_candidate`), unexecuted, shrink-to-views fence
   until live-schema confirmation.
5. **Presence ≠ populated.** ANA-051 ledger is one placeholder row;
   ANA-004's "154-row register" has 159 rows in two spellings. Migration
   gate counts dispositions, not files.

## Fences

Nested atlas inventory PARTIAL (search proven incomplete); v1 DAG bytes
not parsed; DB snapshot 2026-12-07 vs git manifest seq 51 (totals agree,
distributions drift); Lean-check denominator 23,661 vs 23,668 still
unreconciled, Git-side; no human review sign-off invented (ANA-000 region
526 units all unreviewed); SQL design unexecuted.

## Next bounded steps (owner-gated)

1. Recursive nested inventory for the 6 containers + sub-paper hosts.
2. Pilot one paper end-to-end (recommend ANA-300: cleanest ledger,
   `TFQM-` prefix already in DAG) — extract, map, antijoin, receipt.
3. Confirm SQL namespace against live schema; execute candidate DDL in
   isolated test DB only.
