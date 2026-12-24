# Long-horizon v4 — M1 relational contract (staged, not pushed)

Scope: prompt `~/workspace/user/files/long_horizon_prompt_v4_chatgpt.md`
§3 (relational contract/adequacy), §4 (evidence/trust/compression),
§9 (acceptance suite Q01–Q16), designed against the §9 queries.
Additive candidate only. No push, no migration, no live-database access,
no alteration of any existing relation.

## Files

| File | Contents |
|---|---|
| `01_relational_contract.md` | Every required distinction: two states that collapse without it + the §9 query that then answers incorrectly |
| `02_keys_dependencies_constraints.md` | Candidate keys, FDs/MVDs, update rules, lossless/dependency-preservation argument, 3NF/BCNF deviations, enforcement-layer matrix |
| `03_evidence_trust_compression.md` | Witness-scoped evidence, route evaluation, three compression guarantees, AIR-C01/AIR-C02 counterexamples |
| `04_schema_crosswalk.md` | Prompt-named existing relations → candidate; additive delta only; live state observed 2026-12-24; crosswalk cells still hypotheses until checked against observed relations |
| `05_acceptance_mapping.md` | Q01–Q16 → distinction, constraint/query, failing witness, responsible layer, cost status |
| `sql/001_candidate_additive.sql` | PostgreSQL candidate DDL: new schema `m1_candidate` only; no `ALTER`/`DROP` of existing objects |
| `sql/002_queries.sql` | Antijoin (simple + composite), coverage, route-obligation, alias-resolution queries as functions/views |
| `tests/check_m1_finite.py` | Exact finite checks (integers/sets only, no floats): antijoin cases, AIR-C01, AIR-C02, AND/OR, binder discharge, evidence non-combination |
| `RECEIPT.md` | What was run, what was not, fences |

## Status labels (prompt §1)

- DESIGN DECISION: the candidate relations, keys, and the
  alternative = OR-of-ANDs registration semantics.
- CHECKED (finite): the Python model in `tests/` — it checks the
  *logic* of the antijoin/composite rule and the counterexamples on
  the stated finite instances only.
- OPEN: crosswalk cells vs live schema observed read-only 2026-12-24
  (../m0/DB_LIVE_INSPECTION.md; names below were taken from prompt §2/§3
  before inspection and are not yet reconciled cell-by-cell), PostgreSQL
  execution of the candidate DDL (no server available here; exact owed
  command in RECEIPT.md), and every M2a/M3 fact beyond its stated scope.
- Nothing here certifies registration, coverage, or verification of
  any real claim. A filled status column is not extraction (§5) and
  a shape-complete record is not a checker (standing rule).

## Smallest-change principle

Each distinction below is admitted only with a collapsing pair and a
wrong query. Where an existing prompt-named relation plausibly
already carries the distinction, the crosswalk says *extend/verify*,
not *duplicate*. The candidate SQL is a staging fixture for review,
not a proposed second canonical store.
