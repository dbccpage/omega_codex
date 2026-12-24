# M1 receipt

Staged at `~/workspace/long_horizon_v4/work_m1/`. No push, no
migration, no live-database or repository access. Prompt sections
read: §3, §4, §9 (plus §1/§2 names needed for the crosswalk) of
`~/workspace/user/files/long_horizon_prompt_v4_chatgpt.md`.

## Delivered

- `01_relational_contract.md` — all nine §3 required distinctions,
  each with two collapsing states and the §9 query that then answers
  incorrectly; normative simple + composite registration antijoin.
- `02_keys_dependencies_constraints.md` — candidate keys, FDs/MVDs
  for all 34 candidate relations, BCNF/4NF assessment, three named
  deviations with justification, lossless/dependency-preservation
  argument, insert-only update rules, enforcement-layer matrix
  (SQL / projection validation / formal checker / editorial).
- `03_evidence_trust_compression.md` — witness-scoped evidence,
  route-separate evaluation (pooling collapse), conditional/finite/
  countermodel rules, three compression guarantees, AIR-C01
  (flattening/parent) and AIR-C02 (constant observations, no induced
  update) counterexamples, DA-07/DA-12 distinction.
- `04_schema_crosswalk.md` — prompt-named existing relations →
  candidate, additive delta only, alternatives (views / extend
  Studio / refactor Memory / DB-primary) adjudicated for the pilot.
- `05_acceptance_mapping.md` — Q01–Q16 → constraint, query, failing
  witness, layer; costs unmeasured at M1.
- `sql/001_candidate_additive.sql` — 34 tables in new schema
  `m1_candidate` only; composite (claim, revision) FKs,
  one-revision-per-claim-per-release PK, nonempty-accepted-
  alternative deferred trigger. No ALTER/DROP of existing objects.
- `sql/002_queries.sql` — `missing_units_simple` (§3 verbatim
  semantics), `missing_units_composite`, `unattached_spans`,
  `resolve_alias`, `external_obligations`,
  `inferences_missing_slots`, `routes_surviving_retraction`.
- `tests/check_m1_finite.py` — exact finite model (sets/integers).

## Run

`python3 tests/check_m1_finite.py` → 20 PASS, 0 failures, exit 0.
Covers: three-unmapped→three witnesses, partial two-clause bundle,
joint vs alternative registration, stale revision, empty
alternative, weak candidate, duplicate-join witness uniqueness,
AND/OR retraction, identical-text binder discharge, evidence
non-combination, AIR-C01, AIR-C02 (incl. exhaustive no-induced-
update over im(q)).

## Not run / fences

- SQL **not executed**: no PostgreSQL server in this environment.
  Syntax and trigger behavior are unverified; logic is checked only
  via the finite model above. Do not apply without isolated-DB test.
- Existing-schema state **BLOCKED/unverified**: crosswalk names come
  from the prompt, not inspection. M0 must confirm which distinctions
  existing relations already carry; candidate tables should shrink
  to views/extensions accordingly — no duplicate owner intended.
- Named gaps: Q13 license/origin columns (M4), full temporal
  exclusion (needs `btree_gist` decision), bitemporal registry
  audit, rule-registry replacement for the `authority:%` convention
  in `inferences_missing_slots`, span byte-interval completeness
  (projection-validation diff, not SQL alone).
- Nothing here registers, verifies, or covers any real claim;
  M2a/M3 evidence is separate work.
