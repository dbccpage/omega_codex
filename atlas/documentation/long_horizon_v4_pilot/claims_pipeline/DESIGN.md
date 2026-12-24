# Canonical paper / claim-ledger / DAG mapping — design draft

Status: DESIGN DRAFT, staged only. AuthorityEffect: None. No push, no rename,
no renumbering, no production DB write, no status promotion. SQL below is
unexecuted candidate DDL/queries (additive schema only), in the same fence as
the M1 candidate (`m1_candidate`): shrink to views/extensions wherever M0
live-schema inspection shows an existing relation already carries the
distinction. A filled mapping row is a *candidate assertion of correspondence*,
not registration, not verification, and not a checker result.

Inputs (evidence classes labelled):

- Staged pilot `atlas/documentation/long_horizon_v4_pilot/` (M0/M1/M2a/M3),
  baseline `35f96c06`, main at M0 `abd3e183` (#1589). M2a region:
  `atlas/ANA-000-ONE-ALEPH/paper.md` lines 1–622 at pin `35f96c06`.
- Two live repo samples read 2026-12-24 via GitHub connector (sequential,
  no 429): `atlas/ANA-000-ONE-ALEPH/paper_claim_ledger.md`
  (blob `9e8acea7…`) and `atlas/ANA-301-QM-FROM-CLASSICAL-ACTION/paper_claim_ledger.yaml`
  (blob `ade3c1cb…`); `dag/v2/` listing at `abd3e183`
  (manifest blob `7c719d65…`). One code search: `ONE-ENC-02` in `path:dag`
  returned 0 hits — a sample result, not proof no DAG node corresponds.

## 1. Mapping coverage sample (what the pilot actually shows)

### 1.1 Naming coverage over the 11 M0 anchors (`m0/anchors.tsv`, listing-level)

| Class | Count | Anchors |
|---|---|---|
| `paper.md` + `paper_claim_ledger.md` at top level | 7/11 | ANA-000, ANA-200, ANA-300, ANA-301, ANA-302, ANA-311, ANA-320 |
| Neither at top level (band/container dirs) | 4/11 | ANA-007, ANA-008 (numbered sub-papers), ANA-310 (`paper/` subdir, `manuscripts/`), ANA-999 (research subdirs) |

Variants observed inside otherwise-canonical dirs, all to be preserved, not
mass-renamed: ANA-301 also has `paper_claim_ledger.yaml` + `source_map.yaml`;
ANA-311 also has `paper_claim_ledger.snippet.md` and its own
`majorana_research_dag.{json,md}`; ANA-200 additionally carries named
sub-ledgers (`big_bang_and_the_gtoc_universe_claim_ledger.md`,
`constraint_closure_…_claim_ledger.md`, `constraint_closure_l1_toy_model_claim_ledger.md`)
beside the canonical pair; ANA-000 also has `CONSOLIDATION_LEDGER.md` and
`paper_change_log.md`. Global (non-paper) ledgers exist separately and are
not paper ledgers: `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
(10.5 MB) + `atlas_claim_map.yaml` (9.2 MB), `atlas/documentation/anomalon_cosmos/claim_ledger.md`,
`dag/terms_ledger.md` (sizes/blob SHAs from M0 manifest; bodies not read).

Fence: M0's report text says ANA-302/ANA-320 show no `paper.md`, but
`anchors.tsv` entry lists for both include `paper.md`,
`paper_change_log.md`, `paper_claim_ledger.md`. This draft follows the TSV
listing; reconcile before citing either.

### 1.2 ANA-000 bounded region (M2a): mention ≠ mapping ≠ coverage

- 415 contiguous spans, 47,869/47,869 bytes, uncovered `[]` (bounded coverage
  of the region only). 526 assertion units, **all `unreviewed`**,
  `reviewed_resolution: null` for 526/526. Kinds: paragraph 392, list_item
  108, table_row 18, equation 8. Roles: asserts 474, countermodel 19,
  historical 15, definition 10, obligation 5, cites 2, restates 1.
- 310/526 units carry ≥1 candidate claim-ID mention; 216/526 carry none.
  This is a *mention* statistic from heuristic clause splitting. It is not a
  coverage percentage: a mention (e.g. `ONE-EXT-LATER` in 89 units,
  `ONE-GRM-09` in 29) does not assert that the unit is registered by that
  claim, and a unit with no ID mention is not thereby unmapped — most prose
  units are context, restatement, or sub-clauses of a ledger claim.
- 21 distinct IDs mentioned in scope; 18 match a ledger row exactly;
  **TS-01/TS-03/TS-04 are mentioned in the paper (and in the ANA-300 review)
  with no exact ANA-000 ledger row** — the canonical "paper assertion without
  ledger entry" witness. TS-02 exists only in the ANA-300 review; do not
  invent it in ANA-000.
- Ledger side: 135 rows parsed / 130 unique IDs ⇒ **5 excess rows are
  duplicate IDs** (identity of the duplicates is a per-row adjudication, not
  assumed error: cf. IRL-M08 vs IRL-E01 sharing declaration
  `c04_boolean_blocking_quotient`, which the ledger itself flags; and two
  `## Part VI` headings, lines 264/335, retained). 112 ledger IDs do not
  appear in the bounded region — expected, since the region stops before
  Part II; ledger-only-in-sample is not an orphan finding.
- 10 further IDs (ANA001-{FR,FRM,CNT,ALG,RB}-01,
  ANA002-{GRAM-01,GRAM-02,ROW-01,HOR-01,ENDO-01}) occur exactly only in
  paper Parts VII/VIII, matched in the ledger by broader group label only.
  Group-label match is **not** identity; these are candidate many-to-one
  mappings (§5), unreviewed.
- Accepted registrations from the pilot: 0. Verifications: 0. Detection,
  disposition, registration, verification remain four separate counts.

### 1.3 Ledger row shapes in the wild (two samples)

- ANA-000 (Markdown table): `| Claim ID | Statement | Status | Evidence | Unresolved |`,
  e.g. `ONE-SAY-01 … ONE-GRM-09`, `ONE-EXT-00`, `ONE-EXT-RES`,
  `ONE-EXT-RING`, `ONE-EXT-LATER` — note non-numeric suffixes already exist.
  Status vocabulary is local (`HOST_CHECKED`, `UNCOMPILED_EXTERNAL`,
  `MODEL_REPLY`, `FINITE_HOST`) and defined in prose above each table;
  consolidation explicitly retains original IDs, vocabulary, evidence, and
  obligations, promoting nothing.
- ANA-301 (YAML): `paper_identity{title, author, version, paper_file}` +
  `claims[]` with `claim_id` (e.g. `CAW-01`), `statement`, `terms`,
  `status` (`PROVED_UNDER_TERMS`), `paper_pointer` (anchor), `depends_on[]`,
  `evidence[]{kind, pointer, scope}`, `limit`. This is the richest existing
  row shape and the natural template for the canonical logical schema (§4);
  it already separates Terms and limit from statement, which the ANA-000
  table folds into Statement/Unresolved.

### 1.4 DAG side (supplied, not recomputed)

DAG v2 manifest counts are supplied by M0, not recomputed: 4,802 nodes /
11,231 edges; `dag/v2/{nodes,edges,indexes,proposals,receipts,schemas}/` +
`manifest.json`. Against ~130 ANA-000 ledger IDs (and per-paper ledgers of
similar order), the DAG is one to two orders of magnitude larger: it carries
derivation steps, intermediate nodes, Lean-declaration bindings, proposals,
and historical `ANA-666` IDs (29 files under `dag/` mention `ANA-666`;
385 files mention `atlas/papers`, many likely hash-bound receipts — preserve
+ alias, never launder, per M0/decision memo). Therefore the
DAG-nodes-without-paper-claim antijoin (§7.2) is **expected to be large and
is not a defect count**. The defect-shaped antijoins are the other direction
(ledger claim with no mapping disposition) and the integrity ones
(duplicates, stale revisions).

## 2. Canonical naming

Canonical form for a paper directory `atlas/ANA-<nnn>-<SLUG>/`:

```
paper.md                  # the manuscript (single canonical entry)
paper_claim_ledger.md     # the claim ledger (human-canonical)
paper_claim_ledger.yaml   # OPTIONAL machine mirror, generated or validated
paper_change_log.md       # OPTIONAL, already present in 6/7 canonical dirs
```

Rules:

1. **Canonical means "the name new papers use and the name tooling looks for
   first", not "the only name allowed".** Existing files keep their names.
   No mass rename, ever, under this design; a rename is a per-paper,
   owner-approved change with inbound-reference repair at the generator,
   and historical/hash-bound references keep the old path + commit.
2. Exactly one canonical manuscript and one canonical ledger per paper
   *identity*. Sub-papers (ANA-007/008 numbered dirs, ANA-200 named
   manuscripts, ANA-999 research dirs) are separate paper identities nested
   in a band directory; each may adopt the canonical pair inside its own
   subdir when promoted (§8). The band dir itself gets no synthetic
   `paper.md`.
3. Named auxiliary ledgers (`*_claim_ledger.md` for a sub-manuscript,
   `CONSOLIDATION_LEDGER.md`, `*.snippet.md`) are registered as
   `role = auxiliary_ledger` for their sub-paper identity; they are not
   renamed into, or merged into, the canonical ledger. The canonical ledger
   may carry a one-line index pointer to each auxiliary ledger.
4. `.md` is human-canonical; `.yaml`, where present, is a machine mirror of
   the same rows. Dual hand-authorship is the failure mode (ANA-301 has
   both): one of the two is declared source in the paper's ledger header,
   the other is generated from it or validated against it by the duplicate/
   drift query (§7.3 applied across formats). Which one is source is a
   per-paper decision; the logical row schema (§4) is identical either way.
5. Global ledgers (`atlas_claim_ledger.md`, `atlas_claim_map.yaml`,
   `anomalon_cosmos/claim_ledger.md`, `dag/terms_ledger.md`) keep their
   names and roles. They are projections/indexes over paper ledgers, not
   replacements for them; their generator/writer is still unidentified
   (M0 writers matrix) and must be identified before any of them is edited
   by hand.
6. Every paper identity is registered once (SQL `paper_document`, §6) with
   its actual paths and roles, so tooling resolves "the ledger for ANA-301"
   through the registry, not through filename guessing. Directory existence
   is an observation, not proof of paper identity (M0-R).

## 3. Claim ID convention (preserve, never renumber)

1. **Existing IDs are immutable and are never renumbered, re-prefixed, or
   reused** — including historical `ANA-666`-era IDs inside DAG records and
   IDs whose paper moved (ANA-666 → ANA-000 directory; the alias is
   registered, the ID text is untouched). A retired claim keeps its ID as a
   tombstone row (`status` records retirement; the row is not deleted).
2. Uniqueness scope is **(paper identity, claim ID)** for ledger rows, with
   a global alias registry for cross-paper citation. The same ID text in
   two papers is two claims until a reviewed alias/lineage record says
   otherwise (cf. TS-01 in ANA-000 paper vs ANA-300 review: same text,
   correspondence unadjudicated). SQL keys therefore never use bare
   `claim_id` alone across papers (§6).
3. New IDs in a paper follow that paper's existing local scheme
   (`ONE-SAY-01`, `CAW-01`, `DA-04`, `IRL-E10`, …): uppercase prefix
   segments separated by `-`, ending in a number or a short uppercase
   suffix (`ONE-EXT-LATER`, `ONE-EXT-RES` are precedent). New papers pick a
   prefix not colliding with a registered prefix in the alias registry;
   the registry, not a global naming police, is the collision check.
4. Splits/merges mint new IDs and record lineage; they do not recycle the
   parent ID for one child silently. DA-04 (parent retained, six children
   separated in the pilot) is the model: parent row stays, children get
   their own IDs, mapping records parent↔children.
5. An ID mentioned in a paper with no ledger row (TS-01/03/04) is a finding,
   resolved only by (a) adding a ledger row under that exact ID, (b)
   registering an alias to an existing row in this or another paper, or
   (c) recording an explicit `mentioned_not_claimed` disposition. Never by
   renumbering the mention to fit an existing row.
6. Claim *revision* is distinct from claim ID: statement/terms/status edits
   that change mathematical content mint a new revision under the same ID
   (M1 `claim`/`claim_revision`); editorial fixes do not. Mappings bind to
   (claim, revision), so a content edit makes prior mappings stale-detectable
   (§7.4) instead of silently wrong.

## 4. Ledger row schema (logical; one schema, two renderings)

Logical columns, union of the ANA-000 table and ANA-301 YAML, with the
mapping columns this design adds. `R` = required, `O` = optional,
`D` = derived/generated (never hand-edited).

| Column | R/O/D | Meaning / rule |
|---|---|---|
| `claim_id` | R | §3; immutable; unique within paper |
| `statement` | R | The claim as asserted; one claim per row (bundles split or use §5 many-to-one explicitly) |
| `terms` | R | holds_on Terms: domain/codomain/regularity/assumptions. `None stated` is a value, blank is not |
| `status` | R | Paper-local vocabulary, defined in the ledger header; never silently mapped to a global status. A separate `status_class` (below) carries the cross-paper projection |
| `status_class` | D | Coarse projection for queries only: `proved / finite_checked / open / refuted / historical / external / definition / obligation`. Derived by a per-paper declared mapping from local status; derivation rule recorded, not assumed |
| `evidence` | R | List of `{kind, pointer, scope}` (ANA-301 shape). `kind` ∈ written_proof / lean / rust / exact_computation / finite_check / primary_source / recorded_* / historical_receipt / none. Pointer is path+anchor or declaration name; scope states what it does *not* cover |
| `unresolved` / `limit` | R | Boundary check + what the row does not establish. `None inside the stated terms` is a value |
| `paper_pointer` | R | Anchor (and, in SQL projection, span) in `paper.md` where the claim is asserted; `ledger_only` is an explicit value for rows with no paper assertion |
| `depends_on` | O | Claim IDs (same paper) or qualified `ANA-nnn:ID` (cross-paper). Dependency is editorial/mathematical, distinct from DAG edges |
| `dag_mapping` | O→R* | List of mapping entries (§5). *Required to be present as a disposition once a paper is onboarded: either ≥1 entry or an explicit `unmapped` entry with reason. Absent ≠ unmapped |
| `revision` | D | Content revision counter/digest of (statement, terms); minted on content edit |
| `aliases` | O | Former/other-paper IDs for this claim, each with provenance |
| `attribution` | O | Who helped / origin, in source's own terms; never dropped in migration |

Markdown rendering: keep the existing 5-column table where it exists
(Claim ID | Statement | Status | Evidence | Unresolved) and add Terms,
Paper pointer, and DAG mapping either as extra columns (small ledgers) or
as a second keyed table in the same file,
`| Claim ID | Terms | Paper pointer | DAG node(s) | Mapping |`, joined on
Claim ID (large ledgers like ANA-000, where widening every historical table
would churn 135 rows). YAML rendering: ANA-301 field names, extended with
`dag_mapping`, `revision`, `aliases`, `attribution`, `status_class`
(derived, may be omitted in file and computed in projection).

Header block (both renderings): paper identity, canonical paths, source-of-
truth format (md or yaml), local status vocabulary definitions, pinned
paper revision the ledger was last reconciled against (commit + blob
digest), `AuthorityEffect: None` where the paper carries it. The pinned
revision is what makes §7.4 stale checks possible.

## 5. DAG node mapping (cardinality and fidelity)

A mapping entry is a reviewed correspondence assertion between a ledger
claim revision and one or more DAG nodes, or an explicit non-mapping.
Candidate (machine-proposed, e.g. ID-mention or `atlas_claim_map.yaml`
extraction) and accepted (human-reviewed) entries are different states and
are never pooled; only accepted entries count as mapped in §7.1.

Cardinalities, all representable, none forced to 1–1:

| Shape | Meaning | Example / witness |
|---|---|---|
| 1 claim → 1 node, `fidelity=exact` | Node is this claim | The only shape that registers in the M1 simple antijoin |
| 1 claim → many nodes, `joint` (AND) | Claim decomposes into nodes jointly | DA-04 parent → six separated children; M1 composite antijoin semantics: registered iff one accepted alternative's *all* targets present at bound revisions |
| 1 claim → many nodes, `alternative` (OR) | Any one of several nodes/paths carries it | M1 `registration_alternative` / `alternative_target` |
| Many claims → 1 node, `bundle` | Node groups several ledger claims; fidelity per claim is `partial` unless reviewed exact | ANA001/ANA002 group-label matches (§1.2) — candidate bundle, identity not assumed |
| Many ↔ many | Via alternative entries only; no bare many-many edge | Prevents fan-out witnesses in antijoins |
| 1 claim → 0 nodes, `unmapped` + reason | Explicit disposition: `no_dag_counterpart / not_yet_modelled / historical_only / external / definition_only` | Expected for e.g. `MODEL_REPLY`, `UNCOMPILED_EXTERNAL` rows |
| 0 claims → 1 node | Normal DAG surplus (§1.4); classified, not repaired | Derivation intermediates, proposals, Lean bindings |

Each entry records: `claim_id`, `claim_revision`, `dag_version`
(v1/v2/…), `node_id` (as in DAG, unrenamed), `node_locator` (path at a
pinned commit; hash-bound locators preserved verbatim plus current
equivalent as separate field, never rewritten), `fidelity`
(`exact / specialization / generalization / partial / restatement /
historical`), `review_status` (`candidate / accepted / rejected`),
`reviewer`, `rationale`. Fidelity weaker than `exact` never registers a
unit in the simple antijoin; joint/alternative shapes register only under
the composite rule. Status never flows across a mapping: a DAG node's
status does not promote the ledger row, nor vice versa.

## 6. SQL schema mapping (ledger ↔ DAG ↔ SQL, additive only)

Git remains source of truth for paper words and ledger rows; SQL is a
projection for queries. New schema `claims_map_candidate`, additive beside
M1's `m1_candidate` (reuse its `paper`, `claim`, `claim_revision`, `alias`,
`registration_alternative`, `alternative_target`, `release_claim` where
they exist; the tables below are the ledger/DAG-specific delta and shrink
to views if M0 finds existing carriers, e.g. in `codex_derivations` or
`omega_memory.claim_versions`). No `ALTER`/`DROP` of existing objects;
rollback is dropping the candidate schema in an isolated DB. Unexecuted.

```sql
CREATE SCHEMA IF NOT EXISTS claims_map_candidate;
SET search_path = claims_map_candidate, m1_candidate, public;

-- Registry of actual documents (canonical or auxiliary; §2 rule 6)
CREATE TABLE paper_document (
  paper_id      text NOT NULL,          -- e.g. 'ANA-000' (identity, not path)
  role          text NOT NULL,          -- paper / ledger / ledger_mirror /
                                        -- changelog / auxiliary_ledger / subpaper
  path          text NOT NULL,          -- actual repo path, unrenamed
  is_canonical  boolean NOT NULL,
  source_of_truth boolean NOT NULL DEFAULT false,  -- md vs yaml (§2 rule 4)
  PRIMARY KEY (paper_id, role, path)
);
CREATE UNIQUE INDEX one_canonical_ledger
  ON paper_document (paper_id) WHERE role = 'ledger' AND is_canonical;

-- One row per ledger row per ledger revision (projection of Git file)
CREATE TABLE ledger_entry (
  paper_id       text NOT NULL,
  claim_id       text NOT NULL,         -- §3: scoped by paper, never bare
  claim_rev_id   text NOT NULL,         -- FK to m1_candidate.claim_revision
  ledger_commit  text NOT NULL,
  ledger_blob    text NOT NULL,         -- digest of ledger file projected
  paper_commit   text,                  -- paper revision ledger reconciled vs
  paper_blob     text,
  statement      text NOT NULL,
  terms          text NOT NULL,
  status_local   text NOT NULL,         -- paper vocabulary, verbatim
  status_class   text,                  -- derived projection (§4), nullable
  paper_pointer  text NOT NULL,         -- anchor or 'ledger_only'
  row_digest     text NOT NULL,         -- digest of canonical row content
  PRIMARY KEY (paper_id, claim_id, ledger_commit)
);

CREATE TABLE ledger_evidence (
  paper_id text NOT NULL, claim_id text NOT NULL, ledger_commit text NOT NULL,
  ordinal integer NOT NULL, kind text NOT NULL,
  pointer text NOT NULL, scope text NOT NULL,
  PRIMARY KEY (paper_id, claim_id, ledger_commit, ordinal),
  FOREIGN KEY (paper_id, claim_id, ledger_commit)
    REFERENCES ledger_entry (paper_id, claim_id, ledger_commit)
);

CREATE TABLE ledger_dependency (
  paper_id text NOT NULL, claim_id text NOT NULL, ledger_commit text NOT NULL,
  depends_paper_id text NOT NULL, depends_claim_id text NOT NULL,
  PRIMARY KEY (paper_id, claim_id, ledger_commit,
               depends_paper_id, depends_claim_id)
);

-- DAG nodes as projected (supplied identity; no renumbering)
CREATE TABLE dag_node (
  dag_version text NOT NULL,            -- 'v1' / 'v2' / ...
  node_id     text NOT NULL,            -- as in DAG, verbatim
  locator     text NOT NULL,            -- path at pinned commit, verbatim
  locator_current text,                 -- re-anchored equivalent, separate
  node_digest text,
  node_kind   text,                     -- derivation / claim / proposal / ...
  status_supplied text,                 -- as supplied; never promoted across
  PRIMARY KEY (dag_version, node_id)
);

-- Mapping entries (§5). alternative_id groups joint/alternative targets,
-- mirroring m1_candidate.registration_alternative semantics.
CREATE TABLE claim_dag_mapping (
  mapping_id    text PRIMARY KEY,
  paper_id      text NOT NULL,
  claim_id      text NOT NULL,
  claim_rev_id  text NOT NULL,          -- bound revision (§7.4)
  alternative_id text NOT NULL,         -- group key
  shape         text NOT NULL,          -- exact / joint / alternative /
                                        -- bundle / unmapped
  dag_version   text,                   -- NULL iff shape = 'unmapped'
  node_id       text,                   -- NULL iff shape = 'unmapped'
  fidelity      text,                   -- exact / specialization / ...
  unmapped_reason text,                 -- required iff shape = 'unmapped'
  review_status text NOT NULL,          -- candidate / accepted / rejected
  reviewer      text,
  rationale     text,
  CHECK ((shape = 'unmapped') = (node_id IS NULL)),
  CHECK (shape <> 'unmapped' OR unmapped_reason IS NOT NULL),
  FOREIGN KEY (dag_version, node_id) REFERENCES dag_node (dag_version, node_id)
);
CREATE INDEX mapping_by_claim ON claim_dag_mapping (paper_id, claim_id);
CREATE INDEX mapping_by_node  ON claim_dag_mapping (dag_version, node_id);
```

Views: `current_ledger_entry` (latest `ledger_commit` per paper — "latest"
by projection watermark/release, not by timestamp guess), 
`accepted_mapping` (`review_status='accepted'`), and the §7 antijoins as
views/functions parameterised by `(paper_id, ledger_commit, dag_version)`
or by release where M1 `release_claim` is in play. Projection is
regenerable from Git at a pinned commit; a projection row whose
`ledger_blob`/`row_digest` does not match the file at that commit is a
projection bug, reported, never patched in SQL.

## 7. Antijoin verification queries

All queries are witness-producing (one row per finding, keyed so join
fan-out cannot duplicate witnesses — the M1 composite-antijoin discipline).
Candidate mappings never satisfy an antijoin; only `accepted` do.
Parameters: `:paper`, `:ledger_commit` (current projection), `:dag_version`.

### 7.1 Unmapped ledger claims (defect-shaped; target: 0 undispositioned)

```sql
-- Ledger rows with NO accepted mapping disposition at all
-- (neither a node mapping nor an explicit unmapped-with-reason).
SELECT e.paper_id, e.claim_id, e.status_local, e.paper_pointer
FROM ledger_entry e
WHERE e.paper_id = :paper AND e.ledger_commit = :ledger_commit
  AND NOT EXISTS (
    SELECT 1 FROM claim_dag_mapping m
    WHERE m.paper_id = e.paper_id AND m.claim_id = e.claim_id
      AND m.review_status = 'accepted');
```

Companion count split, reported separately, never pooled:
mapped-exact / mapped-joint-or-alternative / mapped-bundle-partial /
explicitly-unmapped-by-reason / undispositioned (above) / candidate-only.
Paper-side dual (TS-01/03/04 shape): IDs mentioned in `paper.md` with no
ledger row — from M2a-style unit extraction projected as
`paper_mention(paper_id, mentioned_id, span_anchor)`:

```sql
SELECT DISTINCT pm.mentioned_id
FROM paper_mention pm
WHERE pm.paper_id = :paper
  AND NOT EXISTS (SELECT 1 FROM ledger_entry e
                  WHERE e.paper_id = pm.paper_id
                    AND e.claim_id = pm.mentioned_id
                    AND e.ledger_commit = :ledger_commit)
  AND NOT EXISTS (SELECT 1 FROM m1_candidate.alias a
                  WHERE a.alias_text = pm.mentioned_id
                    AND a.valid_to IS NULL);
```

### 7.2 DAG nodes without a paper claim (expected larger; classification, not repair)

```sql
SELECT n.dag_version, n.node_id, n.node_kind, n.locator
FROM dag_node n
WHERE n.dag_version = :dag_version
  AND NOT EXISTS (
    SELECT 1 FROM claim_dag_mapping m
    WHERE m.dag_version = n.dag_version AND m.node_id = n.node_id
      AND m.review_status = 'accepted');
```

Expected magnitude: most of 4,802 v2 nodes (supplied count) — derivation
intermediates, proposals, Lean bindings, historical nodes have no paper
claim and should not acquire one to make the antijoin small. Report by
`node_kind` and by whether the node carries a claim-like ID; the only
defect-shaped subset is nodes that *assert* a paper-claim correspondence
(e.g. via `atlas_claim_map.yaml`) with no accepted mapping — that subset
gets its own query joining the asserted-correspondence projection, and
candidate rows from that extraction land as `review_status='candidate'`,
never auto-accepted.

### 7.3 Duplicate IDs

```sql
-- (a) Within one paper+ledger revision (ANA-000 sample: 135 rows/130 IDs)
SELECT paper_id, claim_id, count(*) AS rows, count(DISTINCT row_digest) AS variants
FROM ledger_entry
WHERE ledger_commit = :ledger_commit
GROUP BY paper_id, claim_id HAVING count(*) > 1;
-- rows>1, variants=1  -> exact duplicate row (dedupe candidate)
-- rows>1, variants>1  -> same ID, different content (adjudicate; cf.
--                        IRL-M08/IRL-E01 shared declaration, Part VI x2)

-- (b) Same ID text across papers with different statements (alias check)
SELECT claim_id, count(DISTINCT paper_id) AS papers,
       count(DISTINCT row_digest) AS variants
FROM ledger_entry WHERE ledger_commit = :ledger_commit
GROUP BY claim_id HAVING count(DISTINCT paper_id) > 1;

-- (c) md vs yaml mirror drift (ANA-301 shape): same (paper, claim),
--     different row_digest across the two source files at one commit.
--     Implemented by projecting both files with distinct ledger_blob and
--     self-joining on (paper_id, claim_id) WHERE row_digest differs.
```

Duplicates are findings for adjudication, not auto-deletions: a duplicate
may be a deliberate restatement, a split that never minted child IDs, or a
consolidation artefact. Resolution mints/aliases per §3; it never deletes
a credit/attribution-bearing row on a blanket approval.

### 7.4 Stale revision (mapping or ledger bound to a superseded revision)

```sql
-- (a) Accepted mapping bound to a claim revision that is no longer the
--     ledger's current revision for that claim (content edited since).
SELECT m.paper_id, m.claim_id, m.mapping_id,
       m.claim_rev_id AS bound_rev, e.claim_rev_id AS current_rev
FROM claim_dag_mapping m
JOIN ledger_entry e
  ON e.paper_id = m.paper_id AND e.claim_id = m.claim_id
 AND e.ledger_commit = :ledger_commit
WHERE m.review_status = 'accepted'
  AND m.claim_rev_id <> e.claim_rev_id;

-- (b) Ledger reconciled against an older paper revision than current:
--     ledger_entry.paper_blob <> current paper.md blob for that paper.
--     (Paper edited since reconciliation; paper_pointer anchors and
--     mention extraction must be re-run, mappings re-reviewed if the
--     asserted text changed. Digest equality alone never re-anchors.)

-- (c) Mapping locator stale: dag_node.locator path no longer exists at
--     current main AND locator_current IS NULL. Hash-bound historical
--     locators are exempt by classification, not by silence: they carry
--     locator_current or an explicit historical flag.
```

Stale ≠ wrong: a stale mapping is queued for re-review; until re-accepted
at the current revision it does not satisfy §7.1 (join §7.1 through
`claim_rev_id = current revision` for the strict form — the M1 composite
antijoin already enforces bound-revision membership in a release).

### 7.5 Integrity extras (cheap, run with the above)

Orphan `depends_on` (target ID absent in target paper's current ledger);
`paper_pointer` anchor absent in current `paper.md`; evidence pointer
path absent at pinned commit (classified active vs historical before any
repair — M0: 8 verified repair previews only, 576 active-unverified links
are not proven broken); `status_class` derivation missing for a local
status value in use.

## 8. Per-paper migration plan (no mass rename)

One paper at a time, in this order; each step is a separate, revertible
change, and a paper may stop at any step with the registry recording where
it stopped. Nothing here renames a file or renumbers a claim.

0. **Inventory (read-only).** List the paper dir; register every document
   in `paper_document` with role/canonical/source-of-truth; record claim-ID
   prefixes in the alias registry; classify band/container vs paper
   identity. Exit: registry row set reviewed. (M0 anchors are the seed for
   11 dirs; the full `atlas/` census is still owed — 45→46 root entries at
   M0, not enumerated here.)
1. **Project, don't edit.** Parse the existing ledger (md table or yaml)
   into `ledger_entry` at a pinned commit; run §7.3 duplicates and §7.5
   orphans; report only. Parse failures are findings about the parser or
   the table shape, fixed in the parser first.
2. **Header + disposition column.** Add the §4 header block and the keyed
   mapping table (or yaml `dag_mapping: []` with explicit
   `unmapped_reason: not_yet_dispositioned` per row, generated once and
   then hand-owned). No existing row text changes in this step; diff must
   show additions only.
3. **Candidate mapping extraction.** Generate candidate entries from ID
   mentions, `atlas_claim_map.yaml`, DAG node IDs/locators; land as
   `review_status='candidate'` in SQL and, optionally, a clearly-marked
   candidate appendix — never inline as accepted. Mention counts (310/526
   style) are reported as mentions.
4. **Review to accepted/unmapped.** Human review per claim: accept exact/
   joint/alternative/bundle, or record unmapped-with-reason. TS-class
   findings (paper mention, no row) resolved per §3 rule 5. Duplicate IDs
   adjudicated per §7.3. This is the long step; it is bounded per paper
   and its denominator is the paper's ledger row count.
5. **Mirror reconciliation (dual-format papers only, e.g. ANA-301).**
   Declare source of truth; generate or validate the mirror; §7.3(c) drift
   query goes to zero and stays in CI for that paper.
6. **Antijoin gate.** §7.1 undispositioned = 0, §7.3 adjudicated, §7.4
   stale = 0 at the pinned commit; §7.2 reported by node_kind with no
   target. Gate is per paper; a green gate certifies mapping disposition
   completeness only — not claim truth, not evidence adequacy.
7. **Ongoing.** Ledger header pin updated on each reconciliation; content
   edits mint revisions (§3 rule 6); new claims get IDs in the local
   scheme and a mapping disposition in the same change that adds the row.

Paper-class notes:

- **Already canonical (7 anchors):** start at step 1. ANA-000 first (pilot
  data exists; 135 rows, 5 duplicate excess, TS-01/03/04 open), then
  ANA-301 (richest schema; dual-format step 5), then ANA-300/302/311/320,
  ANA-200 last (named sub-ledgers need sub-paper identities registered in
  step 0, auxiliary ledgers indexed, not merged).
- **Bands (ANA-007, ANA-008, ANA-999):** no synthetic top-level pair.
  Register subdirs as candidate paper identities; a sub-paper adopts
  `paper.md`/`paper_claim_ledger.md` inside its own dir only when it is
  promoted to a paper, by owner decision. Until then its claims, if any,
  are registered as `auxiliary_ledger` under the band.
- **ANA-310:** `paper/` subdir + `manuscripts/` + `PATH_MAP.tsv` +
  `PROVENANCE_AND_CREDITS.md` — inventory first; canonical pair, if
  adopted, goes where `PATH_MAP.tsv` says the manuscript lives or the map
  is updated in the same change. Credits/provenance files are never
  renamed or deleted under this plan.
- **Global ledgers:** untouched until their generator/writer is identified
  (M0 open item). Once identified, they become generated projections of
  per-paper ledgers + mapping table, or are explicitly retired by owner
  decision — not hand-edited into consistency.

Rollback at any step: revert the paper's change; SQL side drops the
candidate schema or the paper's projection rows. No step deletes a ledger
row, a credit, or a historical reference.

## 9. Open decisions / fences

- Live DB schema observed read-only 2026-12-24 (m0/DB_LIVE_INSPECTION.md):
  which of `codex_derivations`, `omega_memory`, `codex_studio` already carry
  ledger/mapping distinctions decides table-vs-view for every §6 relation —
  that crosswalk against observed relations is still owed. Do not apply DDL
  before isolated-DB test; M1 SQL likewise unexecuted, finite-model-checked only.
- DAG node identity/kind fields assumed from v2 layout + supplied manifest;
  no node body was read for this draft. Confirm `node_id` stability across
  v1→v2 migration before binding mappings to v1 IDs.
- `atlas_claim_map.yaml` / `atlas_claim_ledger.md` bodies not read (9.2 /
  10.5 MB, listing-level only); candidate-extraction design (§8 step 3)
  must be re-checked against their actual schema and generator.
- Full `atlas/` paper census owed; §1.1 covers 11 anchors only.
- Status-class projection (§4) needs a per-paper declared mapping; no
  global status vocabulary is proposed, deliberately.
- Reviewer capacity is the binding constraint (526/526 pilot units
  unreviewed); the plan's per-paper denominator discipline exists so that
  partial review is reported as partial, with the antijoin showing exactly
  what remains.
