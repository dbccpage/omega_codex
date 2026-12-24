-- claims_map.sql -- ANA-300 pilot, Part C tooling
--
-- Additive candidate DDL for schema `claims_map_candidate`, adapted from
-- DESIGN.md sections 5-7 (canonical paper / claim-ledger / DAG mapping).
--
-- FENCES
--   * UNEXECUTED. This file has not been run against any database. It is a
--     candidate for an isolated-DB test only; do not apply it to a live DB.
--     Live-schema inspection (DESIGN section 9, still BLOCKED) decides
--     table-vs-view for every relation here: shrink to views/extensions
--     wherever an existing relation already carries the distinction.
--   * AuthorityEffect: None. A mapping row is a candidate assertion of
--     correspondence, not registration, not verification, not a checker
--     result. Status never flows across a mapping in either direction.
--   * Additive only: no ALTER/DROP of existing objects. Rollback is
--     dropping this candidate schema in an isolated DB.
--   * NO foreign key to `m1_candidate` is assumed. DESIGN section 6 reuses
--     M1 relations (`claim`, `claim_revision`, `alias`,
--     `registration_alternative`, ...) "where they exist"; their existence
--     and shape are unverified here, so this file must stand alone:
--       - `claim_rev_id` is an opaque text revision identifier, bound by
--         value only. If/when M1 `claim_revision` is confirmed, add the FK
--         then, as a separate reviewed change.
--       - the alias registry is a local candidate table
--         (`claim_alias_candidate`), not `m1_candidate.alias`.
--       - joint/alternative grouping is carried by `alternative_id` on the
--         mapping rows themselves, mirroring M1
--         `registration_alternative`/`alternative_target` semantics
--         without referencing those tables.
--   * Git remains source of truth for paper words and ledger rows; this
--     schema is a regenerable projection at a pinned commit. A projection
--     row whose blob/digest does not match the file at that commit is a
--     projection bug, reported, never patched in SQL.
--
-- ADAPTATIONS FROM THE DESIGN SKETCH (each deliberate, listed for review)
--   1. `ledger_entry` PK gains `ledger_row_ordinal`. The sketch PK
--      (paper_id, claim_id, ledger_commit) would reject duplicate-ID rows
--      at load, making the section 7.3(a) duplicate witness query vacuous
--      (ANA-000 sample: 135 rows / 130 unique IDs). The projection must be
--      able to *represent* duplicates so they can be adjudicated; uniqueness
--      of (paper_id, claim_id) is a finding to reach, not a load constraint.
--   2. `ledger_projection` watermark table: "current" ledger revision per
--      paper is declared by projection watermark, never guessed from
--      timestamps (DESIGN section 6, `current_ledger_entry` view).
--   3. `paper_mention`, `claim_alias_candidate`, `paper_anchor`: local
--      carriers for the section 7.1 paper-side antijoin and section 7.5
--      anchor check, which the sketch left as prose / M1 references.
--   4. `claim_dag_mapping.expected_target_count`: without an expected
--      count, a `joint` (AND) group whose targets are partly absent is
--      indistinguishable from a complete smaller group. The FK to
--      `dag_node` already prevents referencing an unprojected node, so
--      joint incompleteness in SQL shows up as group size <
--      expected_target_count. (In the TSV dry-run checker, where no FK
--      exists, the same finding is a referenced node absent from
--      dag_nodes.tsv.)
--   5. Vocabulary CHECKs for shape / review_status / fidelity /
--      unmapped_reason, and shape<->node null-consistency, per section 5.
--      `status_local` deliberately has NO check: paper-local vocabulary is
--      verbatim and never silently mapped to a global status (section 4).
--   6. `dag_node.locator_exists_current` / `locator_historical`: carriers
--      for the section 7.4(c) stale-locator query. NULL = not yet checked;
--      hash-bound historical locators are exempt by classification
--      (locator_historical), not by silence.
--
-- Target dialect: PostgreSQL. Unexecuted; syntax reviewed by eye only.

CREATE SCHEMA IF NOT EXISTS claims_map_candidate;
SET search_path = claims_map_candidate, public;
-- NOTE: deliberately NOT `m1_candidate` in the search_path; nothing here
-- resolves against M1 (see fences above).

-- ---------------------------------------------------------------------------
-- Registry of actual documents (canonical or auxiliary; DESIGN section 2.6)
-- Directory existence is an observation, not proof of paper identity.
-- ---------------------------------------------------------------------------
CREATE TABLE paper_document (
  paper_id        text NOT NULL,        -- e.g. 'ANA-000' (identity, not path)
  role            text NOT NULL,        -- paper / ledger / ledger_mirror /
                                        -- changelog / auxiliary_ledger /
                                        -- subpaper / global_ledger
  path            text NOT NULL,        -- actual repo path, unrenamed
  is_canonical    boolean NOT NULL,
  source_of_truth boolean NOT NULL DEFAULT false,  -- md vs yaml (sec. 2.4)
  observed_commit text,                 -- commit at which path/blob observed
  observed_blob   text,                 -- blob digest at observed_commit
  PRIMARY KEY (paper_id, role, path),
  CHECK (role IN ('paper', 'ledger', 'ledger_mirror', 'changelog',
                  'auxiliary_ledger', 'subpaper', 'global_ledger'))
);
-- Exactly one canonical ledger per paper identity (sec. 2.2). Auxiliary and
-- mirror ledgers are registered, never renamed into the canonical one.
CREATE UNIQUE INDEX one_canonical_ledger
  ON paper_document (paper_id) WHERE role = 'ledger' AND is_canonical;
CREATE UNIQUE INDEX one_canonical_paper
  ON paper_document (paper_id) WHERE role = 'paper' AND is_canonical;
-- At most one declared source-of-truth ledger rendering per paper (sec. 2.4).
CREATE UNIQUE INDEX one_ledger_source_of_truth
  ON paper_document (paper_id)
  WHERE role IN ('ledger', 'ledger_mirror') AND source_of_truth;

-- ---------------------------------------------------------------------------
-- Projection watermark: which ledger commit is "current" per paper.
-- Declared by the projector at a pinned commit; never inferred.
-- ---------------------------------------------------------------------------
CREATE TABLE ledger_projection (
  paper_id      text NOT NULL,
  ledger_commit text NOT NULL,
  ledger_blob   text NOT NULL,          -- digest of ledger file projected
  is_current    boolean NOT NULL DEFAULT false,
  projected_from text,                  -- path projected (registry-checked)
  PRIMARY KEY (paper_id, ledger_commit)
);
CREATE UNIQUE INDEX one_current_projection
  ON ledger_projection (paper_id) WHERE is_current;

-- ---------------------------------------------------------------------------
-- One row per ledger row per ledger revision (projection of the Git file).
-- Duplicate (paper_id, claim_id) rows are representable on purpose
-- (adaptation 1); section 7.3(a) is the witness query.
-- ---------------------------------------------------------------------------
CREATE TABLE ledger_entry (
  paper_id         text NOT NULL,
  claim_id         text NOT NULL,       -- sec. 3: scoped by paper, never bare
  ledger_commit    text NOT NULL,
  ledger_row_ordinal integer NOT NULL,  -- row order within projected file
  claim_rev_id     text NOT NULL,       -- opaque revision id; NO FK to
                                        -- m1_candidate assumed (see fences)
  ledger_blob      text NOT NULL,       -- digest of ledger file projected;
                                        -- md vs yaml mirrors differ here,
                                        -- which is what sec. 7.3(c) joins on
  paper_commit     text,                -- paper revision ledger reconciled vs
  paper_blob       text,
  statement        text NOT NULL,
  terms            text NOT NULL,       -- 'None stated' is a value; blank is not
  status_local     text NOT NULL,       -- paper vocabulary, verbatim, unchecked
  status_class     text,                -- derived projection (sec. 4), nullable;
                                        -- derivation rule recorded per paper
  paper_pointer    text NOT NULL,       -- anchor, or 'ledger_only'
  row_digest       text NOT NULL,       -- digest of canonical row content
  PRIMARY KEY (paper_id, claim_id, ledger_commit, ledger_row_ordinal),
  CHECK (terms <> ''),
  CHECK (status_class IS NULL OR status_class IN
         ('proved', 'finite_checked', 'open', 'refuted', 'historical',
          'external', 'definition', 'obligation'))
);
CREATE INDEX ledger_entry_by_commit
  ON ledger_entry (ledger_commit, paper_id, claim_id);

CREATE TABLE ledger_evidence (
  paper_id      text NOT NULL,
  claim_id      text NOT NULL,
  ledger_commit text NOT NULL,
  ledger_row_ordinal integer NOT NULL,
  ordinal       integer NOT NULL,       -- evidence item order within the row
  kind          text NOT NULL,          -- written_proof / lean / rust /
                                        -- exact_computation / finite_check /
                                        -- primary_source / recorded_* /
                                        -- historical_receipt / none
  pointer       text NOT NULL,          -- path+anchor or declaration name
  scope         text NOT NULL,          -- incl. what it does NOT cover
  PRIMARY KEY (paper_id, claim_id, ledger_commit, ledger_row_ordinal, ordinal),
  FOREIGN KEY (paper_id, claim_id, ledger_commit, ledger_row_ordinal)
    REFERENCES ledger_entry
      (paper_id, claim_id, ledger_commit, ledger_row_ordinal)
);

-- Dependency is editorial/mathematical, distinct from DAG edges (sec. 4).
-- No FK on the target: an orphan depends_on is a sec. 7.5 finding, and the
-- target may live in another paper whose projection is not loaded yet.
CREATE TABLE ledger_dependency (
  paper_id         text NOT NULL,
  claim_id         text NOT NULL,
  ledger_commit    text NOT NULL,
  ledger_row_ordinal integer NOT NULL,
  depends_paper_id text NOT NULL,       -- = paper_id for same-paper deps
  depends_claim_id text NOT NULL,
  PRIMARY KEY (paper_id, claim_id, ledger_commit, ledger_row_ordinal,
               depends_paper_id, depends_claim_id),
  FOREIGN KEY (paper_id, claim_id, ledger_commit, ledger_row_ordinal)
    REFERENCES ledger_entry
      (paper_id, claim_id, ledger_commit, ledger_row_ordinal)
);

-- ---------------------------------------------------------------------------
-- DAG nodes as projected (supplied identity; no renumbering, sec. 3.1).
-- PK enforces node identity: duplicate node IDs in a source export are a
-- load error here, and a pre-load finding in the TSV checker
-- (dag duplicate report). The DAG is expected to be far larger than any
-- paper ledger (sec. 1.4); surplus nodes are classified, not repaired.
-- ---------------------------------------------------------------------------
CREATE TABLE dag_node (
  dag_version   text NOT NULL,          -- 'v1' / 'v2' / ...
  node_id       text NOT NULL,          -- as in DAG, verbatim
  locator       text NOT NULL,          -- path at pinned commit, verbatim;
                                        -- hash-bound locators preserved
  locator_current text,                 -- re-anchored equivalent, separate
                                        -- field, never a rewrite of locator
  locator_exists_current boolean,       -- NULL = unchecked (sec. 7.4c)
  locator_historical boolean NOT NULL DEFAULT false,
  node_digest   text,
  node_kind     text,                   -- derivation / claim / proposal / ...
  status_supplied text,                 -- as supplied; never promoted across
                                        -- a mapping in either direction
  PRIMARY KEY (dag_version, node_id)
);
CREATE INDEX dag_node_by_kind ON dag_node (dag_version, node_kind);

-- ---------------------------------------------------------------------------
-- Mapping entries (sec. 5). One row per (claim, alternative group, target).
--   exact       1 claim -> 1 node, fidelity=exact
--   joint       1 claim -> many nodes, AND: registers iff one accepted
--               alternative's ALL targets present at bound revisions
--   alternative 1 claim -> many nodes, OR: any one target carries it
--   bundle      many claims -> 1 node; fidelity per claim partial unless
--               reviewed exact (group label match is NOT identity)
--   unmapped    1 claim -> 0 nodes, explicit disposition + reason;
--               absent mapping row is NOT unmapped
-- Many<->many exists only via alternative groups; no bare many-many edge.
-- Candidate and accepted are different states and are never pooled; only
-- accepted entries satisfy any antijoin.
-- ---------------------------------------------------------------------------
CREATE TABLE claim_dag_mapping (
  mapping_id    text PRIMARY KEY,
  paper_id      text NOT NULL,
  claim_id      text NOT NULL,
  claim_rev_id  text NOT NULL,          -- bound revision (sec. 7.4); opaque
                                        -- text, NO FK to m1_candidate
  alternative_id text NOT NULL,         -- group key for joint/alternative;
                                        -- singleton group for exact/bundle/
                                        -- unmapped
  shape         text NOT NULL,          -- exact / joint / alternative /
                                        -- bundle / unmapped
  dag_version   text,                   -- NULL iff shape = 'unmapped'
  node_id       text,                   -- NULL iff shape = 'unmapped'
  fidelity      text,                   -- exact / specialization /
                                        -- generalization / partial /
                                        -- restatement / historical;
                                        -- weaker than exact never registers
                                        -- in the simple antijoin
  unmapped_reason text,                 -- required iff shape = 'unmapped'
  expected_target_count integer,        -- joint/alternative group size as
                                        -- reviewed (adaptation 4); NULL for
                                        -- exact/bundle/unmapped
  review_status text NOT NULL,          -- candidate / accepted / rejected
  reviewer      text,
  rationale     text,
  CHECK (shape IN ('exact', 'joint', 'alternative', 'bundle', 'unmapped')),
  CHECK (review_status IN ('candidate', 'accepted', 'rejected')),
  CHECK (fidelity IS NULL OR fidelity IN
         ('exact', 'specialization', 'generalization', 'partial',
          'restatement', 'historical')),
  CHECK (unmapped_reason IS NULL OR unmapped_reason IN
         ('no_dag_counterpart', 'not_yet_modelled', 'historical_only',
          'external', 'definition_only', 'not_yet_dispositioned')),
  -- shape <-> target null-consistency
  CHECK ((shape = 'unmapped') = (node_id IS NULL)),
  CHECK ((shape = 'unmapped') = (dag_version IS NULL)),
  CHECK (shape <> 'unmapped' OR unmapped_reason IS NOT NULL),
  CHECK (shape = 'unmapped' OR unmapped_reason IS NULL),
  CHECK (shape = 'unmapped' OR fidelity IS NOT NULL),
  -- exact shape is the only 1-1 registering shape; keep it honest
  CHECK (shape <> 'exact' OR fidelity = 'exact'),
  CHECK (expected_target_count IS NULL OR expected_target_count >= 1),
  CHECK (shape NOT IN ('joint', 'alternative')
         OR expected_target_count IS NOT NULL),
  -- an accepted entry is a reviewed assertion: it must name its reviewer
  CHECK (review_status <> 'accepted' OR reviewer IS NOT NULL),
  FOREIGN KEY (dag_version, node_id)
    REFERENCES dag_node (dag_version, node_id)
  -- Deliberately no FK to ledger_entry: mappings bind to (claim, revision),
  -- ledger_entry is keyed by projection commit + row ordinal, and a mapping
  -- to a claim absent from the current projection is a finding for the
  -- antijoin file, not a load-time rejection. Likewise no FK to any
  -- m1_candidate relation (see fences).
);
CREATE INDEX mapping_by_claim
  ON claim_dag_mapping (paper_id, claim_id, review_status);
CREATE INDEX mapping_by_node
  ON claim_dag_mapping (dag_version, node_id, review_status);
CREATE INDEX mapping_by_alternative
  ON claim_dag_mapping (paper_id, claim_id, alternative_id);
-- One target per alternative group: fan-out witnesses start here.
CREATE UNIQUE INDEX mapping_group_target_unique
  ON claim_dag_mapping (paper_id, claim_id, alternative_id, dag_version, node_id)
  WHERE node_id IS NOT NULL;

-- ---------------------------------------------------------------------------
-- Paper-side mention extraction (sec. 7.1 dual; TS-01/03/04 shape).
-- A mention is not a mapping and not coverage (sec. 1.2).
-- ---------------------------------------------------------------------------
CREATE TABLE paper_mention (
  paper_id     text NOT NULL,
  mentioned_id text NOT NULL,           -- ID text as it appears in paper.md
  paper_blob   text NOT NULL,           -- paper revision extracted from
  span_anchor  text,                    -- anchor/span locator in that revision
  PRIMARY KEY (paper_id, mentioned_id, paper_blob, span_anchor)
);

-- Local alias registry (sec. 3.2/3.5). Same ID text in two papers is two
-- claims until a reviewed alias/lineage record says otherwise. This is the
-- candidate stand-in for m1_candidate.alias; if M1's registry is confirmed,
-- this table shrinks to a view over it.
CREATE TABLE claim_alias_candidate (
  alias_text    text NOT NULL,          -- ID text as cited/mentioned
  alias_paper_id text,                  -- paper scope of the alias, if scoped
  paper_id      text NOT NULL,          -- paper owning the target claim
  claim_id      text NOT NULL,          -- target claim ID (unrenamed)
  provenance    text NOT NULL,          -- who/where asserted, source's terms
  review_status text NOT NULL DEFAULT 'candidate',
  valid_from    text,                   -- commit/date text; opaque here
  valid_to      text,                   -- NULL = currently valid
  PRIMARY KEY (alias_text, alias_paper_id, paper_id, claim_id),
  CHECK (review_status IN ('candidate', 'accepted', 'rejected'))
);

-- Anchors present in a paper revision, for the sec. 7.5 paper_pointer check.
CREATE TABLE paper_anchor (
  paper_id   text NOT NULL,
  paper_blob text NOT NULL,
  anchor     text NOT NULL,
  PRIMARY KEY (paper_id, paper_blob, anchor)
);

-- ---------------------------------------------------------------------------
-- Views. Parameterised antijoins live in antijoin_queries.sql; these are
-- the unparameterised state splits every query builds on. Candidate rows
-- are never pooled with accepted rows anywhere below.
-- ---------------------------------------------------------------------------
CREATE VIEW accepted_mapping AS
  SELECT * FROM claim_dag_mapping WHERE review_status = 'accepted';

CREATE VIEW candidate_mapping AS
  SELECT * FROM claim_dag_mapping WHERE review_status = 'candidate';

-- Current ledger rows per paper, by declared watermark (adaptation 2).
-- Duplicate-ID rows remain visible here until adjudicated; consumers that
-- need one row per claim must say how duplicates were resolved.
CREATE VIEW current_ledger_entry AS
  SELECT e.*
  FROM ledger_entry e
  JOIN ledger_projection p
    ON p.paper_id = e.paper_id
   AND p.ledger_commit = e.ledger_commit
   AND p.is_current;

-- Accepted, explicit non-mappings (sec. 5, 1 claim -> 0 nodes).
CREATE VIEW accepted_unmapped AS
  SELECT * FROM accepted_mapping WHERE shape = 'unmapped';
