-- claims_map.sql -- ANA-300 pilot, Part C tooling (PR #1592 repair)
--
-- Additive candidate DDL for schema `claims_map_candidate`, adapted from
-- DESIGN.md sections 5-7 (canonical paper / claim-ledger / DAG mapping).
--
-- FENCES
--   * UNEXECUTED against PostgreSQL. No local PostgreSQL was available in
--     the repair environment and Jeremy's DB was not written to. The full
--     file is parse-checked with pglast (libpg_query); the completeness
--     predicate views between the PARITY markers are additionally
--     executed in SQLite by test_sql_parity.py against the same fixtures
--     as the Python checker (portable subset only -- that does not
--     establish PostgreSQL execution of triggers/constraints).
--   * AuthorityEffect: None. A mapping row is a candidate assertion of
--     correspondence, not registration, not verification, not a checker
--     result. Status never flows across a mapping in either direction.
--   * Additive only: no ALTER/DROP of existing objects. Rollback is
--     dropping this candidate schema in an isolated DB.
--   * NO foreign key to `m1_candidate` is assumed: `claim_rev_id` is an
--     opaque text revision identifier bound by value.
--   * Git remains source of truth for paper words and ledger rows; this
--     schema is a regenerable projection at a pinned commit.
--
-- PR #1592 REVIEW REPAIRS (each deliberate, listed for review)
--   1. Revision binding cannot be empty: mapping_alternative.claim_rev_id
--      is NOT NULL and CHECKed non-empty, and the completeness predicate
--      requires bound = current ledger revision. Missing revision is
--      unbound/unresolved, never current (review P0).
--   2. One completeness predicate: registration_group_state /
--      complete_registration / dispositioned_claim / mapped_node views
--      below are the single definition reused by every gate query in
--      antijoin_queries.sql and mirrored by check_claims_map.py
--      (review P1 findings 2-3). An incomplete joint group dispositions
--      neither its claim nor its present targets.
--   3. Alternative-group consistency is structural: shape, bound
--      revision, expected_target_count, review status and reviewer live
--      on mapping_alternative (one row per group), not repeated per
--      target row, so mixed groups are unrepresentable (review P1-4).
--      Shape<->target consistency is enforced by trigger.
--   4. Source-rendering identity: paper_document.document_id and
--      ledger_entry.source_document_id distinguish an md-vs-yaml mirror
--      from a duplicate inside one rendering (review P2-5).
--   5. ledger_entry PK keeps ledger_row_ordinal so duplicate-ID rows are
--      representable for adjudication (prior adaptation 1, retained).
--
-- PR #1592 REVIEW REPAIRS, ROUND 2 (registration integrity)
--   6. Empty unmapped group never completes: completeness requires
--      exactly one carrier row, zero targets, valid unmapped_reason
--      (LEFT JOIN vacuity closed).
--   7. Conflicting current ledger revisions block registration:
--      revision_current requires exactly one distinct current
--      claim_rev_id, equal to the bound revision. An existential match
--      against duplicate revisions is not currency.
--   8. Alternative cardinality bounded above by expected_target_count,
--      identical to the Python checker.
--   9. Composite FKs (paper_id, source_document_id) ->
--      paper_document (paper_id, document_id): cross-paper document
--      provenance unrepresentable.
--  10. Target identity counted as composite (dag_version, node_id)
--      pairs via DISTINCT subquery, never string concatenation
--      ('a/b','c') vs ('a','b/c') cannot collide.
--  11. Accepted registration requires a non-blank reviewer
--      (CHECK + completeness predicate, mirrored in Python).
--
-- Target dialect: PostgreSQL.

CREATE SCHEMA IF NOT EXISTS claims_map_candidate;
SET search_path = claims_map_candidate, public;

-- Registry of actual documents. document_id is the explicit
-- source-rendering identity (repair 4).
CREATE TABLE paper_document (
  document_id     text PRIMARY KEY,
  paper_id        text NOT NULL,
  role            text NOT NULL,
  path            text NOT NULL,
  is_canonical    boolean NOT NULL,
  source_of_truth boolean NOT NULL DEFAULT false,
  observed_commit text,
  observed_blob   text,
  UNIQUE (paper_id, role, path),
  UNIQUE (paper_id, document_id),
  CHECK (role IN ('paper', 'ledger', 'ledger_mirror', 'changelog',
                  'auxiliary_ledger', 'subpaper', 'global_ledger'))
);
CREATE UNIQUE INDEX one_canonical_ledger
  ON paper_document (paper_id) WHERE role = 'ledger' AND is_canonical;
CREATE UNIQUE INDEX one_canonical_paper
  ON paper_document (paper_id) WHERE role = 'paper' AND is_canonical;
CREATE UNIQUE INDEX one_ledger_source_of_truth
  ON paper_document (paper_id)
  WHERE role IN ('ledger', 'ledger_mirror') AND source_of_truth;

-- Projection watermark: which rendering+commit is "current" per paper.
CREATE TABLE ledger_projection (
  paper_id          text NOT NULL,
  source_document_id text NOT NULL,
  ledger_commit     text NOT NULL,
  ledger_blob       text NOT NULL,
  is_current        boolean NOT NULL DEFAULT false,
  PRIMARY KEY (paper_id, source_document_id, ledger_commit),
  FOREIGN KEY (paper_id, source_document_id)
    REFERENCES paper_document (paper_id, document_id)
);
CREATE UNIQUE INDEX one_current_projection
  ON ledger_projection (paper_id) WHERE is_current;

-- One row per ledger row per rendering per revision. Duplicates within
-- one rendering representable (ordinal in PK); same claim in two
-- renderings distinguished by source_document_id (mirror query key).
CREATE TABLE ledger_entry (
  paper_id         text NOT NULL,
  claim_id         text NOT NULL,
  source_document_id text NOT NULL,
  ledger_commit    text NOT NULL,
  ledger_row_ordinal integer NOT NULL,
  claim_rev_id     text NOT NULL CHECK (claim_rev_id <> ''),
  ledger_blob      text NOT NULL,
  paper_commit     text,
  paper_blob       text,
  statement        text NOT NULL,
  terms            text NOT NULL,
  status_local     text NOT NULL,
  status_class     text,
  paper_pointer    text NOT NULL,
  row_digest       text NOT NULL,
  PRIMARY KEY (paper_id, claim_id, source_document_id, ledger_commit,
               ledger_row_ordinal),
  FOREIGN KEY (paper_id, source_document_id)
    REFERENCES paper_document (paper_id, document_id),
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
  source_document_id text NOT NULL,
  ledger_commit text NOT NULL,
  ledger_row_ordinal integer NOT NULL,
  ordinal       integer NOT NULL,
  kind          text NOT NULL,
  pointer       text NOT NULL,
  scope         text NOT NULL,
  PRIMARY KEY (paper_id, claim_id, source_document_id, ledger_commit,
               ledger_row_ordinal, ordinal),
  FOREIGN KEY (paper_id, claim_id, source_document_id, ledger_commit,
               ledger_row_ordinal)
    REFERENCES ledger_entry
      (paper_id, claim_id, source_document_id, ledger_commit,
       ledger_row_ordinal)
);

CREATE TABLE ledger_dependency (
  paper_id         text NOT NULL,
  claim_id         text NOT NULL,
  source_document_id text NOT NULL,
  ledger_commit    text NOT NULL,
  ledger_row_ordinal integer NOT NULL,
  depends_paper_id text NOT NULL,
  depends_claim_id text NOT NULL,
  PRIMARY KEY (paper_id, claim_id, source_document_id, ledger_commit,
               ledger_row_ordinal, depends_paper_id, depends_claim_id),
  FOREIGN KEY (paper_id, claim_id, source_document_id, ledger_commit,
               ledger_row_ordinal)
    REFERENCES ledger_entry
      (paper_id, claim_id, source_document_id, ledger_commit,
       ledger_row_ordinal)
);

CREATE TABLE dag_node (
  dag_version   text NOT NULL,
  node_id       text NOT NULL,
  locator       text NOT NULL,
  locator_current text,
  locator_exists_current boolean,
  locator_historical boolean NOT NULL DEFAULT false,
  node_digest   text,
  node_kind     text,
  status_supplied text,
  PRIMARY KEY (dag_version, node_id)
);
CREATE INDEX dag_node_by_kind ON dag_node (dag_version, node_kind);

-- Alternative groups (repair 3): ONE row per group carrying every
-- group-level fact; mixed groups unrepresentable.
--   exact/bundle expected=1; joint/alternative expected>=1;
--   unmapped expected=0.
CREATE TABLE mapping_alternative (
  paper_id       text NOT NULL,
  claim_id       text NOT NULL,
  alternative_id text NOT NULL,
  shape          text NOT NULL,
  claim_rev_id   text NOT NULL CHECK (claim_rev_id <> ''),
  expected_target_count integer NOT NULL,
  review_status  text NOT NULL,
  reviewer       text,
  rationale      text,
  PRIMARY KEY (paper_id, claim_id, alternative_id),
  CHECK (shape IN ('exact', 'joint', 'alternative', 'bundle', 'unmapped')),
  CHECK (review_status IN ('candidate', 'accepted', 'rejected')),
  CHECK ((shape IN ('exact', 'bundle') AND expected_target_count = 1)
      OR (shape IN ('joint', 'alternative')
          AND expected_target_count >= 1)
      OR (shape = 'unmapped' AND expected_target_count = 0)),
  CHECK (review_status <> 'accepted'
         OR (reviewer IS NOT NULL AND btrim(reviewer) <> ''))
);
CREATE INDEX alternative_by_claim
  ON mapping_alternative (paper_id, claim_id, review_status);

-- One row per (group, target). shape=unmapped groups have exactly one
-- carrier row with NULL node and the unmapped_reason. No FK to
-- ledger_entry by design: mapping to an absent claim is a finding.
CREATE TABLE claim_dag_mapping (
  mapping_id    text PRIMARY KEY,
  paper_id      text NOT NULL,
  claim_id      text NOT NULL,
  alternative_id text NOT NULL,
  dag_version   text,
  node_id       text,
  fidelity      text,
  unmapped_reason text,
  rationale     text,
  CHECK (fidelity IS NULL OR fidelity IN
         ('exact', 'specialization', 'generalization', 'partial',
          'restatement', 'historical')),
  CHECK (unmapped_reason IS NULL OR unmapped_reason IN
         ('no_dag_counterpart', 'not_yet_modelled', 'historical_only',
          'external', 'definition_only', 'not_yet_dispositioned')),
  CHECK ((node_id IS NULL) = (dag_version IS NULL)),
  FOREIGN KEY (paper_id, claim_id, alternative_id)
    REFERENCES mapping_alternative (paper_id, claim_id, alternative_id),
  FOREIGN KEY (dag_version, node_id)
    REFERENCES dag_node (dag_version, node_id)
);
CREATE INDEX mapping_by_node
  ON claim_dag_mapping (dag_version, node_id);
CREATE UNIQUE INDEX mapping_group_target_unique
  ON claim_dag_mapping (paper_id, claim_id, alternative_id,
                        dag_version, node_id)
  WHERE node_id IS NOT NULL;
CREATE UNIQUE INDEX mapping_group_unmapped_carrier_unique
  ON claim_dag_mapping (paper_id, claim_id, alternative_id)
  WHERE node_id IS NULL;

CREATE FUNCTION validate_mapping_target() RETURNS trigger AS $$
DECLARE
  g_shape text;
BEGIN
  SELECT shape INTO g_shape FROM mapping_alternative
   WHERE paper_id = NEW.paper_id AND claim_id = NEW.claim_id
     AND alternative_id = NEW.alternative_id;
  IF g_shape = 'unmapped' THEN
    IF NEW.node_id IS NOT NULL OR NEW.unmapped_reason IS NULL
       OR NEW.fidelity IS NOT NULL THEN
      RAISE EXCEPTION 'unmapped carrier must have NULL node/fidelity '
                      'and a reason (mapping %)', NEW.mapping_id;
    END IF;
  ELSE
    IF NEW.node_id IS NULL OR NEW.fidelity IS NULL
       OR NEW.unmapped_reason IS NOT NULL THEN
      RAISE EXCEPTION 'mapped target must have node+fidelity and no '
                      'unmapped_reason (mapping %)', NEW.mapping_id;
    END IF;
    IF g_shape = 'exact' AND NEW.fidelity <> 'exact' THEN
      RAISE EXCEPTION 'exact shape requires fidelity=exact (mapping %)',
                      NEW.mapping_id;
    END IF;
  END IF;
  RETURN NEW;
END;
$$ LANGUAGE plpgsql;
CREATE TRIGGER mapping_target_shape_check
  BEFORE INSERT OR UPDATE ON claim_dag_mapping
  FOR EACH ROW EXECUTE FUNCTION validate_mapping_target();

CREATE FUNCTION validate_alternative_shape_change() RETURNS trigger AS $$
BEGIN
  IF NEW.shape <> OLD.shape AND EXISTS (
       SELECT 1 FROM claim_dag_mapping m
        WHERE m.paper_id = NEW.paper_id AND m.claim_id = NEW.claim_id
          AND m.alternative_id = NEW.alternative_id
          AND ((NEW.shape = 'unmapped') <> (m.node_id IS NULL)
               OR (NEW.shape = 'exact' AND m.fidelity <> 'exact'))) THEN
    RAISE EXCEPTION 'shape change % -> % invalidates existing targets '
                    'of group %', OLD.shape, NEW.shape, NEW.alternative_id;
  END IF;
  RETURN NEW;
END;
$$ LANGUAGE plpgsql;
CREATE TRIGGER alternative_shape_change_check
  BEFORE UPDATE OF shape ON mapping_alternative
  FOR EACH ROW EXECUTE FUNCTION validate_alternative_shape_change();

CREATE TABLE paper_mention (
  paper_id     text NOT NULL,
  mentioned_id text NOT NULL,
  paper_blob   text NOT NULL,
  span_anchor  text,
  PRIMARY KEY (paper_id, mentioned_id, paper_blob, span_anchor)
);

CREATE TABLE claim_alias_candidate (
  alias_text    text NOT NULL,
  alias_paper_id text,
  paper_id      text NOT NULL,
  claim_id      text NOT NULL,
  provenance    text NOT NULL,
  review_status text NOT NULL DEFAULT 'candidate',
  valid_from    text,
  valid_to      text,
  PRIMARY KEY (alias_text, alias_paper_id, paper_id, claim_id),
  CHECK (review_status IN ('candidate', 'accepted', 'rejected'))
);

CREATE TABLE paper_anchor (
  paper_id   text NOT NULL,
  paper_blob text NOT NULL,
  anchor     text NOT NULL,
  PRIMARY KEY (paper_id, paper_blob, anchor)
);

-- ===========================================================================
-- PARITY-BEGIN: completeness predicate (portable SQL subset; extracted and
-- executed in SQLite by test_sql_parity.py, mirrored in Python by
-- check_claims_map.py). THE single definition of a complete registration:
-- group accepted + bound revision = current ledger revision + shape
-- completeness. Every gate query and both antijoins derive from these
-- views; no query re-derives completeness inline.
-- ===========================================================================
CREATE VIEW current_ledger_entry AS
  SELECT e.*
  FROM ledger_entry e
  JOIN ledger_projection p
    ON p.paper_id = e.paper_id
   AND p.source_document_id = e.source_document_id
   AND p.ledger_commit = e.ledger_commit
   AND p.is_current;

CREATE VIEW registration_group_state AS
  SELECT paper_id, claim_id, alternative_id, shape, claim_rev_id,
         expected_target_count, review_status, reviewer,
         present_targets, carrier_rows, revision_current,
         CASE WHEN review_status = 'accepted'
               AND reviewer IS NOT NULL AND TRIM(reviewer) <> ''
               AND revision_current = 1
               AND CASE shape
                     WHEN 'unmapped' THEN
                       carrier_rows = 1 AND present_targets = 0
                       AND valid_unmapped_carriers = 1
                     WHEN 'exact' THEN present_targets = 1
                     WHEN 'bundle' THEN present_targets = 1
                     WHEN 'joint' THEN
                       present_targets = expected_target_count
                     WHEN 'alternative' THEN
                       present_targets >= 1
                       AND present_targets <= expected_target_count
                   END
              THEN 1 ELSE 0 END AS is_complete
  FROM (
    SELECT g.paper_id, g.claim_id, g.alternative_id, g.shape,
           g.claim_rev_id, g.expected_target_count, g.review_status,
           g.reviewer,
           (SELECT COUNT(*) FROM (
              SELECT DISTINCT m2.dag_version, m2.node_id
              FROM claim_dag_mapping m2
              WHERE m2.paper_id = g.paper_id
                AND m2.claim_id = g.claim_id
                AND m2.alternative_id = g.alternative_id
                AND m2.node_id IS NOT NULL) t)
             AS present_targets,
           COUNT(m.mapping_id) AS carrier_rows,
           COALESCE(SUM(CASE WHEN m.node_id IS NULL
                              AND m.unmapped_reason IS NOT NULL
                              AND TRIM(m.unmapped_reason) <> ''
                             THEN 1 ELSE 0 END), 0)
             AS valid_unmapped_carriers,
           CASE WHEN (SELECT COUNT(DISTINCT e.claim_rev_id)
                      FROM current_ledger_entry e
                      WHERE e.paper_id = g.paper_id
                        AND e.claim_id = g.claim_id) = 1
                 AND EXISTS (
                       SELECT 1 FROM current_ledger_entry e
                        WHERE e.paper_id = g.paper_id
                          AND e.claim_id = g.claim_id
                          AND e.claim_rev_id = g.claim_rev_id)
                THEN 1 ELSE 0 END AS revision_current
    FROM mapping_alternative g
    LEFT JOIN claim_dag_mapping m
      ON m.paper_id = g.paper_id AND m.claim_id = g.claim_id
     AND m.alternative_id = g.alternative_id
    GROUP BY g.paper_id, g.claim_id, g.alternative_id, g.shape,
             g.claim_rev_id, g.expected_target_count, g.review_status,
             g.reviewer
  ) s;

CREATE VIEW complete_registration AS
  SELECT * FROM registration_group_state WHERE is_complete = 1;

CREATE VIEW dispositioned_claim AS
  SELECT DISTINCT paper_id, claim_id, shape FROM complete_registration;

CREATE VIEW mapped_node AS
  SELECT DISTINCT m.dag_version, m.node_id
  FROM claim_dag_mapping m
  JOIN complete_registration c
    ON c.paper_id = m.paper_id AND c.claim_id = m.claim_id
   AND c.alternative_id = m.alternative_id
  WHERE m.node_id IS NOT NULL;
-- PARITY-END

CREATE VIEW accepted_alternative AS
  SELECT * FROM mapping_alternative WHERE review_status = 'accepted';

CREATE VIEW candidate_alternative AS
  SELECT * FROM mapping_alternative WHERE review_status = 'candidate';
