-- Long-horizon v4 M1 candidate DDL. ADDITIVE ONLY:
-- creates one new schema; no ALTER/DROP/UPDATE of existing objects.
-- Status: DESIGN DECISION, unexecuted (no PostgreSQL server in the
-- staging environment). Logic of the antijoin/composite rule is
-- finite-checked in ../tests/check_m1_finite.py; that does not
-- certify this DDL. Review before any application; rollback is
-- DROP SCHEMA m1_candidate CASCADE in an isolated test database.

BEGIN;

CREATE SCHEMA IF NOT EXISTS m1_candidate;
SET LOCAL search_path = m1_candidate, public;

-- Identity / membership -------------------------------------------------
CREATE TABLE program (
  program_id text PRIMARY KEY,
  display_name text NOT NULL
);
CREATE TABLE paper (
  paper_id text PRIMARY KEY,
  display_name text NOT NULL
);
CREATE TABLE program_paper_membership (
  program_id text NOT NULL REFERENCES program,
  paper_id   text NOT NULL REFERENCES paper,
  role       text NOT NULL,             -- primary/shared/observed/...
  valid_from timestamptz NOT NULL,
  valid_to   timestamptz,
  provenance text NOT NULL,             -- directory observation is data, not proof
  PRIMARY KEY (program_id, paper_id, role, valid_from),
  CHECK (valid_to IS NULL OR valid_to > valid_from)
);
CREATE TABLE alias (
  namespace   text NOT NULL,            -- e.g. ANA / DER / OWE / path
  alias_text  text NOT NULL,
  valid_from  timestamptz NOT NULL,
  valid_to    timestamptz,
  target_kind text NOT NULL,            -- program/paper/claim/...
  target_id   text NOT NULL,
  PRIMARY KEY (namespace, alias_text, valid_from),
  CHECK (valid_to IS NULL OR valid_to > valid_from)
);
-- At most one current target per alias. Full temporal non-overlap and
-- acyclicity are projection-validation duties (see 02_...md).
CREATE UNIQUE INDEX alias_one_current
  ON alias (namespace, alias_text) WHERE valid_to IS NULL;

-- Manuscript / spans / units -------------------------------------------
CREATE TABLE manuscript_revision (
  paper_rev_id text PRIMARY KEY,
  paper_id     text NOT NULL REFERENCES paper,
  repo         text NOT NULL,
  commit_sha   text NOT NULL,
  blob_digest  text NOT NULL,
  UNIQUE (paper_id, commit_sha, blob_digest)
);
CREATE TABLE source_span (
  span_id      text PRIMARY KEY,
  paper_rev_id text NOT NULL REFERENCES manuscript_revision,
  heading_path text[] NOT NULL DEFAULT '{}',  -- payload, never a key
  byte_start   bigint NOT NULL,
  byte_end     bigint NOT NULL,
  line_start   bigint NOT NULL,
  line_end     bigint NOT NULL,
  span_digest  text NOT NULL,           -- check value; NOT unique (repeated text)
  UNIQUE (paper_rev_id, byte_start, byte_end),
  CHECK (byte_start >= 0 AND byte_end > byte_start),
  CHECK (line_start >= 1 AND line_end >= line_start)
);
CREATE TABLE occurrence (
  occurrence_id text PRIMARY KEY,
  paper_rev_id  text NOT NULL REFERENCES manuscript_revision,
  role          text NOT NULL  -- asserts/restates/cites/refutes/illustrates/historical/non_claim
);
CREATE TABLE occurrence_span (
  occurrence_id text NOT NULL REFERENCES occurrence,
  ordinal       integer NOT NULL,
  span_id       text NOT NULL REFERENCES source_span,
  PRIMARY KEY (occurrence_id, ordinal),
  UNIQUE (occurrence_id, span_id)
);
CREATE TABLE asserted_unit (
  unit_id        text PRIMARY KEY,
  occurrence_id  text NOT NULL REFERENCES occurrence,
  clause_ordinal integer NOT NULL,
  required       boolean NOT NULL DEFAULT true,
  unit_kind      text NOT NULL,
  UNIQUE (occurrence_id, clause_ordinal)
);
-- Explicit reviewed re-anchoring across revisions (never digest equality).
CREATE TABLE span_reanchor (
  from_span_id text NOT NULL REFERENCES source_span,
  to_span_id   text NOT NULL REFERENCES source_span,
  reviewer     text NOT NULL,
  rationale    text NOT NULL,
  PRIMARY KEY (from_span_id, to_span_id)
);

-- Context / terms / claims ---------------------------------------------
CREATE TABLE context (
  context_id text PRIMARY KEY,
  theory     text NOT NULL,
  logic      text NOT NULL,
  equality   text NOT NULL
);
CREATE TABLE term_revision (
  term_rev_id     text PRIMARY KEY,
  term_id         text NOT NULL,
  context_id      text NOT NULL REFERENCES context,
  elaborated_expr jsonb,                -- payload SQL cannot express
  expr_digest     text NOT NULL,
  UNIQUE (term_id, term_rev_id)
);
CREATE TABLE claim (
  claim_id   text PRIMARY KEY,          -- stable existing ID where sound
  claim_kind text NOT NULL              -- reviewed kind; features below
);
CREATE TABLE claim_revision (
  claim_rev_id      text PRIMARY KEY,
  claim_id          text NOT NULL REFERENCES claim,
  statement_digest  text NOT NULL,
  context_id        text NOT NULL REFERENCES context,
  change_kind       text NOT NULL CHECK (change_kind IN ('editorial','mathematical','initial')),
  supersedes_rev_id text REFERENCES claim_revision,
  UNIQUE (claim_id, claim_rev_id)       -- composite-FK target everywhere
);
CREATE TABLE claim_feature (
  claim_rev_id text NOT NULL REFERENCES claim_revision,
  feature      text NOT NULL,
  PRIMARY KEY (claim_rev_id, feature)
);
CREATE TABLE context_binder (
  context_id    text NOT NULL REFERENCES context,
  binder_id     text NOT NULL,          -- identity, never printed text
  sort_term_rev_id text REFERENCES term_revision,
  introducing_occurrence_id text REFERENCES occurrence,
  scope_note    text,
  PRIMARY KEY (context_id, binder_id)
);
CREATE TABLE context_assumption (
  context_id   text NOT NULL REFERENCES context,
  claim_id     text NOT NULL,
  claim_rev_id text NOT NULL,
  PRIMARY KEY (context_id, claim_id, claim_rev_id),
  FOREIGN KEY (claim_id, claim_rev_id)
    REFERENCES claim_revision (claim_id, claim_rev_id)
);

-- Binding / registration ------------------------------------------------
CREATE TABLE candidate_link (
  unit_id      text NOT NULL REFERENCES asserted_unit,
  claim_id     text NOT NULL,
  claim_rev_id text NOT NULL,
  method       text NOT NULL,
  provenance   text NOT NULL,
  PRIMARY KEY (unit_id, claim_id, claim_rev_id, method),
  FOREIGN KEY (claim_id, claim_rev_id)
    REFERENCES claim_revision (claim_id, claim_rev_id)
);
CREATE TABLE registration_alternative (
  alternative_id text PRIMARY KEY,
  unit_id        text NOT NULL REFERENCES asserted_unit,
  review_status  text NOT NULL CHECK (review_status IN ('accepted','rejected','pending','disputed')),
  reviewer       text,
  reviewed_at    timestamptz,
  policy_id      text,
  UNIQUE (alternative_id, unit_id),
  CHECK (review_status <> 'accepted' OR (reviewer IS NOT NULL AND reviewed_at IS NOT NULL))
);
CREATE TABLE alternative_target (
  alternative_id text NOT NULL REFERENCES registration_alternative,
  ordinal        integer NOT NULL,
  claim_id       text NOT NULL,
  claim_rev_id   text NOT NULL,
  fidelity       text NOT NULL,  -- exact/stronger/specialization/finite_instance/...
  direction      text NOT NULL,
  PRIMARY KEY (alternative_id, ordinal),
  FOREIGN KEY (claim_id, claim_rev_id)
    REFERENCES claim_revision (claim_id, claim_rev_id)
);
-- Accepted alternative must be nonempty: deferred constraint trigger.
CREATE OR REPLACE FUNCTION require_nonempty_alternative() RETURNS trigger
LANGUAGE plpgsql AS $$
BEGIN
  IF EXISTS (SELECT 1 FROM registration_alternative a
             WHERE a.review_status = 'accepted'
               AND NOT EXISTS (SELECT 1 FROM alternative_target t
                               WHERE t.alternative_id = a.alternative_id))
  THEN RAISE EXCEPTION 'accepted registration alternative is empty';
  END IF;
  RETURN NULL;
END $$;
CREATE CONSTRAINT TRIGGER alternative_nonempty
  AFTER INSERT OR UPDATE ON registration_alternative
  DEFERRABLE INITIALLY DEFERRED
  FOR EACH ROW EXECUTE FUNCTION require_nonempty_alternative();

-- Release ----------------------------------------------------------------
CREATE TABLE release (
  release_id        text PRIMARY KEY,
  git_commit        text NOT NULL,      -- no FD git_commit -> release
  policy_id         text NOT NULL,
  projector_version text NOT NULL,
  schema_rev        text NOT NULL
);
CREATE TABLE release_claim (
  release_id   text NOT NULL REFERENCES release,
  claim_id     text NOT NULL,
  claim_rev_id text NOT NULL,
  PRIMARY KEY (release_id, claim_id),   -- one revision per claim per release
  UNIQUE (release_id, claim_rev_id),
  FOREIGN KEY (claim_id, claim_rev_id)
    REFERENCES claim_revision (claim_id, claim_rev_id)
);
CREATE TABLE release_component (
  release_id     text NOT NULL REFERENCES release,
  component_kind text NOT NULL,         -- source/schema/policy/projector/index/...
  component_id   text NOT NULL,
  component_rev  text NOT NULL,
  PRIMARY KEY (release_id, component_kind, component_id)
);

-- Lineage ------------------------------------------------------------------
CREATE TABLE lineage_event (
  event_id  text PRIMARY KEY,
  kind      text NOT NULL CHECK (kind IN
    ('split','merge','supersede','narrow','correct','retract','tombstone')),
  rationale text NOT NULL
);
CREATE TABLE lineage_input (
  event_id text NOT NULL REFERENCES lineage_event,
  claim_id text NOT NULL, claim_rev_id text NOT NULL,
  PRIMARY KEY (event_id, claim_id, claim_rev_id),
  FOREIGN KEY (claim_id, claim_rev_id)
    REFERENCES claim_revision (claim_id, claim_rev_id)
);
CREATE TABLE lineage_output (
  event_id text NOT NULL REFERENCES lineage_event,
  claim_id text NOT NULL, claim_rev_id text NOT NULL,
  PRIMARY KEY (event_id, claim_id, claim_rev_id),
  FOREIGN KEY (claim_id, claim_rev_id)
    REFERENCES claim_revision (claim_id, claim_rev_id)
);

-- Inference / evidence / review / routes ----------------------------------
CREATE TABLE inference (
  inference_rev_id    text PRIMARY KEY,
  inference_id        text NOT NULL,
  conclusion_claim_id text NOT NULL,
  conclusion_rev_id   text NOT NULL,
  rule_id             text NOT NULL,
  context_id          text NOT NULL REFERENCES context,
  rank                integer NOT NULL,  -- route-local well-foundedness witness
  UNIQUE (inference_id, inference_rev_id),
  FOREIGN KEY (conclusion_claim_id, conclusion_rev_id)
    REFERENCES claim_revision (claim_id, claim_rev_id)
);
CREATE TABLE premise_use (
  inference_rev_id    text NOT NULL REFERENCES inference,
  slot                integer NOT NULL,  -- repeated lemma = distinct slots
  premise_claim_id    text NOT NULL,
  premise_rev_id      text NOT NULL,
  substitution_digest text,
  binder_ref          text,              -- context_binder.binder_id in scope
  PRIMARY KEY (inference_rev_id, slot),
  FOREIGN KEY (premise_claim_id, premise_rev_id)
    REFERENCES claim_revision (claim_id, claim_rev_id)
);
CREATE TABLE artifact (
  artifact_id text PRIMARY KEY,
  digest      text NOT NULL,
  custody     text NOT NULL CHECK (custody IN
    ('current','pinned_historical','external','mirror_only','removed','unavailable')),
  locator     text
);
CREATE TABLE evidence_run (
  run_id       text PRIMARY KEY,
  claim_id     text NOT NULL,
  claim_rev_id text NOT NULL,
  method       text NOT NULL,
  scope        text NOT NULL,            -- exact scope; finite stays finite
  status       text NOT NULL,            -- positive/negative/failed/unknown/...
  artifact_id  text REFERENCES artifact,
  policy_id    text,
  failure_detail text,
  legacy_label text,                     -- preserved verbatim, never overwritten
  FOREIGN KEY (claim_id, claim_rev_id)
    REFERENCES claim_revision (claim_id, claim_rev_id)
);
CREATE TABLE review_decision (
  decision_id  text PRIMARY KEY,
  subject_kind text NOT NULL,
  subject_id   text NOT NULL,
  decision     text NOT NULL,
  reviewer     text NOT NULL,            -- trusted issuer identity
  policy_id    text NOT NULL,
  supersedes_decision_id text REFERENCES review_decision,
  decided_at   timestamptz NOT NULL
);
CREATE TABLE attribution (
  claim_rev_id text NOT NULL REFERENCES claim_revision,
  party        text NOT NULL,
  role         text NOT NULL,            -- author/prior_art/rediscovery/contested/unassessed
  note         text,
  PRIMARY KEY (claim_rev_id, party, role)
);
CREATE TABLE support_route (
  route_id         text PRIMARY KEY,     -- one row per complete witness
  claim_id         text NOT NULL,
  claim_rev_id     text NOT NULL,
  release_id       text NOT NULL REFERENCES release,
  policy_id        text NOT NULL,
  witness_kind     text NOT NULL,        -- inference/checked_proof/computation/...
  inference_rev_id text REFERENCES inference,
  evidence_run_id  text REFERENCES evidence_run,
  status           text NOT NULL,        -- accepted/partial/unknown/rejected/...
  FOREIGN KEY (claim_id, claim_rev_id)
    REFERENCES claim_revision (claim_id, claim_rev_id),
  CHECK (inference_rev_id IS NOT NULL OR evidence_run_id IS NOT NULL)
);
CREATE TABLE route_obligation (
  route_id     text NOT NULL REFERENCES support_route,
  ordinal      integer NOT NULL,
  obligation_kind text NOT NULL,         -- premise/assumption/nonvacuity/...
  claim_id     text,
  claim_rev_id text,
  discharged_by_binder text,             -- NULL = external obligation remains
  PRIMARY KEY (route_id, ordinal),
  FOREIGN KEY (claim_id, claim_rev_id)
    REFERENCES claim_revision (claim_id, claim_rev_id)
);

COMMIT;
