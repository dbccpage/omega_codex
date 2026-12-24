-- antijoin_queries.sql -- ANA-300 pilot, Part C tooling
--
-- Witness-producing verification queries for `claims_map_candidate`,
-- adapted from DESIGN.md section 7 (with section 5 cardinality semantics).
--
-- FENCES
--   * UNEXECUTED, like claims_map.sql. Candidate queries for an isolated-DB
--     test; not run against any live database.
--   * AuthorityEffect: None. A query returning zero rows certifies mapping
--     *disposition completeness* only -- not claim truth, not evidence
--     adequacy, not registration, not verification.
--   * Candidate mappings never satisfy an antijoin; only `accepted` do.
--     Candidate-only is reported as its own class, never pooled.
--   * Every query is keyed so join fan-out cannot duplicate witnesses
--     (the M1 composite-antijoin discipline): one row per finding.
--   * No reference to `m1_candidate`: the design's alias check against
--     `m1_candidate.alias` is adapted to the local
--     `claim_alias_candidate` table (see claims_map.sql fences). If M1's
--     registry is confirmed to exist, repoint Q1.3 and delete the local
--     table; do not maintain both.
--
-- PARAMETERS (bind before running; psql-style shown, adapt to your driver)
--   :'paper'         paper identity, e.g. 'ANA-000'
--   :'ledger_commit' current projection commit for that paper
--                    (or use current_ledger_entry and drop the predicate)
--   :'dag_version'   e.g. 'v2'
--   :'paper_blob'    current paper.md blob for that paper
-- Example (isolated DB only):
--   psql -v paper=ANA-000 -v ledger_commit=<commit> -v dag_version=v2 \
--        -v paper_blob=<blob> -f antijoin_queries.sql
-- With psql, :'name' is quoted interpolation. Other drivers: replace
-- :'paper' etc. with bound parameters; never string-splice untrusted input.
--
-- Denominators: every count below is meaningless without its denominator.
-- Ledger-side denominator = distinct (paper_id, claim_id) in the current
-- projection (report raw row count alongside; duplicates, Q3.1, make them
-- differ). DAG-side denominator = dag_node rows at :'dag_version'.

SET search_path = claims_map_candidate, public;

-- ===========================================================================
-- Q0. Denominators (run first; attach to every count that follows)
-- ===========================================================================
SELECT
  (SELECT count(*) FROM ledger_entry
    WHERE paper_id = :'paper' AND ledger_commit = :'ledger_commit')
    AS ledger_rows,
  (SELECT count(DISTINCT claim_id) FROM ledger_entry
    WHERE paper_id = :'paper' AND ledger_commit = :'ledger_commit')
    AS ledger_unique_claims,
  (SELECT count(*) FROM dag_node WHERE dag_version = :'dag_version')
    AS dag_nodes,
  (SELECT count(*) FROM claim_dag_mapping
    WHERE paper_id = :'paper' AND review_status = 'accepted')
    AS accepted_mapping_rows,
  (SELECT count(*) FROM claim_dag_mapping
    WHERE paper_id = :'paper' AND review_status = 'candidate')
    AS candidate_mapping_rows;

-- ===========================================================================
-- Q1. Ledger claims without an accepted disposition (DESIGN sec. 7.1)
-- Defect-shaped; gate target: 0 undispositioned (sec. 8 step 6).
-- ===========================================================================

-- Q1.1 Undispositioned, strict form: no accepted mapping bound to the
-- claim's CURRENT revision. A stale accepted mapping (sec. 7.4) does not
-- satisfy this until re-accepted at the current revision; neither does a
-- candidate. (Literal sec. 7.1 omits the revision join; the strict form is
-- the gate form. Drop `m.claim_rev_id = e.claim_rev_id` for the literal
-- form and report both if they differ -- the difference is Q4.1.)
SELECT DISTINCT e.paper_id, e.claim_id, e.status_local, e.paper_pointer
FROM ledger_entry e
WHERE e.paper_id = :'paper' AND e.ledger_commit = :'ledger_commit'
  AND NOT EXISTS (
    SELECT 1 FROM claim_dag_mapping m
    WHERE m.paper_id = e.paper_id AND m.claim_id = e.claim_id
      AND m.review_status = 'accepted'
      AND m.claim_rev_id = e.claim_rev_id)
ORDER BY e.claim_id;

-- Q1.2 Candidate-only claims: proposed correspondence exists, nothing
-- accepted at the current revision. Subset of Q1.1, reported separately,
-- never pooled with mapped. This is the review queue, sized honestly.
SELECT DISTINCT e.paper_id, e.claim_id
FROM ledger_entry e
WHERE e.paper_id = :'paper' AND e.ledger_commit = :'ledger_commit'
  AND EXISTS (
    SELECT 1 FROM claim_dag_mapping m
    WHERE m.paper_id = e.paper_id AND m.claim_id = e.claim_id
      AND m.review_status = 'candidate')
  AND NOT EXISTS (
    SELECT 1 FROM claim_dag_mapping m
    WHERE m.paper_id = e.paper_id AND m.claim_id = e.claim_id
      AND m.review_status = 'accepted'
      AND m.claim_rev_id = e.claim_rev_id)
ORDER BY e.claim_id;

-- Q1.3 Paper-side dual (TS-01/03/04 shape): IDs mentioned in paper.md with
-- no ledger row and no currently-valid accepted alias. A mention is not a
-- mapping (sec. 1.2); resolution is sec. 3 rule 5 (add row under the exact
-- ID, register an alias, or record mentioned_not_claimed) -- never
-- renumbering the mention. Adapted from m1_candidate.alias to the local
-- claim_alias_candidate (see fences).
SELECT DISTINCT pm.mentioned_id
FROM paper_mention pm
WHERE pm.paper_id = :'paper' AND pm.paper_blob = :'paper_blob'
  AND NOT EXISTS (
    SELECT 1 FROM ledger_entry e
    WHERE e.paper_id = pm.paper_id
      AND e.claim_id = pm.mentioned_id
      AND e.ledger_commit = :'ledger_commit')
  AND NOT EXISTS (
    SELECT 1 FROM claim_alias_candidate a
    WHERE a.alias_text = pm.mentioned_id
      AND (a.alias_paper_id IS NULL OR a.alias_paper_id = pm.paper_id)
      AND a.review_status = 'accepted'
      AND a.valid_to IS NULL)
ORDER BY pm.mentioned_id;

-- Q1.4 Disposition count split. Classes are mutually exclusive by the
-- priority order below and are reported separately, never pooled.
-- Denominator: ledger_unique_claims from Q0. Note the joint/alternative
-- completeness test: an accepted joint group registers only when its
-- present target count reaches expected_target_count (all-of, AND); an
-- accepted alternative group registers with >= 1 present target (any-of,
-- OR). Bundle counts as mapped-bundle, with per-claim fidelity as recorded
-- (partial unless reviewed exact) -- it is not mapped-exact.
WITH claims AS (
  SELECT DISTINCT paper_id, claim_id, claim_rev_id
  FROM ledger_entry
  WHERE paper_id = :'paper' AND ledger_commit = :'ledger_commit'
),
accepted_current AS (
  SELECT m.*
  FROM claim_dag_mapping m
  JOIN claims c
    ON c.paper_id = m.paper_id AND c.claim_id = m.claim_id
   AND c.claim_rev_id = m.claim_rev_id
  WHERE m.review_status = 'accepted'
),
group_state AS (
  SELECT paper_id, claim_id, alternative_id, shape,
         count(node_id) AS present_targets,
         max(expected_target_count) AS expected_targets,
         bool_and(fidelity = 'exact') AS all_exact
  FROM accepted_current
  GROUP BY paper_id, claim_id, alternative_id, shape
),
classified AS (
  SELECT c.claim_id,
    CASE
      WHEN EXISTS (SELECT 1 FROM group_state g
                   WHERE g.claim_id = c.claim_id AND g.shape = 'exact')
        THEN 'mapped_exact'
      WHEN EXISTS (SELECT 1 FROM group_state g
                   WHERE g.claim_id = c.claim_id AND g.shape = 'joint'
                     AND g.present_targets >= g.expected_targets)
        THEN 'mapped_joint'
      WHEN EXISTS (SELECT 1 FROM group_state g
                   WHERE g.claim_id = c.claim_id AND g.shape = 'alternative'
                     AND g.present_targets >= 1)
        THEN 'mapped_alternative'
      WHEN EXISTS (SELECT 1 FROM group_state g
                   WHERE g.claim_id = c.claim_id AND g.shape = 'bundle')
        THEN 'mapped_bundle'
      WHEN EXISTS (SELECT 1 FROM group_state g
                   WHERE g.claim_id = c.claim_id AND g.shape = 'unmapped')
        THEN 'explicitly_unmapped'
      WHEN EXISTS (SELECT 1 FROM group_state g
                   WHERE g.claim_id = c.claim_id AND g.shape = 'joint'
                     AND g.present_targets < g.expected_targets)
        THEN 'incomplete_joint'
      WHEN EXISTS (SELECT 1 FROM claim_dag_mapping m
                   WHERE m.paper_id = c.paper_id AND m.claim_id = c.claim_id
                     AND m.review_status = 'accepted')
        THEN 'stale_only'          -- accepted, but not at current revision
      WHEN EXISTS (SELECT 1 FROM claim_dag_mapping m
                   WHERE m.paper_id = c.paper_id AND m.claim_id = c.claim_id
                     AND m.review_status = 'candidate')
        THEN 'candidate_only'
      ELSE 'undispositioned'
    END AS disposition
  FROM claims c
)
SELECT disposition, count(*) AS claims
FROM classified
GROUP BY disposition
ORDER BY disposition;
-- Gate reading: mapped_* + explicitly_unmapped are dispositioned.
-- incomplete_joint / stale_only / candidate_only / undispositioned are not,
-- and each names a different next action (complete the group, re-review at
-- current revision, review the candidate, disposition from scratch).

-- Q1.5 Explicitly unmapped, by reason (accepted shape='unmapped' only).
SELECT m.unmapped_reason, count(DISTINCT m.claim_id) AS claims
FROM claim_dag_mapping m
WHERE m.paper_id = :'paper'
  AND m.review_status = 'accepted' AND m.shape = 'unmapped'
GROUP BY m.unmapped_reason
ORDER BY m.unmapped_reason;

-- ===========================================================================
-- Q2. DAG nodes without a paper claim (DESIGN sec. 7.2)
-- Expected LARGE and not a defect count (sec. 1.4: ~4,802 v2 nodes supplied
-- vs ~130 ledger IDs for one paper). Classification, not repair: do not
-- mint paper claims to shrink this antijoin.
-- ===========================================================================

-- Q2.1 Witness list (one row per node). Scope note: "without a paper claim"
-- here means without an accepted mapping from ANY paper; add
-- `AND m.paper_id = :'paper'` inside the NOT EXISTS for the per-paper
-- reading, and say which reading you are reporting.
SELECT n.dag_version, n.node_id, n.node_kind, n.locator
FROM dag_node n
WHERE n.dag_version = :'dag_version'
  AND NOT EXISTS (
    SELECT 1 FROM claim_dag_mapping m
    WHERE m.dag_version = n.dag_version AND m.node_id = n.node_id
      AND m.review_status = 'accepted')
ORDER BY n.node_id;

-- Q2.2 Same antijoin, counted by node_kind (the reportable form).
SELECT n.node_kind, count(*) AS nodes_without_accepted_mapping
FROM dag_node n
WHERE n.dag_version = :'dag_version'
  AND NOT EXISTS (
    SELECT 1 FROM claim_dag_mapping m
    WHERE m.dag_version = n.dag_version AND m.node_id = n.node_id
      AND m.review_status = 'accepted')
GROUP BY n.node_kind
ORDER BY nodes_without_accepted_mapping DESC, n.node_kind;

-- Q2.3 Candidate-only nodes: referenced by candidate mappings, by no
-- accepted mapping. The DAG-side review queue; never pooled with mapped.
SELECT n.dag_version, n.node_id, n.node_kind
FROM dag_node n
WHERE n.dag_version = :'dag_version'
  AND EXISTS (
    SELECT 1 FROM claim_dag_mapping m
    WHERE m.dag_version = n.dag_version AND m.node_id = n.node_id
      AND m.review_status = 'candidate')
  AND NOT EXISTS (
    SELECT 1 FROM claim_dag_mapping m
    WHERE m.dag_version = n.dag_version AND m.node_id = n.node_id
      AND m.review_status = 'accepted')
ORDER BY n.node_id;

-- Q2.4 Bundle witnesses: nodes carrying many claims (sec. 5). Group-label
-- matches (ANA001/ANA002 shape) land here as candidate bundles until
-- reviewed; fidelity per claim is partial unless reviewed exact.
SELECT m.dag_version, m.node_id,
       count(DISTINCT (m.paper_id, m.claim_id)) AS claims,
       count(DISTINCT m.paper_id) AS papers
FROM claim_dag_mapping m
WHERE m.shape = 'bundle' AND m.review_status = 'accepted'
GROUP BY m.dag_version, m.node_id
HAVING count(DISTINCT (m.paper_id, m.claim_id)) > 1
ORDER BY claims DESC, m.node_id;

-- ===========================================================================
-- Q3. Duplicate IDs (DESIGN sec. 7.3)
-- Findings for adjudication, not auto-deletions: a duplicate may be a
-- deliberate restatement, a split that never minted child IDs, or a
-- consolidation artefact. Never delete a credit/attribution-bearing row on
-- a blanket approval. (Representable because ledger_entry's PK includes
-- ledger_row_ordinal; see claims_map.sql adaptation 1.)
-- ===========================================================================

-- Q3.1 Within one paper + ledger revision (ANA-000: 135 rows / 130 IDs).
SELECT paper_id, claim_id,
       count(*) AS rows,
       count(DISTINCT row_digest) AS variants,
       count(DISTINCT claim_rev_id) AS revisions
FROM ledger_entry
WHERE paper_id = :'paper' AND ledger_commit = :'ledger_commit'
GROUP BY paper_id, claim_id
HAVING count(*) > 1
ORDER BY claim_id;
-- rows>1, variants=1 -> exact duplicate row (dedupe candidate)
-- rows>1, variants>1 -> same ID, different content (adjudicate; cf.
--                       IRL-M08/IRL-E01 shared declaration, Part VI x2)

-- Q3.2 Same ID text across papers with different content (alias check,
-- sec. 3.2). Same text in two papers is two claims until a reviewed alias
-- record says otherwise; this query sizes that adjudication queue.
SELECT claim_id,
       count(DISTINCT paper_id) AS papers,
       count(DISTINCT row_digest) AS variants
FROM ledger_entry
WHERE ledger_commit = :'ledger_commit'
GROUP BY claim_id
HAVING count(DISTINCT paper_id) > 1
ORDER BY claim_id;

-- Q3.3 md vs yaml mirror drift (ANA-301 shape, sec. 2.4): same
-- (paper, claim) projected from two ledger files at one commit (distinct
-- ledger_blob) with different row_digest. One rendering is declared
-- source_of_truth in paper_document; the other is generated/validated.
SELECT a.paper_id, a.claim_id,
       a.ledger_blob AS blob_a, b.ledger_blob AS blob_b,
       a.row_digest AS digest_a, b.row_digest AS digest_b
FROM ledger_entry a
JOIN ledger_entry b
  ON b.paper_id = a.paper_id AND b.claim_id = a.claim_id
 AND b.ledger_commit = a.ledger_commit
 AND b.ledger_blob > a.ledger_blob      -- each unordered pair once
WHERE a.paper_id = :'paper' AND a.ledger_commit = :'ledger_commit'
  AND a.row_digest <> b.row_digest
ORDER BY a.claim_id;

-- Q3.4 Duplicate mapping assertions: same claim, group, target, and review
-- state asserted more than once (the unique index in claims_map.sql blocks
-- the exact-target case at load; this catches cross-group restatement of
-- the same correspondence, which may be legitimate alternative structure
-- or accidental double-counting -- adjudicate, do not assume).
SELECT paper_id, claim_id, dag_version, node_id, review_status,
       count(*) AS assertions,
       count(DISTINCT alternative_id) AS groups,
       count(DISTINCT shape) AS shapes
FROM claim_dag_mapping
WHERE paper_id = :'paper' AND node_id IS NOT NULL
GROUP BY paper_id, claim_id, dag_version, node_id, review_status
HAVING count(*) > 1
ORDER BY claim_id, node_id;

-- ===========================================================================
-- Q4. Stale revision (DESIGN sec. 7.4). Stale <> wrong: queue for re-review.
-- Until re-accepted at the current revision, a stale mapping does not
-- satisfy Q1.1.
-- ===========================================================================

-- Q4.1 Accepted mapping bound to a superseded claim revision.
SELECT DISTINCT m.paper_id, m.claim_id, m.mapping_id,
       m.claim_rev_id AS bound_rev, e.claim_rev_id AS current_rev
FROM claim_dag_mapping m
JOIN ledger_entry e
  ON e.paper_id = m.paper_id AND e.claim_id = m.claim_id
 AND e.ledger_commit = :'ledger_commit'
WHERE m.paper_id = :'paper'
  AND m.review_status = 'accepted'
  AND m.claim_rev_id <> e.claim_rev_id
ORDER BY m.claim_id, m.mapping_id;

-- Q4.2 Ledger reconciled against an older paper revision than current:
-- paper_pointer anchors and mention extraction must be re-run; mappings
-- re-reviewed if the asserted text changed. Digest equality alone never
-- re-anchors. (Current paper blob from the registry observation.)
SELECT DISTINCT e.paper_id, e.ledger_commit,
       e.paper_blob AS reconciled_paper_blob,
       d.observed_blob AS current_paper_blob
FROM ledger_entry e
JOIN paper_document d
  ON d.paper_id = e.paper_id AND d.role = 'paper' AND d.is_canonical
WHERE e.paper_id = :'paper' AND e.ledger_commit = :'ledger_commit'
  AND e.paper_blob IS DISTINCT FROM d.observed_blob;

-- Q4.3 Stale locator: path no longer exists at current main and no
-- re-anchored equivalent recorded. Hash-bound historical locators are
-- exempt by classification (locator_historical), not by silence; unchecked
-- locators (locator_exists_current IS NULL) are counted separately below
-- the witness list in reporting -- unchecked is not stale and not fresh.
SELECT n.dag_version, n.node_id, n.locator
FROM dag_node n
WHERE n.dag_version = :'dag_version'
  AND n.locator_exists_current = false
  AND n.locator_current IS NULL
  AND NOT n.locator_historical
ORDER BY n.node_id;

-- Q4.4 Incomplete joint groups (accepted): present targets below the
-- reviewed expected count. These claims are NOT mapped_joint in Q1.4.
SELECT m.paper_id, m.claim_id, m.alternative_id,
       count(m.node_id) AS present_targets,
       max(m.expected_target_count) AS expected_targets
FROM claim_dag_mapping m
WHERE m.paper_id = :'paper'
  AND m.review_status = 'accepted' AND m.shape = 'joint'
GROUP BY m.paper_id, m.claim_id, m.alternative_id
HAVING count(m.node_id) < max(m.expected_target_count)
ORDER BY m.claim_id, m.alternative_id;

-- ===========================================================================
-- Q5. Integrity extras (DESIGN sec. 7.5; cheap, run with the above)
-- ===========================================================================

-- Q5.1 Orphan depends_on: target ID absent from the target paper's current
-- projection. (If the target paper has no current projection loaded, every
-- cross-paper dep lands here: check ledger_projection before adjudicating.)
SELECT DISTINCT d.paper_id, d.claim_id,
       d.depends_paper_id, d.depends_claim_id
FROM ledger_dependency d
WHERE d.paper_id = :'paper' AND d.ledger_commit = :'ledger_commit'
  AND NOT EXISTS (
    SELECT 1 FROM current_ledger_entry e
    WHERE e.paper_id = d.depends_paper_id
      AND e.claim_id = d.depends_claim_id)
ORDER BY d.claim_id, d.depends_claim_id;

-- Q5.2 Mapping to a claim absent from the current projection (any review
-- state). No FK prevents this by design (see claims_map.sql); it is a
-- finding: retired claim, wrong paper scope, or projection lag.
SELECT m.mapping_id, m.paper_id, m.claim_id, m.shape, m.review_status
FROM claim_dag_mapping m
WHERE m.paper_id = :'paper'
  AND NOT EXISTS (
    SELECT 1 FROM ledger_entry e
    WHERE e.paper_id = m.paper_id AND e.claim_id = m.claim_id
      AND e.ledger_commit = :'ledger_commit')
ORDER BY m.claim_id, m.mapping_id;

-- Q5.3 paper_pointer anchor absent in the current paper revision.
-- 'ledger_only' is an explicit value, not a missing anchor.
SELECT DISTINCT e.paper_id, e.claim_id, e.paper_pointer
FROM ledger_entry e
WHERE e.paper_id = :'paper' AND e.ledger_commit = :'ledger_commit'
  AND e.paper_pointer <> 'ledger_only'
  AND NOT EXISTS (
    SELECT 1 FROM paper_anchor a
    WHERE a.paper_id = e.paper_id
      AND a.paper_blob = :'paper_blob'
      AND a.anchor = e.paper_pointer)
ORDER BY e.claim_id;

-- Q5.4 status_class derivation missing for a local status value in use.
-- The derivation is a per-paper declared mapping (sec. 4); a NULL here is
-- an undeclared mapping, never a licence to guess a global status.
SELECT e.status_local, count(*) AS rows_without_status_class
FROM ledger_entry e
WHERE e.paper_id = :'paper' AND e.ledger_commit = :'ledger_commit'
  AND e.status_class IS NULL
GROUP BY e.status_local
ORDER BY e.status_local;

-- Q5.5 Evidence pointer path absent at pinned commit: NOT expressed here.
-- It needs a repo-tree projection (path existence at a commit) that this
-- candidate schema does not carry; classify active vs historical before
-- any repair (sec. 7.5 / M0 link census). Recorded as an open carrier
-- question, not silently dropped.
