-- antijoin_queries.sql -- ANA-300 pilot (PR #1592 repair)
--
-- Witness-producing verification queries for `claims_map_candidate`.
--
-- FENCES
--   * UNEXECUTED against PostgreSQL (parse-checked with pglast only;
--     completeness predicate views executed in SQLite via
--     test_sql_parity.py -- see claims_map.sql fences).
--   * AuthorityEffect: None. Zero rows certifies mapping disposition
--     completeness only, not claim truth or evidence adequacy.
--   * ONE completeness predicate (PR #1592 P1): every gate below derives
--     from complete_registration / dispositioned_claim / mapped_node /
--     registration_group_state in claims_map.sql. No query re-derives
--     completeness, revision currency, or joint all-of inline, so SQL
--     and check_claims_map.py cannot disagree on what "accepted and
--     complete" means. Candidate mappings never satisfy an antijoin.
--
-- PARAMETERS: :'paper', :'ledger_commit', :'dag_version', :'paper_blob'
-- (psql quoted interpolation; other drivers bind parameters).

SET search_path = claims_map_candidate, public;

-- Q0. Denominators (attach to every count that follows).
SELECT
  (SELECT count(*) FROM current_ledger_entry WHERE paper_id = :'paper')
    AS ledger_rows_current,
  (SELECT count(DISTINCT claim_id) FROM current_ledger_entry
    WHERE paper_id = :'paper') AS ledger_unique_claims,
  (SELECT count(*) FROM dag_node WHERE dag_version = :'dag_version')
    AS dag_nodes,
  (SELECT count(*) FROM mapping_alternative
    WHERE paper_id = :'paper' AND review_status = 'accepted')
    AS accepted_groups,
  (SELECT count(*) FROM mapping_alternative
    WHERE paper_id = :'paper' AND review_status = 'candidate')
    AS candidate_groups,
  (SELECT count(*) FROM complete_registration WHERE paper_id = :'paper')
    AS complete_registrations;

-- ===========================================================================
-- Q1. Ledger claims without a complete accepted disposition (gate: 0).
-- ===========================================================================

-- Q1.1 Undispositioned, strict gate form: no COMPLETE registration
-- (accepted + revision-current + shape-complete, joint all-of included
-- via the shared predicate -- PR #1592 finding 2).
SELECT DISTINCT e.paper_id, e.claim_id, e.status_local, e.paper_pointer
FROM current_ledger_entry e
WHERE e.paper_id = :'paper'
  AND NOT EXISTS (
    SELECT 1 FROM dispositioned_claim d
    WHERE d.paper_id = e.paper_id AND d.claim_id = e.claim_id)
ORDER BY e.claim_id;

-- Q1.2 Candidate-only claims (review queue; subset of Q1.1).
SELECT DISTINCT e.paper_id, e.claim_id
FROM current_ledger_entry e
WHERE e.paper_id = :'paper'
  AND EXISTS (
    SELECT 1 FROM mapping_alternative g
    WHERE g.paper_id = e.paper_id AND g.claim_id = e.claim_id
      AND g.review_status = 'candidate')
  AND NOT EXISTS (
    SELECT 1 FROM dispositioned_claim d
    WHERE d.paper_id = e.paper_id AND d.claim_id = e.claim_id)
ORDER BY e.claim_id;

-- Q1.3 Paper-side dual: mentioned IDs with no ledger row / accepted alias.
SELECT DISTINCT pm.mentioned_id
FROM paper_mention pm
WHERE pm.paper_id = :'paper' AND pm.paper_blob = :'paper_blob'
  AND NOT EXISTS (
    SELECT 1 FROM current_ledger_entry e
    WHERE e.paper_id = pm.paper_id AND e.claim_id = pm.mentioned_id)
  AND NOT EXISTS (
    SELECT 1 FROM claim_alias_candidate a
    WHERE a.alias_text = pm.mentioned_id
      AND (a.alias_paper_id IS NULL OR a.alias_paper_id = pm.paper_id)
      AND a.review_status = 'accepted' AND a.valid_to IS NULL)
ORDER BY pm.mentioned_id;

-- Q1.4 Disposition split, mutually exclusive, from the shared predicate.
WITH claims AS (
  SELECT DISTINCT paper_id, claim_id FROM current_ledger_entry
  WHERE paper_id = :'paper'
),
classified AS (
  SELECT c.claim_id,
    CASE
      WHEN EXISTS (SELECT 1 FROM dispositioned_claim d
                   WHERE d.paper_id = c.paper_id
                     AND d.claim_id = c.claim_id AND d.shape = 'exact')
        THEN 'mapped_exact'
      WHEN EXISTS (SELECT 1 FROM dispositioned_claim d
                   WHERE d.paper_id = c.paper_id
                     AND d.claim_id = c.claim_id AND d.shape = 'joint')
        THEN 'mapped_joint'
      WHEN EXISTS (SELECT 1 FROM dispositioned_claim d
                   WHERE d.paper_id = c.paper_id
                     AND d.claim_id = c.claim_id
                     AND d.shape = 'alternative')
        THEN 'mapped_alternative'
      WHEN EXISTS (SELECT 1 FROM dispositioned_claim d
                   WHERE d.paper_id = c.paper_id
                     AND d.claim_id = c.claim_id AND d.shape = 'bundle')
        THEN 'mapped_bundle'
      WHEN EXISTS (SELECT 1 FROM dispositioned_claim d
                   WHERE d.paper_id = c.paper_id
                     AND d.claim_id = c.claim_id AND d.shape = 'unmapped')
        THEN 'explicitly_unmapped'
      WHEN EXISTS (SELECT 1 FROM registration_group_state g
                   WHERE g.paper_id = c.paper_id
                     AND g.claim_id = c.claim_id
                     AND g.review_status = 'accepted'
                     AND g.revision_current = 1 AND g.is_complete = 0)
        THEN 'incomplete_target'
      WHEN EXISTS (SELECT 1 FROM mapping_alternative g
                   WHERE g.paper_id = c.paper_id
                     AND g.claim_id = c.claim_id
                     AND g.review_status = 'accepted')
        THEN 'stale_only'
      WHEN EXISTS (SELECT 1 FROM mapping_alternative g
                   WHERE g.paper_id = c.paper_id
                     AND g.claim_id = c.claim_id
                     AND g.review_status = 'candidate')
        THEN 'candidate_only'
      WHEN EXISTS (SELECT 1 FROM mapping_alternative g
                   WHERE g.paper_id = c.paper_id
                     AND g.claim_id = c.claim_id
                     AND g.review_status = 'rejected')
        THEN 'rejected_only'
      ELSE 'undispositioned'
    END AS disposition
  FROM claims c
)
SELECT disposition, count(*) AS claims
FROM classified GROUP BY disposition ORDER BY disposition;

-- Q1.5 Explicitly unmapped by reason (complete registrations only).
SELECT m.unmapped_reason, count(DISTINCT m.claim_id) AS claims
FROM claim_dag_mapping m
JOIN complete_registration c
  ON c.paper_id = m.paper_id AND c.claim_id = m.claim_id
 AND c.alternative_id = m.alternative_id AND c.shape = 'unmapped'
WHERE m.paper_id = :'paper'
GROUP BY m.unmapped_reason ORDER BY m.unmapped_reason;

-- ===========================================================================
-- Q2. DAG nodes without a paper claim (expected LARGE; classification).
-- Mapped = target of a complete registration ONLY (PR #1592 finding 3):
-- present targets of incomplete joint groups appear here, unmapped.
-- ===========================================================================
SELECT n.dag_version, n.node_id, n.node_kind, n.locator
FROM dag_node n
WHERE n.dag_version = :'dag_version'
  AND NOT EXISTS (
    SELECT 1 FROM mapped_node mn
    WHERE mn.dag_version = n.dag_version AND mn.node_id = n.node_id)
ORDER BY n.node_id;

-- Q2.2 Counted by node_kind.
SELECT n.node_kind, count(*) AS nodes_without_complete_mapping
FROM dag_node n
WHERE n.dag_version = :'dag_version'
  AND NOT EXISTS (
    SELECT 1 FROM mapped_node mn
    WHERE mn.dag_version = n.dag_version AND mn.node_id = n.node_id)
GROUP BY n.node_kind
ORDER BY nodes_without_complete_mapping DESC, n.node_kind;

-- Q2.3 Candidate-only nodes (DAG-side review queue).
SELECT n.dag_version, n.node_id, n.node_kind
FROM dag_node n
WHERE n.dag_version = :'dag_version'
  AND EXISTS (
    SELECT 1 FROM claim_dag_mapping m
    JOIN mapping_alternative g
      ON g.paper_id = m.paper_id AND g.claim_id = m.claim_id
     AND g.alternative_id = m.alternative_id
    WHERE m.dag_version = n.dag_version AND m.node_id = n.node_id
      AND g.review_status = 'candidate')
  AND NOT EXISTS (
    SELECT 1 FROM mapped_node mn
    WHERE mn.dag_version = n.dag_version AND mn.node_id = n.node_id)
ORDER BY n.node_id;

-- Q2.4 Bundle witnesses (complete bundle registrations only).
SELECT m.dag_version, m.node_id,
       count(DISTINCT (m.paper_id, m.claim_id)) AS claims,
       count(DISTINCT m.paper_id) AS papers
FROM claim_dag_mapping m
JOIN complete_registration c
  ON c.paper_id = m.paper_id AND c.claim_id = m.claim_id
 AND c.alternative_id = m.alternative_id AND c.shape = 'bundle'
GROUP BY m.dag_version, m.node_id
HAVING count(DISTINCT (m.paper_id, m.claim_id)) > 1
ORDER BY claims DESC, m.node_id;

-- ===========================================================================
-- Q3. Duplicates and mirror drift (findings, not auto-deletions).
-- ===========================================================================

-- Q3.1 Duplicate claim IDs WITHIN one rendering (source_document_id
-- fixed): a duplicate here is not a mirror artefact.
SELECT paper_id, claim_id, source_document_id,
       count(*) AS rows, count(DISTINCT row_digest) AS variants,
       count(DISTINCT claim_rev_id) AS revisions
FROM ledger_entry
WHERE paper_id = :'paper' AND ledger_commit = :'ledger_commit'
GROUP BY paper_id, claim_id, source_document_id
HAVING count(*) > 1
ORDER BY claim_id, source_document_id;

-- Q3.2 Same ID text across papers (alias adjudication queue).
SELECT claim_id, count(DISTINCT paper_id) AS papers,
       count(DISTINCT row_digest) AS variants
FROM ledger_entry
WHERE ledger_commit = :'ledger_commit'
GROUP BY claim_id
HAVING count(DISTINCT paper_id) > 1
ORDER BY claim_id;

-- Q3.3 Mirror drift (PR #1592 P2): same (paper, claim, commit) in two
-- DIFFERENT renderings (source_document_id differs, roles ledger /
-- ledger_mirror) with different row_digest. Duplicates inside one
-- rendering cannot enter this query; Q3.1 owns those.
SELECT a.paper_id, a.claim_id,
       a.source_document_id AS rendering_a,
       b.source_document_id AS rendering_b,
       da.role AS role_a, db.role AS role_b,
       a.row_digest AS digest_a, b.row_digest AS digest_b
FROM ledger_entry a
JOIN ledger_entry b
  ON b.paper_id = a.paper_id AND b.claim_id = a.claim_id
 AND b.ledger_commit = a.ledger_commit
 AND b.source_document_id > a.source_document_id
JOIN paper_document da ON da.document_id = a.source_document_id
JOIN paper_document db ON db.document_id = b.source_document_id
WHERE a.paper_id = :'paper' AND a.ledger_commit = :'ledger_commit'
  AND da.role IN ('ledger', 'ledger_mirror')
  AND db.role IN ('ledger', 'ledger_mirror')
  AND a.row_digest <> b.row_digest
ORDER BY a.claim_id, rendering_a, rendering_b;

-- Q3.4 Duplicate mapping assertions across groups.
SELECT m.paper_id, m.claim_id, m.dag_version, m.node_id,
       g.review_status, count(*) AS assertions,
       count(DISTINCT m.alternative_id) AS groups,
       count(DISTINCT g.shape) AS shapes
FROM claim_dag_mapping m
JOIN mapping_alternative g
  ON g.paper_id = m.paper_id AND g.claim_id = m.claim_id
 AND g.alternative_id = m.alternative_id
WHERE m.paper_id = :'paper' AND m.node_id IS NOT NULL
GROUP BY m.paper_id, m.claim_id, m.dag_version, m.node_id,
         g.review_status
HAVING count(*) > 1
ORDER BY m.claim_id, m.node_id;

-- ===========================================================================
-- Q4. Stale / incomplete (queue for re-review; stale <> wrong).
-- ===========================================================================

-- Q4.1 Accepted group bound to a superseded revision.
SELECT DISTINCT g.paper_id, g.claim_id, g.alternative_id,
       g.claim_rev_id AS bound_rev, e.claim_rev_id AS current_rev
FROM mapping_alternative g
JOIN current_ledger_entry e
  ON e.paper_id = g.paper_id AND e.claim_id = g.claim_id
WHERE g.paper_id = :'paper' AND g.review_status = 'accepted'
  AND g.claim_rev_id <> e.claim_rev_id
ORDER BY g.claim_id, g.alternative_id;

-- Q4.2 Ledger reconciled against an older paper revision.
SELECT DISTINCT e.paper_id, e.ledger_commit,
       e.paper_blob AS reconciled_paper_blob,
       d.observed_blob AS current_paper_blob
FROM current_ledger_entry e
JOIN paper_document d
  ON d.paper_id = e.paper_id AND d.role = 'paper' AND d.is_canonical
WHERE e.paper_id = :'paper'
  AND e.paper_blob IS DISTINCT FROM d.observed_blob;

-- Q4.3 Stale locator (hash-bound historical exempt by classification).
SELECT n.dag_version, n.node_id, n.locator
FROM dag_node n
WHERE n.dag_version = :'dag_version'
  AND n.locator_exists_current = false
  AND n.locator_current IS NULL
  AND NOT n.locator_historical
ORDER BY n.node_id;

-- Q4.4 Incomplete accepted groups at current revision (shared predicate
-- state; these claims are NOT dispositioned and their present targets
-- are NOT mapped -- Q1.1/Q2.1 agree by construction).
SELECT paper_id, claim_id, alternative_id, shape,
       present_targets, expected_target_count
FROM registration_group_state
WHERE paper_id = :'paper' AND review_status = 'accepted'
  AND revision_current = 1 AND is_complete = 0
ORDER BY claim_id, alternative_id;

-- ===========================================================================
-- Q5. Integrity extras.
-- ===========================================================================

-- Q5.1 Orphan depends_on.
SELECT DISTINCT d.paper_id, d.claim_id,
       d.depends_paper_id, d.depends_claim_id
FROM ledger_dependency d
WHERE d.paper_id = :'paper' AND d.ledger_commit = :'ledger_commit'
  AND NOT EXISTS (
    SELECT 1 FROM current_ledger_entry e
    WHERE e.paper_id = d.depends_paper_id
      AND e.claim_id = d.depends_claim_id)
ORDER BY d.claim_id, d.depends_claim_id;

-- Q5.2 Mapping group for a claim absent from the current projection.
SELECT g.paper_id, g.claim_id, g.alternative_id, g.shape,
       g.review_status
FROM mapping_alternative g
WHERE g.paper_id = :'paper'
  AND NOT EXISTS (
    SELECT 1 FROM current_ledger_entry e
    WHERE e.paper_id = g.paper_id AND e.claim_id = g.claim_id)
ORDER BY g.claim_id, g.alternative_id;

-- Q5.3 paper_pointer anchor absent in current paper revision.
SELECT DISTINCT e.paper_id, e.claim_id, e.paper_pointer
FROM current_ledger_entry e
WHERE e.paper_id = :'paper' AND e.paper_pointer <> 'ledger_only'
  AND NOT EXISTS (
    SELECT 1 FROM paper_anchor a
    WHERE a.paper_id = e.paper_id AND a.paper_blob = :'paper_blob'
      AND a.anchor = e.paper_pointer)
ORDER BY e.claim_id;

-- Q5.4 status_class derivation missing for a local status in use.
SELECT e.status_local, count(*) AS rows_without_status_class
FROM current_ledger_entry e
WHERE e.paper_id = :'paper' AND e.status_class IS NULL
GROUP BY e.status_local
ORDER BY e.status_local;
