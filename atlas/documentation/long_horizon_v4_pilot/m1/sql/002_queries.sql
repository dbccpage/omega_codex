-- M1 candidate queries (PostgreSQL). Unexecuted; see 001 header.
-- Each query names its §9 ID and failing witness.

SET search_path = m1_candidate, public;

-- Q03 simple antijoin (§3 verbatim semantics). accepted_exact_link is
-- the single-target accepted alternative, fidelity = 'exact'.
CREATE OR REPLACE VIEW accepted_exact_link AS
SELECT a.unit_id, t.claim_id, t.claim_rev_id
FROM registration_alternative a
JOIN alternative_target t ON t.alternative_id = a.alternative_id
WHERE a.review_status = 'accepted' AND t.fidelity = 'exact'
  AND NOT EXISTS (SELECT 1 FROM alternative_target t2
                  WHERE t2.alternative_id = a.alternative_id
                    AND t2.ordinal <> t.ordinal);

CREATE OR REPLACE FUNCTION missing_units_simple(p_paper_rev text, p_release text)
RETURNS TABLE (occurrence_id text, unit_id text, span_anchor text)
LANGUAGE sql STABLE AS $$
  SELECT u.occurrence_id, u.unit_id,
         (SELECT min(s.span_id) FROM occurrence_span os
          JOIN source_span s ON s.span_id = os.span_id
          WHERE os.occurrence_id = u.occurrence_id)
  FROM asserted_unit u
  JOIN occurrence o ON o.occurrence_id = u.occurrence_id
  WHERE o.paper_rev_id = p_paper_rev AND u.required
    AND NOT EXISTS (
      SELECT 1
      FROM accepted_exact_link l
      JOIN release_claim m
        ON m.claim_id = l.claim_id AND m.claim_rev_id = l.claim_rev_id
      WHERE l.unit_id = u.unit_id AND m.release_id = p_release)
$$;

-- Q03 composite: registered iff EXISTS accepted, nonempty alternative
-- whose ALL targets are in the release at the bound revisions.
-- Incomplete alternatives, stale revisions, weak candidates (they are
-- in candidate_link, never here) do not register. Antijoin on unit
-- key: one witness row per missing unit regardless of join fan-out.
CREATE OR REPLACE FUNCTION missing_units_composite(p_paper_rev text, p_release text)
RETURNS TABLE (occurrence_id text, unit_id text, clause_ordinal integer)
LANGUAGE sql STABLE AS $$
  SELECT u.occurrence_id, u.unit_id, u.clause_ordinal
  FROM asserted_unit u
  JOIN occurrence o ON o.occurrence_id = u.occurrence_id
  WHERE o.paper_rev_id = p_paper_rev AND u.required
    AND NOT EXISTS (
      SELECT 1
      FROM registration_alternative a
      WHERE a.unit_id = u.unit_id AND a.review_status = 'accepted'
        AND EXISTS (SELECT 1 FROM alternative_target t
                    WHERE t.alternative_id = a.alternative_id)
        AND NOT EXISTS (
          SELECT 1 FROM alternative_target t
          WHERE t.alternative_id = a.alternative_id
            AND NOT EXISTS (
              SELECT 1 FROM release_claim m
              WHERE m.release_id = p_release
                AND m.claim_id = t.claim_id
                AND m.claim_rev_id = t.claim_rev_id)))
$$;

-- Q02 span coverage: spans of a revision attached to no occurrence.
-- (Byte-interval completeness vs the segmentation manifest is a
-- projection-validation diff; this catches extracted-but-unattached.)
CREATE OR REPLACE FUNCTION unattached_spans(p_paper_rev text)
RETURNS SETOF source_span LANGUAGE sql STABLE AS $$
  SELECT s.* FROM source_span s
  WHERE s.paper_rev_id = p_paper_rev
    AND NOT EXISTS (SELECT 1 FROM occurrence_span os
                    WHERE os.span_id = s.span_id)
$$;

-- Q01 alias resolution as-of a time: returns the object as cited;
-- successors are a separate lineage query, never silently substituted.
CREATE OR REPLACE FUNCTION resolve_alias(p_namespace text, p_alias text,
                                         p_as_of timestamptz)
RETURNS TABLE (target_kind text, target_id text) LANGUAGE sql STABLE AS $$
  SELECT target_kind, target_id FROM alias
  WHERE namespace = p_namespace AND alias_text = p_alias
    AND valid_from <= p_as_of
    AND (valid_to IS NULL OR p_as_of < valid_to)
$$;

-- Q07 external obligations remaining on accepted routes for a target.
CREATE OR REPLACE FUNCTION external_obligations(p_claim_rev text,
                                                p_release text, p_policy text)
RETURNS TABLE (route_id text, ordinal integer, obligation_kind text,
               claim_id text, claim_rev_id text)
LANGUAGE sql STABLE AS $$
  SELECT r.route_id, ob.ordinal, ob.obligation_kind,
         ob.claim_id, ob.claim_rev_id
  FROM support_route r
  JOIN route_obligation ob ON ob.route_id = r.route_id
  WHERE r.claim_rev_id = p_claim_rev AND r.release_id = p_release
    AND r.policy_id = p_policy AND r.status = 'accepted'
    AND ob.discharged_by_binder IS NULL
$$;

-- Q06 inferences with no premise rows and no zero-premise authority
-- recorded (rule_id convention 'axiom:*'/'authority:*' must be
-- replaced by the real rule registry at M0; flagged, not assumed).
CREATE OR REPLACE VIEW inferences_missing_slots AS
SELECT i.inference_rev_id, i.rule_id
FROM inference i
WHERE NOT EXISTS (SELECT 1 FROM premise_use p
                  WHERE p.inference_rev_id = i.inference_rev_id)
  AND i.rule_id NOT LIKE 'authority:%';

-- Q10 routes surviving retraction of a claim revision: accepted
-- routes for the target with no obligation/premise on the retracted
-- revision. (Premise-level check joins premise_use via inference.)
CREATE OR REPLACE FUNCTION routes_surviving_retraction(
    p_target_rev text, p_retracted_rev text, p_release text)
RETURNS SETOF support_route LANGUAGE sql STABLE AS $$
  SELECT r.* FROM support_route r
  WHERE r.claim_rev_id = p_target_rev AND r.release_id = p_release
    AND r.status = 'accepted'
    AND NOT EXISTS (SELECT 1 FROM route_obligation ob
                    WHERE ob.route_id = r.route_id
                      AND ob.claim_rev_id = p_retracted_rev)
    AND NOT EXISTS (SELECT 1 FROM premise_use p
                    WHERE p.inference_rev_id = r.inference_rev_id
                      AND p.premise_rev_id = p_retracted_rev)
$$;
