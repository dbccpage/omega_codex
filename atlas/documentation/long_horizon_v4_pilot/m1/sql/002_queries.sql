-- M1 candidate queries (PostgreSQL). Unexecuted; see 001 header.
-- Each query names its §9 ID and failing witness.
-- Repair (PR1590 P0/P1): missing_units_composite judges every target
-- through fidelity_admissible(fidelity, direction, required_scope);
-- routes_surviving_retraction is a cycle-safe transitive closure
-- over premise/obligation dependency edges, not a direct-only check.

SET search_path = m1_candidate, public;

-- Q03 simple antijoin (§3 verbatim semantics). accepted_exact_link is
-- the single-target accepted alternative, fidelity = 'exact' with a
-- direction/scope the policy admits (exact + unit_implies_target is
-- a contradiction, not an exact link).
CREATE OR REPLACE VIEW accepted_exact_link AS
SELECT a.unit_id, t.claim_id, t.claim_rev_id
FROM registration_alternative a
JOIN asserted_unit u ON u.unit_id = a.unit_id
JOIN alternative_target t
  ON t.alternative_id = a.alternative_id AND t.unit_id = a.unit_id
WHERE a.review_status = 'accepted' AND t.fidelity = 'exact'
  AND fidelity_admissible(t.fidelity, t.direction, u.required_scope)
  AND NOT EXISTS (SELECT 1 FROM alternative_target t2
                  WHERE t2.alternative_id = a.alternative_id
                    AND t2.ordinal <> t.ordinal);

CREATE OR REPLACE FUNCTION missing_units_simple(p_paper_rev text, p_release text)
RETURNS TABLE (occurrence_id text, unit_id text, span_anchor text)
LANGUAGE sql STABLE
SET search_path = m1_candidate, public AS $$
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
-- whose ALL targets are in the release at the bound revisions AND
-- every target is fidelity-admissible for the unit's required_scope
-- (exact/stronger register an exact-scope unit; a specialization or
-- finite_instance target does not, unless the unit's required_scope
-- is that weaker scope). Incomplete alternatives, stale revisions,
-- inadmissible fidelities, weak candidates (they are in
-- candidate_link, never here) do not register. Antijoin on unit
-- key: one witness row per missing unit regardless of join fan-out.
CREATE OR REPLACE FUNCTION missing_units_composite(p_paper_rev text, p_release text)
RETURNS TABLE (occurrence_id text, unit_id text, clause_ordinal integer)
LANGUAGE sql STABLE
SET search_path = m1_candidate, public AS $$
  SELECT u.occurrence_id, u.unit_id, u.clause_ordinal
  FROM asserted_unit u
  JOIN occurrence o ON o.occurrence_id = u.occurrence_id
  WHERE o.paper_rev_id = p_paper_rev AND u.required
    AND NOT EXISTS (
      SELECT 1
      FROM registration_alternative a
      WHERE a.unit_id = u.unit_id AND a.review_status = 'accepted'
        AND EXISTS (SELECT 1 FROM alternative_target t
                    WHERE t.alternative_id = a.alternative_id
                      AND t.unit_id = a.unit_id)
        AND NOT EXISTS (
          SELECT 1 FROM alternative_target t
          WHERE t.alternative_id = a.alternative_id
            AND t.unit_id = a.unit_id
            AND (NOT fidelity_admissible(t.fidelity, t.direction,
                                         u.required_scope)
                 OR NOT EXISTS (
                   SELECT 1 FROM release_claim m
                   WHERE m.release_id = p_release
                     AND m.claim_id = t.claim_id
                     AND m.claim_rev_id = t.claim_rev_id))))
$$;

-- Q02 span coverage: spans of a revision attached to no occurrence.
-- (Byte-interval completeness vs the segmentation manifest is a
-- projection-validation diff; this catches extracted-but-unattached.)
CREATE OR REPLACE FUNCTION unattached_spans(p_paper_rev text)
RETURNS SETOF source_span LANGUAGE sql STABLE
SET search_path = m1_candidate, public AS $$
  SELECT s.* FROM source_span s
  WHERE s.paper_rev_id = p_paper_rev
    AND NOT EXISTS (SELECT 1 FROM occurrence_span os
                    WHERE os.span_id = s.span_id)
$$;

-- Q01 alias resolution as-of a time: returns the object as cited;
-- successors are a separate lineage query, never silently substituted.
CREATE OR REPLACE FUNCTION resolve_alias(p_namespace text, p_alias text,
                                         p_as_of timestamptz)
RETURNS TABLE (target_kind text, target_id text) LANGUAGE sql STABLE
SET search_path = m1_candidate, public AS $$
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
LANGUAGE sql STABLE
SET search_path = m1_candidate, public AS $$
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

-- Q10 dependency edges between claim revisions. from_rev depends on
-- to_rev when: an inference concluding from_rev uses to_rev as a
-- premise (release-independent), or an accepted route for from_rev
-- in a release carries to_rev as an obligation, or that route's own
-- inference uses to_rev as a premise (covers a route whose inference
-- conclusion revision differs from the route's claim revision: the
-- row is inconsistent, but its premises are still its dependencies,
-- never silently dropped). Obligations count whether or not a
-- binder discharges them: conservative, as in the direct-only
-- predecessor; loosening that is a policy decision, not a repair.
CREATE OR REPLACE VIEW claim_dependency_edge AS
SELECT i.conclusion_rev_id AS from_rev_id,
       p.premise_rev_id    AS to_rev_id,
       NULL::text          AS release_id,
       'premise'::text     AS edge_kind
FROM inference i
JOIN premise_use p ON p.inference_rev_id = i.inference_rev_id
UNION ALL
SELECT r.claim_rev_id, ob.claim_rev_id, r.release_id, 'obligation'
FROM support_route r
JOIN route_obligation ob ON ob.route_id = r.route_id
WHERE r.status = 'accepted' AND ob.claim_rev_id IS NOT NULL
UNION ALL
SELECT r.claim_rev_id, p.premise_rev_id, r.release_id, 'route_premise'
FROM support_route r
JOIN premise_use p ON p.inference_rev_id = r.inference_rev_id
WHERE r.status = 'accepted';

-- Q10 routes surviving retraction of a claim revision: accepted
-- routes for the target (in the release) from whose own premises and
-- obligations the retracted revision is NOT reachable in the
-- transitive closure of claim_dependency_edge -- premise chain
-- premise_use -> inference
-- conclusion -> premise_use ..., with route obligations entering at
-- every level, not only the route's own. A direct-only check
-- false-survives A <- B <- retracted; this does not. The recursive
-- UNION (not UNION ALL) deduplicates (route_id, claim_rev_id), so
-- dependency cycles terminate.
-- Candidate routes stay distinct (OR across routes: a clean route
-- survives even if a sibling route depends on the retracted
-- revision): the seed is each candidate's OWN direct premises and
-- obligations, never the union of edges from its claim revision.
-- Fence (conservative union below the candidate): the schema does
-- not record which sub-route/inference a premise_use selects for its
-- premise, so below the seed the closure unions every inference
-- concluding a reached revision and every accepted route for it in
-- the release. A route reachable to the retracted revision only
-- through an alternative sub-support that also has a clean support
-- is reported non-surviving. That is a false kill, never a false
-- survivor; recording the selected sub-support per premise_use is
-- the schema change that would refine it, and is not smuggled into
-- this repair.
CREATE OR REPLACE FUNCTION routes_surviving_retraction(
    p_target_rev text, p_retracted_rev text, p_release text)
RETURNS SETOF support_route LANGUAGE sql STABLE
SET search_path = m1_candidate, public AS $$
  WITH RECURSIVE candidate AS (
    SELECT r.* FROM support_route r
    WHERE r.claim_rev_id = p_target_rev AND r.release_id = p_release
      AND r.status = 'accepted'
      AND r.claim_rev_id <> p_retracted_rev
  ),
  reached(route_id, claim_rev_id) AS (
    SELECT seed.route_id, seed.claim_rev_id FROM (
      SELECT c.route_id, p.premise_rev_id AS claim_rev_id
      FROM candidate c
      JOIN premise_use p ON p.inference_rev_id = c.inference_rev_id
      UNION
      SELECT c.route_id, ob.claim_rev_id
      FROM candidate c
      JOIN route_obligation ob ON ob.route_id = c.route_id
      WHERE ob.claim_rev_id IS NOT NULL
    ) seed
    UNION
    SELECT r.route_id, e.to_rev_id
    FROM reached r
    JOIN claim_dependency_edge e ON e.from_rev_id = r.claim_rev_id
    WHERE e.release_id IS NULL OR e.release_id = p_release
  )
  SELECT c.* FROM candidate c
  WHERE NOT EXISTS (SELECT 1 FROM reached r
                    WHERE r.route_id = c.route_id
                      AND r.claim_rev_id = p_retracted_rev)
$$;
