# M1 §3 — Keys, dependencies, constraints, enforcement layers

Candidate relations are those of `sql/001_candidate_additive.sql`
(schema `m1_candidate`). Opaque IDs throughout; human aliases
(ANA/DER/OWE and successors) live only in `alias`, allocated per
namespace by a single allocator, never recycled, never parsed for
type/truth/version. Provisional proposal keys are collision-resistant
(UUID) and carry provenance; acceptance assigns/retains the stable ID
in a serialized step (§8 concurrent-work rule).

## Candidate keys and FDs

Notation: `X → Y` functional dependency; CK = candidate key.

| Relation | CK(s) | FDs / notes |
|---|---|---|
| `program(program_id, …)` | `program_id` | `program_id → all` |
| `paper(paper_id, …)` | `paper_id` | `paper_id → all` |
| `program_paper_membership(program_id, paper_id, role, valid_from, valid_to, provenance)` | `(program_id, paper_id, role, valid_from)` | CK → `valid_to, provenance`. Temporal non-overlap per (program, paper, role) is *not* an FD — exclusion constraint / validation (below). |
| `alias(namespace, alias_text, valid_from, valid_to, target_kind, target_id)` | `(namespace, alias_text, valid_from)` | CK → rest. At most one current target per (namespace, alias_text): partial unique index `WHERE valid_to IS NULL`. No FD `alias_text → target` across time — that is the Q01 collapse. |
| `manuscript_revision(paper_rev_id, paper_id, repo, commit_sha, blob_digest)` | `paper_rev_id`; `(paper_id, commit_sha, blob_digest)` | Both CKs → rest. Same commit+blob re-registered is the same revision (idempotent import, Q15). |
| `source_span(span_id, paper_rev_id, heading_path, byte_start, byte_end, line_start, line_end, span_digest)` | `span_id`; `(paper_rev_id, byte_start, byte_end)` | CK → rest. Deliberately **no** key on `span_digest`: repeated text must not collapse (§3.2). `byte_start < byte_end`, line order checked. |
| `occurrence(occurrence_id, paper_rev_id, role)` | `occurrence_id` | `occurrence_id → paper_rev_id, role` |
| `occurrence_span(occurrence_id, ordinal, span_id)` | `(occurrence_id, ordinal)`; `(occurrence_id, span_id)` | All-key relation; MVD `occurrence_id ↠ span_id` is the point (noncontiguous sources). |
| `asserted_unit(unit_id, occurrence_id, clause_ordinal, required, unit_kind, required_scope)` | `unit_id`; `(occurrence_id, clause_ordinal)` | CKs → rest. |
| `claim(claim_id, claim_kind, …)` | `claim_id` | `claim_id → claim_kind` (kind is of the claim; scope/features per revision/evidence, §4) |
| `claim_revision(claim_rev_id, claim_id, statement_digest, context_id, change_kind, supersedes_rev_id)` | `claim_rev_id`; `(claim_id, claim_rev_id)` (composite-FK target) | `claim_rev_id → all`. **No** FD `(claim_id, statement_digest) → claim_rev_id`: same text, different context = different revision (§3.4/3.6). |
| `context(context_id, theory, logic, equality, …)` | `context_id` | `context_id → all` |
| `context_binder(context_id, binder_id, sort_term_rev_id, introducing_occurrence_id, scope_note)` | `(context_id, binder_id)` | CK → rest. Binder identity is the key, never its printed text (Q07). |
| `context_assumption(context_id, claim_id, claim_rev_id)` | whole tuple | All-key; composite FK to `claim_revision(claim_id, claim_rev_id)`. |
| `term_revision(term_rev_id, term_id, context_id, elaborated_expr, expr_digest)` | `term_rev_id`; `(term_id, term_rev_id)` | `term_rev_id → all` |
| `candidate_link(unit_id, claim_id, claim_rev_id, method, provenance)` | `(unit_id, claim_id, claim_rev_id, method)` | CK → provenance. No path from candidate to registration except a review decision. |
| `registration_alternative(alternative_id, unit_id, review_status, reviewer, reviewed_at, policy_id)` | `alternative_id`; `(alternative_id, unit_id)` | `alternative_id → all` |
| `alternative_target(alternative_id, unit_id, ordinal, claim_id, claim_rev_id, fidelity, direction)` | `(alternative_id, ordinal)` | CK → rest. Same (claim, revision) may appear at two ordinals (multiple target uses) — hence ordinal in the key, target not unique. Composite FKs `(alternative_id, unit_id) → registration_alternative` (ownership: target's unit = alternative's unit, unrepresentable otherwise) and `(claim_id, claim_rev_id) → claim_revision`. `fidelity`/`direction` CHECK vocabularies. |
| `fidelity_admissibility_policy(fidelity, direction, required_scope, rationale)` | `(fidelity, direction, required_scope)` | 14 seeded admissible triples; absence = inadmissible (fail-closed). Candidate schema is 35 tables (`m1_candidate`). |
| `release(release_id, git_commit, policy_id, projector_version, schema_rev)` | `release_id` | `release_id → all`. **No** FD `git_commit → release_id` (same commit, new policy = new release). |
| `release_claim(release_id, claim_id, claim_rev_id)` | `(release_id, claim_id)`; `(release_id, claim_rev_id)` | CK → rest. First CK is the anti-silent-incompatibility rule (§3.9); composite FK prevents pairing a claim ID with another claim's revision. |
| `release_component(release_id, component_kind, component_id, component_rev)` | `(release_id, component_kind, component_id)` | CK → `component_rev` |
| `lineage_event(event_id, kind, rationale)` / `lineage_input(event_id, claim_id, claim_rev_id)` / `lineage_output(…)` | `event_id`; whole tuples | Split/merge are MVD-shaped facts; decomposing inputs/outputs out of the event row is what keeps them lossless. |
| `inference(inference_rev_id, inference_id, conclusion_claim_id, conclusion_rev_id, rule_id, context_id, rank)` | `inference_rev_id`; `(inference_id, inference_rev_id)` | `inference_rev_id → all`. `rank` is route-local well-foundedness witness, not a global order on claims. |
| `premise_use(inference_rev_id, slot, premise_claim_id, premise_rev_id, substitution_digest, binder_ref)` | `(inference_rev_id, slot)` | CK → rest. Repeated lemma = distinct slots/substitutions (Q06). |
| `artifact(artifact_id, digest, custody, locator, …)` | `artifact_id` | `artifact_id → all`. **No** key on digest+locator: mirror-only vs current custody of identical bytes must stay distinct (Q09). |
| `evidence_run(run_id, claim_id, claim_rev_id, method, scope, status, artifact_id, policy_id, …)` | `run_id` | `run_id → all`; composite FK to target revision. |
| `review_decision(decision_id, subject_kind, subject_id, decision, reviewer, policy_id, supersedes_decision_id)` | `decision_id` | `decision_id → all`. Supersession chain, never in-place edit; fabricated/stale approval is detectable only if issuer+policy+supersession are stored (Q09). |
| `support_route(route_id, claim_id, claim_rev_id, release_id, policy_id, witness_kind, inference_rev_id, evidence_run_id, status)` | `route_id` | `route_id → all`. One row per complete witness route (§4); routes are never merged. |
| `route_obligation(route_id, ordinal, obligation_kind, claim_id, claim_rev_id, discharged_by_binder)` | `(route_id, ordinal)` | CK → rest. External vs discharged is per-obligation (Q07). |

## Normal-form assessment

- Every relation above is in BCNF w.r.t. the stated FDs: each
  nontrivial determinant is a CK. The two deliberate all-key /
  MVD relations (`occurrence_span`, `context_assumption`,
  `lineage_input/output`, `program_paper_membership` modulo validity)
  are in 4NF w.r.t. their MVDs because each MVD is split into its
  own relation rather than packed as a repeating group.
- Deviations, justified:
  1. `source_span.heading_path` (array) and
     `term_revision.elaborated_expr` (JSONB/text): not 1NF if read
     as attributes, retained because (a) heading path is queried as
     a whole for navigation and its components have no independent
     identity in the pilot, (b) the elaborated expression is exactly
     "details SQL cannot express" (§3.6) — decomposing it into SQL
     rows would fabricate a second, weaker type theory. Both are
     payload, never join keys. If heading-component queries become
     load-bearing, split `span_heading(span_id, depth, heading_text)`
     losslessly (join on `span_id`, key `(span_id, depth)`).
  2. Temporal validity (`valid_from/valid_to`) instead of finer
     bitemporal decomposition: pilot queries need as-of-release and
     current resolution, not transaction-time audit of the registry
     itself; release pinning (§3.9) carries reproducibility. Finer
     decomposition buys audit of *registry edits*, at the cost of
     every query becoming bitemporal — defer until Q15 evidence
     demands it; the CKs above already include `valid_from`, so the
     refinement is additive.
  3. `inference.rank` denormalizes a route property onto the step:
     acceptable because rank is asserted by the route-selection
     validation and rechecked, not derived by SQL; storing it makes
     cycle rejection a local check.

## Lossless decomposition / dependency preservation

- The decomposition from a hypothetical wide "claim row" (claim +
  revision + context + evidence + release status) into the relations
  above is lossless: each split is on a CK of one side
  (`claim_id`, `claim_rev_id`, `context_id`, `release_id`), so the
  natural join reconstructs exactly the wide rows that satisfy the
  FDs, and no spurious tuples arise (standard chase: every FD is
  embedded in one relation).
- Dependency preservation: every FD listed is checkable within a
  single relation (no FD requires a join), except the three
  cross-relation invariants, which are therefore assigned explicit
  enforcement below rather than pretended to be FDs:
  (i) accepted alternative nonempty; (ii) temporal non-overlap of
  membership/alias validity; (iii) rank decrease along selected
  support; (iv) alias acyclicity; (v) binder discharge validity.
- Update rules: revisions, evidence runs, review decisions, lineage
  events, releases are insert-only. Corrections are new rows linked
  by supersession. The only mutable facts are validity end-dates
  (closing an interval) and candidate-link withdrawal — both
  themselves recorded with provenance. Deletion is tombstone +
  custody change, never row removal (Q09: earlier receipts survive
  current replay failure).

## Enforcement-layer matrix

| Invariant | SQL | Projection validation | Formal checker | Editorial review |
|---|---|---|---|---|
| CKs, composite (claim, revision) FKs, one-revision-per-claim-per-release, byte/line order, ordinal uniqueness | ● enforced | | | |
| Accepted alternative nonempty | ◐ deferred constraint triggers on **both** `registration_alternative` and `alternative_target` (INSERT/UPDATE/DELETE, at commit) in candidate DDL | ● rechecked | | |
| Temporal non-overlap (membership, alias) | ◐ partial unique index (current row only); full exclusion needs `btree_gist` — not assumed | ● | | |
| Alias acyclicity; split ≠ equivalence | | ● | | ● rationale |
| Rank decrease / no self-support cycle on selected route | ◐ local check if ranks stored on both ends | ● route assembly | ● induction justification | |
| Capture-avoiding substitution, discharge scope, context-map typing | | records result | ● Lean/checker | |
| Binding fidelity (exact vs specialization vs finite instance…) | stores label + CHECK vocabularies; `fidelity_admissible(fidelity, direction, required_scope)` policy predicate (14 rows, absence inadmissible) | ● antijoin requires admissibility for unit's `required_scope` | ◐ entailment where formal | ● correspondence judgment |
| Evidence status under policy π; axiom/trust footprint | stores run + policy | ● policy evaluation | ● footprint extraction | ● novelty/priority |
| Span coverage completeness (unextracted passages) | ◐ coverage view | ● segmentation manifest diff | | ● exclusion sampling |
| Review authenticity (issuer, stale signature) | stores decision chain | ● signature/policy check | | ● |

● primary, ◐ partial. Anything in the validation/checker/review
columns must not be reported as SQL-enforced, and no layer's output
promotes a record's status beyond what that layer actually checked.
