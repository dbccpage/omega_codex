# M1 §3 — Relational contract: distinctions, collapsing states, wrong queries

Rule (prompt §3): a distinction is admitted only if two states
collapse without it and a §9 query then answers incorrectly.
"Collapse" = the schema without the distinction maps both states to
the same stored facts. Queries cite §9 IDs.

## 1. Program / paper / membership (Q01, Q12)

- State A: paper P is a member of program X only, role `primary`,
  from release r1. State B: P is additionally a member of program Y,
  role `shared`, and was formerly housed under code `ANA-666-…`
  before the physical directory became `ANA-000-ONE-ALEPH`.
- Without many-to-many, role- and validity-bearing membership (i.e.
  with `paper.program_id` or directory-parent-as-membership), A and B
  collapse to "P under X". Q01 (resolve historical alias / multiple
  memberships) and Q12 (shared across programs vs similarly phrased)
  answer "not shared", and the historical identity
  `ANA-666-ONE-AND-ALEPH` is silently equated with the current
  directory — exactly the equivalence §3 forbids inferring.
- Contract: `program`, `paper` have stable opaque IDs;
  `program_paper_membership(program_id, paper_id, role, valid_from,
  valid_to)` is a relation, not an attribute. Directory parent is an
  *observed association* recorded with provenance, never proof of
  exclusive membership. Former paths/codes live in `alias` (§7).

## 2. Manuscript revision / source span (Q02, Q09, Q14, Q16)

- State A: sentence S occurs at bytes 100–140 under heading H1 in
  commit c1. State B: the identical sentence S also occurs at bytes
  900–940 under heading H2 (repeated text / duplicate heading), and
  in commit c2 only the second occurrence is edited.
- With span identity = content digest alone, A and B collapse to one
  span. Q02 (which spans remain unreviewed) undercounts by one;
  Q09/Q14 cannot say which occurrence changed hash under rewrite vs
  stayed identical under move; re-anchoring across revisions picks
  an arbitrary occurrence.
- Contract: `manuscript_revision(paper_id, paper_rev_id, repo,
  commit_sha, blob_digest)`; `source_span(span_id, paper_rev_id,
  heading_path, byte_start, byte_end, line_start, line_end,
  span_digest)`. Occurrence identity is (revision, byte range);
  digest is a check, not the key. Noncontiguous sources:
  `occurrence_span(occurrence_id, ordinal, span_id)`. Re-anchoring is
  an explicit reviewed relation between spans of two revisions,
  never digest equality alone.

## 3. Occurrence / assertion unit (Q02, Q03)

- State A: one paragraph asserts clauses U1 ∧ U2 jointly under a
  shared hypothesis. State B: the same paragraph asserts only U1;
  U2's text is a cited restatement. (Variant: U1 mapped, U2 not.)
- With one row per paragraph/occurrence, A and B collapse. Q03
  (required units lacking registration) returns ∅ for A when only U1
  is mapped — the missing clause is invisible; conversely B is
  charged with a missing U2 it never asserted.
- Contract: `occurrence` (passage, with role: asserts / restates /
  cites / refutes / illustrates / historical / non-claim) is distinct
  from `asserted_unit(unit_id, occurrence_id, clause_ordinal,
  required, …)`, one row per independently testable clause, parent
  bundle and shared hypotheses preserved on the occurrence.
  Reference resolution is a separate relation from assertion.
  Acceptance fixtures: three unmapped units → three witnesses;
  two-clause paragraph, one mapped → exactly one missing clause
  (checked in `tests/check_m1_finite.py`).

## 4. Claim / mathematical revision (Q04, Q05, Q08)

- State A: claim C, revision r1, statement P in context Γ1; a new
  evidence run succeeds. State B: claim C, revision r2, statement P
  in context Γ2 where a definition version changed but prose did not.
- With one mutable row per claim (or revision minted per evidence
  run/publication), A manufactures a spurious revision and B is
  indistinguishable from A. Q04 (changed definition, unchanged
  prose) misses B; Q05 (reconstruct historical statement) returns
  current text for both; Q08 binds evidence for r1 to r2.
- Contract: `claim(claim_id)` stable, existing IDs retained where
  sound; `claim_revision(claim_id, claim_rev_id, statement_digest,
  context_id, change_kind ∈ {editorial, mathematical}, …)`
  immutable. Evidence runs and publications are events referencing a
  revision; they never mint one. Review events are separate (§8).

## 5. Binding / registration; candidate vs accepted; joint vs alternative (Q03, Q12)

- State A: unit U is registered by a reviewed alternative requiring
  targets {T1, T2} jointly; release s contains T1 only.
  State B: U has two reviewed alternatives {T1} and {T2}; s contains
  T1 only. State C: U has only an unreviewed candidate link to T1,
  which is in s.
- With flat unit→claim edges, A, B, C collapse to "U linked to T1 ∈ s".
  Q03 answers "registered" for all three; correct answers: A missing
  (incomplete joint alternative), B registered, C missing (weak
  candidate). This is the AND/OR collapse of §3's categorical
  contract, at registration level.
- Contract: `candidate_link` (method, provenance, unreviewed) is
  disjoint from `registration_alternative(alternative_id, unit_id,
  review_status, reviewer, …)` + `alternative_target(alternative_id,
  unit_id, ordinal, claim_id, claim_rev_id, fidelity, direction)`.
  The redundant `unit_id` is bound by composite FK
  `(alternative_id, unit_id) → registration_alternative`, so a target
  naming another unit than its alternative's owner is
  unrepresentable. Semantics: OR across
  accepted alternatives, AND across targets within one. Accepted
  alternatives must be nonempty at commit (deferred constraint
  triggers on both `registration_alternative` and
  `alternative_target`, so deleting/moving the last target fails);
  targets bind (claim, revision) pairs only;
  release membership is a separate fact (§9). Ambiguity is preserved:
  disagreeing accepted alternatives are reported, not merged.

## 6. Context and terms (Q04, Q07, Q08)

- State A: Γ ⊢ P with binder x : ℕ, x in scope of hypothesis H1.
  State B: Γ′ ⊢ P, same printed text, x : ℤ (or x bound by a
  different introducing occurrence with narrower scope), definition
  of a term at a different version, different equality/logic.
- With context stored as prose (or omitted), A and B collapse.
  Q04 cannot detect the sort/definition change; Q07 discharges the
  wrong binder (§8); Q08 accepts a formal binding elaborated in Γ′
  as exact for Γ.
- Contract: `context(context_id, theory, logic, equality, universe
  policy, …)`, `context_binder(context_id, binder_id, sort,
  introducing_occurrence, scope)`, `context_assumption(context_id,
  claim_id, claim_rev_id)`, `term_revision(term_id, term_rev_id,
  context_id, elaborated_expr)`. Independently queried relationships
  (binder→sort, assumption→revision, term→definition version) are
  normalized relations; the elaborated expression is retained for
  what SQL cannot express. SQL records references; Lean (or the
  relevant checker) validates dependent substitution.

## 7. Lineage, equivalence, aliases (Q01, Q05)

- State A: claim C splits into C1, C2 (neither equivalent to C);
  alias `ANA-666-…` cited C before the split. State B: C is renamed
  (alias changes, claim identical), or C1, C2 merge into C′.
- With alias = identity, or split recorded as equivalence, A and B
  collapse. Q05 reconstructs the pre-split statement as C1 (wrong:
  the cited object was C); Q01 resolves the historical alias to the
  current directory identity and upgrades its status.
- Contract: `lineage_event(event_id, kind ∈ {split, merge,
  supersede, narrow, correct, retract, tombstone}, rationale)` with
  `lineage_input` / `lineage_output` relations (many-to-many).
  `alias(namespace, alias_text, target_kind, target_id, valid_from,
  valid_to)` is namespace-scoped with history; alias cycles are
  rejected by validation (Q05); retired numbers are never recycled;
  type/truth/version are never inferred from a prefix. The original
  cited object is preserved; resolution returns the object *as
  cited* plus, separately, its current successors.

## 8. Proofs, evidence, review; premise uses and binders (Q06, Q07, Q09, Q10)

- State A: inference I uses lemma L twice, slots 1–2, substitutions
  σ1 ≠ σ2; local hypotheses h1, h2 have identical text, different
  introducing occurrences; discharging h1 leaves h2 external.
  State B: I uses L once; one hypothesis h, discharged.
  State C: flat edges {A→C, B→C} meaning ({A,B} ⇒ C);
  State D: same flat edges meaning (A ⇒ C) ∨ (B ⇒ C).
- With set-keyed premise edges, A collapses to B (repeated
  application lost — the §2 `inference_steps` risk); with
  text-keyed hypotheses, Q07 reports no external assumption after
  discharging "the" hypothesis; C collapses to D, so Q10 (retract B)
  wrongly kills (or wrongly saves) C. A groundless cycle A⇒B⇒A also
  collapses with a valid reciprocal citation if relation kinds are
  not distinguished.
- Contract: `inference(inference_id, inference_rev_id, conclusion
  (claim_id, claim_rev_id), rule_id, context_id, rank)`;
  `premise_use(inference_rev_id, slot, premise (claim_id,
  claim_rev_id), substitution_digest, binder_ref)` — key is
  (step revision, slot). Relation kinds are typed (citation,
  definition, analogy, observation, counterexample, obligation,
  transport, statement-change) each with direction and composition
  rule; only typed support edges enter support evaluation.
  Zero-premise rules carry explicit authority. Selected support
  witnesses carry a well-founded `rank` (premise rank < conclusion
  rank on the selected route) rejecting self-supporting cycles while
  reciprocal citations remain legal; induction/mutual recursion needs
  its own checked justification, recorded as such. Evidence runs,
  artifacts, review decisions, policy versions, issuers, revocations
  are separate relations (§4 doc); none mutates the statement.

## 9. Release (Q03, Q14, Q15)

- State A: release s1 = {C@r1, D@r1} under policy π1, projector v1.
  State B: same Git commit re-evaluated under policy π2 / checker v2,
  selecting C@r2. State C: a release silently selecting C@r1 for one
  consumer and C@r2 under the same alias for another.
- With release = Git commit (or alias → latest), A and B collapse and
  C is undetectable. Q14 cannot distinguish migrated-baseline from
  strict gates or same-commit re-evaluation; Q03's answer depends on
  which revision the alias happened to resolve to; Q15 mixed-release
  reads pass as consistent.
- Contract: `release(release_id, git_commit, policy_id,
  projector_version, schema_rev, …)`,
  `release_claim(release_id, claim_id, claim_rev_id)` with key
  (release_id, claim_id) — at most one revision per claim per
  release — and `release_component(release_id, component_kind,
  component_id, component_rev)` pinning every required component.
  Git ancestry, publication order, and domain validity intervals are
  three separate orders, never conflated. "Known then" (release as
  published) and "accepted now" (current policy evaluation) are two
  queries, not one mutable status.

## Registration antijoin (normative)

Simple case (§3 verbatim semantics): required units of paper
revision p antijoined against accepted exact links whose
(claim, revision) is in release s, on the **unit key**, preserving
occurrence, clause, span. Composite case: a unit is registered iff
∃ accepted alternative of the unit that is nonempty and **all** its
targets are in s at the bound revisions **and** every target is
fidelity-admissible for the unit's `required_scope`
(`fidelity_admissible(fidelity, direction, required_scope)` over
`fidelity_admissibility_policy`, 14 seeded rows, absence =
inadmissible fail-closed; `required_scope` lives on `asserted_unit`,
default `exact`, so an alternative cannot downgrade its own demand).
Incomplete alternatives, stale revisions, weak candidates, and
inadmissible fidelities (e.g. specialization/finite-instance target
for an exact-scope unit, countermodel, direction mismatch) do not
register. Duplicate
joins must not duplicate witnesses (set semantics on unit_id).
Executable forms: `sql/002_queries.sql`
(`missing_units_simple`, `missing_units_composite`); finite checks:
`tests/check_m1_finite.py`. Unextracted passages are *not* caught by
either antijoin — they need the separate span-coverage check
(`uncovered_spans`, Q02).
