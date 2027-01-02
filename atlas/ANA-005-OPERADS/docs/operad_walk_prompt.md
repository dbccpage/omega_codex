# Operad Walk — a reusable 25-question research prompt

**How to use this prompt (manual path is primary).** Paste the *Standing
context* block plus one basin at a time into a fresh chat with a strong
model (Jeremy's practice: DeepSeek via OpenRouter, or by hand), pair by
pair, in order. After each pair, fill in that pair's *Record* block
(evidence, result, remaining uncertainty) before moving on — the next
basin's transition test reads it. The scripted alternative is Omega Engine
Nano; see [nano_walk_plan.md](nano_walk_plan.md) for the Nano plan table,
the loader generalization it requires, and the authorized-run package.
**No paid run was executed or authorized by the commission that authored
this prompt.** Run parameters Jeremy set for a future run are recorded in
the decision log at the end.

**Provenance of the questions — read this first.** No list of 25 questions
was supplied with the commission, and three independent searches found
none in the destination docs, the 13 source trees, or the ANA-005
paper/ledger. Per Jeremy's direction (2027-01-01 18:22 EST — "I guess I
wouldn't choose a particular 25… give you the lean file for the symbol
game and the omega engine and just imagine how would multi categories
and colored operads be useful in a system like this… advance to like
super sophisticated beyond higher category theory operads"), **all 25
questions were constructed by Arlo** from three Lean files Jeremy
uploaded that day:

- `SymbolGame-c1adac1f.lean` — namespace `SymbolGame`: 38-glyph wire,
  `DemandRewrite.compose`, `mismatched_middle_obstructs_composition`,
  `LiftForget` (`old_image_law`, `lift_injective`), `UnaryTerm.canonical`,
  `Fork`/`ForkStep`, projection obstruction (`Obstructs`, `FiberConstant`,
  `decoder_unique`, `collision_prevents_verified_replay`).
- `OmegaEngine-736f93fc.lean` — namespace `OmegaEngine`: `V3`/`E3`,
  `d0`/`curl` (`curl_d0`, `exact_iff_curl_zero`,
  `min_residual_eq_abs_curl`), `Terms`/`Candidate`/`forge`/`sieve`/
  `Verdict`, `Receipt` (Prop), `replay_iff_receipt`,
  `channel_independent_replay`, `TraceEvent`/`observeReplay`;
  `OmegaEngine.PFP` stage specs and routing; `OmegaEngineV0`
  PromptGeometry.
- `Rewriting.lean` — namespace `PFP.Rewriting`: `Letter`/`Input`/
  `inscription`, `Same`/`forcedLift`/`replayNecessary`, `SemiThue`/
  `AtRule`, `Dialect`/`Role`/`Span`/`Entry` (book/decode `lossless`),
  `Codec.noCollision`, `Path`/`Join`/`newman`, `Section`
  (`cancel`/`descend`/`composite`).

…plus the consolidated corpus in this folder
(`operad_consolidation_synthesis.md`, `operad_system_specification.md`,
`operads_master_dictionary.md`, `omega_operads_contracts.py`).

**Speculation boundary.** Basins 1–9 are grounded in declarations and
records cited per question. **Basin 10 is the transition**: questions
there still cite corpus objects but begin composing them in ways the
corpus does not. **Basins 11–12 are speculative design exploration**
(Jeremy's "super sophisticated beyond higher category theory operads —
only here, special today, at Omega Codex"). Nothing concluded in Basins
11–12 may be cited as a corpus finding; the revised specification at the
end keeps the two classes in separate columns.

## Standing context (paste with every basin)

> We are designing one operad system for three projects — Omega Engine,
> Woland, Symbol Game — on a shared core: a coloured, planar
> (non-symmetric) multicategory with partial typed substitution,
> five-field port identity (colour, schema ref, schema digest, validator
> ref, validator digest), typed refusals as values, candidates always
> Unadmitted with AuthorityEffect: None, and receipt-bound replay.
> Evidence classes are kernel-checked / executable-check / observed /
> supplied, and never promote into each other. Composition is slot
> substitution `B ∘ᵢ A`, admissible iff A's output port agrees with B's
> slot-i port on all five fields. Associativity of substitution on the
> live corpus is OPEN (the composition matrix is empty; the prior
> witness's operation was deleted). Answer each question from the cited
> declarations and records where they exist; where they do not, say so
> and mark the answer PROPOSAL. Prefer a counterexample to an agreement.

## Rules of the walk

1. Questions run as **12 consecutive pairs (Q1–Q24) in 12 basins**, then
   **Q25**, the cross-basin synthesis test.
2. In each pair, the **first question develops** a candidate structure,
   rule, or explanation; the **second probes it** — counterexample,
   changed assumption, or a different project's context. Where a
   question's natural role is the opposite of its position, the mismatch
   is stated in the basin header (two basins have this; see Basins 5
   and 9).
3. **Define the basin and its boundary before entering it.** A basin is
   a family of questions sharing an object of study and a way to test
   claims. What is outside the boundary is not answered there.
4. At each **transition**, carry forward only supported findings and
   explicitly test whether they apply in the next basin. Maintain the
   running ledger: rules that **survive**, rules that become
   **conditional**, rules that **fail**.
5. For each question record: **evidence** (citation), **result**,
   **remaining uncertainty**. A pair's record states how the pair
   changes the proposed system, or why it leaves the design as it
   stands.
6. The walk ends with a **revised system specification** and a
   **decision log**, and a **recheck of the three worked workflows**
   (Omega Engine exactness composition; Woland claim-hygiene audit;
   Symbol Game demand-rewrite over the wire — all in
   `operad_system_specification.md`) against the revised system.

---

## Basin 1 — Colours from the wire

*Object of study:* what a colour is in this system. *Test:* a proposed
colour must name its carrier set in one of the three Lean files or the
signature registry, and a substitution that would break if the colour
were merged with a neighbour. *Boundary:* no composition laws here;
colours only.

**Q1 (develop).** The Symbol Game wire has exactly 38 glyphs
(`glyph_universe_count`, `glyphUniverse.Nodup`, `parse_render`). Should
`Glyph` be a colour of the shared operad, with `Inscription = List Glyph`
a derived (list) colour — or is the wire a *presentation* of colours
whose real sorts are Demand/Report/Result? Develop a colour assignment
for the Symbol Game layer that uses both observations.
**Q2 (probe).** Omega Engine's sorts are `V3` and `E3` — vertices and
edges of a 3-vertex complex, with `d0 : (V3 → Int) → (E3 → Int)`. Try to
merge the two colour systems: exhibit one substitution that is legal if
`Glyph` and `E3` are both "just colours" but must be refused, or prove
the merge is safe. What does the failed (or successful) merge show about
whether colours carry geometry, not just names?

*Record (fill in when run):* Evidence: … Result: … Uncertainty: …
Pair effect on the design: …

## Basin 2 — Operations and arity

*Object:* the operation record. *Test:* every field of the record must
be exercised by one cited operation and refused-absent by another.
*Boundary:* no composition yet — single operations only.

**Q3 (develop).** `forge : Terms → List Potential → List Candidate` is
n-ary in its second argument and list-valued; `sieve : Terms → Candidate
→ Verdict` is a guarded binary operation; `DemandRewrite.compose` is
binary with a type-level guard. Develop the single operation schema
(five-field ports, guard, effects, obligations, evidence requirement)
that expresses all three without special cases.
**Q4 (probe).** The registry contains a nullary operation
(`meta-operad-verifier`, `[] → Audit`) and an arity-5 operation
(`omega-old-man-red-team`). Does the schema from Q3 admit both without
vacuity — in particular, what is a guard on a nullary operation, and
what does the slot-shift law (`k−1` for nullary children) do to the
arity-5 operation's port bookkeeping? If the schema needs an exception,
the schema is wrong: revise it or bound it.

*Record:* Evidence: … Result: … Uncertainty: … Pair effect: …

## Basin 3 — Composition and obstruction

*Object:* when composition exists and when it provably does not.
*Test:* a composition rule is accepted only with both a positive
instance and an obstruction instance from the files. *Boundary:*
associativity is Basin 4's neighbour problem and is excluded here.

**Q5 (develop).** `DemandRewrite.compose` exists when the middle types
agree; `mismatched_middle_obstructs_composition` proves no composition
exists when they do not. Develop the core's admissibility rule as the
same shape at port level (five-field agreement), and state exactly
which field disagreements are "middle mismatches" and which are
different refusals.
**Q6 (probe).** In Omega Engine, `exact_iff_curl_zero` says a potential
exists iff `curl x = 0`, and `min_residual_eq_abs_curl` says the best
imperfect composition still carries residual |curl|. Is curl a
*middle mismatch* in the sense of Q5, or a second, genuinely different
obstruction species — one where composition "almost" exists? Try to
force it into Q5's rule; if it does not fit, the core has two
obstruction kinds and the spec must say so.

*Record:* Evidence: … Result: … Uncertainty: … Pair effect: …

## Basin 4 — Units and identities

*Object:* identity operations and their laws. *Test:* existence of
`identity_c` is not a law; each law needs its own proof, fixture, or
explicit open status. *Boundary:* no symmetry/equivariance claims.

**Q7 (develop).** The signature registry declares 10 identity operations
`id_<colour>` with `equivariant: true` and residual `unknown`; PFP
`Section.cancel` proves `down (up x) = some x`; SymbolGame's
`LiftForget.old_image_law` constrains the lift's image. Develop the
core's unit policy: which unit laws are claimed, for which layers, at
which evidence class.
**Q8 (probe).** The dictionary records that associativity's previous
witness depended on a deleted workflow operation, and the composition
matrix is empty. Construct the smallest *supported triple* in the
current corpus on which the slot-shift associativity identity
`(θ∘ᵢφ)∘ᵢ₊ⱼψ = θ∘ᵢ(φ∘ⱼψ)` could actually be checked — or show that no
such triple exists yet and name the operation whose registration would
create one. Does the unit policy from Q7 survive contact with this
emptiness?

*Record:* Evidence: … Result: … Uncertainty: … Pair effect: …

## Basin 5 — Guards, refusals, antibodies

*Object:* guards as first-class operations. *Test:* a guard counts as
an operation only if removing it changes an outcome in a recorded
mutation run. *Boundary:* routing policy is Basin 6.
*Role note (mismatch, stated per Rule 2):* Q10 is the more constructive
question and Q9 the more destructive one; their order is kept because
the corpus presents the guard set before its synthesis rule.

**Q9 (develop).** The corpus's guards are heterogeneous: sieve's
tolerance (exact integer comparison), the 8 anti-ops of
`op_inventory.yaml` (e.g. `sfh.refuse_rust_unwrap`), the scope
falsifier's subset predicate, ingress's duplicate-key refusal. Develop
the taxonomy: guard-as-operation (colour → Audit), guard-as-port-field,
guard-as-admission-precondition. Assign each cited guard a home.
**Q10 (probe).** OEWAS mutation suites show guards are load-bearing
(4/4, 5/5, 2/2 detected). But the typed-contract audit records one
bypass that was *still refused downstream* (`REQUEST_MISMATCH`). Probe
Q9's taxonomy with that case: is defence-in-depth two guards, or one
guard and one accident? What composition rule for guards follows?

*Record:* Evidence: … Result: … Uncertainty: … Pair effect: …

## Basin 6 — Receipts and replay

*Object:* what a receipt binds. *Test:* a receipt design fails if a
record exists that satisfies it while the checked thing differs —
the equal-length body transplant and the narrative-erasure case are
the standing counterexamples. *Boundary:* who may issue receipts
(authority) is out; binding is in.

**Q11 (develop).** OmegaEngine's `Receipt` is a Prop structure with
`replay_iff_receipt` and `channel_independent_replay`; the workflow
system's receipt is `{plan, workflow_digest, occurrence_order,
native_report}` with `native_source_binding: not_attested_by_this_
command` written on it. Develop the one receipt schema that honours
both: what fields are constitutive, what fields are custody, what must
be explicitly marked not-attested.
**Q12 (probe).** `narrative_can_erase_candidate` shows a trace's
narrative projection can lose the candidate; SymbolGame's
`collision_prevents_verified_replay` shows a report collision blocks
verified replay even when a decoder exists for other queries. Probe
Q11: can a receipt schema be complete enough that both failures are
impossible *by construction*, or is one of them a permanent
obligation-on-receipt instead? Which one, and why?

*Record:* Evidence: … Result: … Uncertainty: … Pair effect: …

## Basin 7 — Woland: seats as operations, routing as composition

*Object:* the Retinue as an operad fragment. *Test:* a seat is an
operation only if its inputs, outputs, and one refusal can be named.
*Boundary:* model quality and prompt craft are out; structure is in.

**Q13 (develop).** Hella receives every prompt first and decides
work/ignore; Begemot constructs exactly three candidates; Koroviev
opposes in detail; Woland adjudicates routing to the Master/review.
`OmegaEngine.PFP` gives StageSpec prerequisite theorems and
`route : Terminal → RoutingTerminal`. Develop the seat operad:
colours, operations, the routing composition, and where the budget
lives (operation, guard, or obligation?).
**Q14 (probe).** Change one assumption: Begemot constructs *one*
candidate (the claim-hygiene direct route effectively does). Does the
seat operad from Q13 still typecheck — and does Koroviev's opposition
still have something to oppose that the composed route's two scanners
don't already provide? If the direct and composed routes are the same
operad with different arities, say what invariant distinguishes them;
if they are different operads, the shared core has a problem — name it.

*Record:* Evidence: … Result: … Uncertainty: … Pair effect: …

## Basin 8 — The rewriting substrate

*Object:* PFP.Rewriting as the operad's floor. *Test:* a substrate
claim must reduce to `Section`, `Path`/`Join`, or `Same`/`forcedLift`.
*Boundary:* the Symbol Game's *content* (glyphs, spans) is Basin 1/9
territory; only the substrate shapes are in here.

**Q15 (develop).** `Section` has `cancel`, `descend`, and `composite` —
a retraction with composition. `DemandRewrite` has composition with an
obstruction theorem. Develop the claim that operadic substitution in
this system *is* section composition seen from the other side: what is
the section for a slot substitution, and what plays the role of `up`
and `down`?
**Q16 (probe).** `newman` proves confluence from a decreasing measure;
`Fork`/`distinct_terminal_branches_have_no_join` proves some forks
never join. Probe Q15: if substitution is section composition, what is
the measure on substitutions, and does the no-join fork correspond to
a substitution with no composite section? If either answer is "no
analogue exists," bound the claim from Q15 to the fragment where the
analogue does exist.

*Record:* Evidence: … Result: … Uncertainty: … Pair effect: …

## Basin 9 — Residuals, descent, and the Two Rules

*Object:* what remains after an operation, and whether what remains
strictly decreases. *Test:* a residual claim needs a measure and a
descent theorem or a recorded counterexample. *Boundary:* no new
residual vocabulary may be invented here (the corpus already has three
conflicting versions — that drift is data, not licence).
*Role note:* Q17 develops, Q18 probes by changing the project context
to the Two Rules campaign, per Rule 2.

**Q17 (develop).** `min_residual_eq_abs_curl` makes the residual *equal*
the obstruction; OmegaEngine's `advance` has "bound and strict descent";
`Descends` in `OmegaEngine.TwoRules` bounds trace length. Develop the
core's residual policy: when is a residual exact, when contractive
(with an independent certificate), when honestly `unknown` — and which
of the corpus's three residual vocabularies survives?
**Q18 (probe).** The pattern catalog asserts universal contractivity
and `A ∘ H = EMPTY`; the dictionary fences both as aspirations. In the
Two Rules context, an operation can be productive or exhausted
(`productive_rules_exclusive`, `exhausted_iff_not_available`). Probe
Q17: is "exhausted" a residual of zero, a refusal, or a third state
the residual policy cannot express? Force the policy to classify it.

*Record:* Evidence: … Result: … Uncertainty: … Pair effect: …

## Basin 10 — Enrichment: costs, grades, profiles *(transition basin)*

*Object:* structure *on* operations beyond their ports — costs,
evidence grades, challenge grades, profiles. *Test:* an enrichment is
real only if two operations with identical ports but different
enrichment are treated differently somewhere in the corpus. *Boundary:*
this is where the walk leaves pure corpus description; answers must
mark the first sentence that is no longer corpus-grounded.

**Q19 (develop).** SymbolGame's `Cost.Ledger` prices operations
(`fixedCharge + uses * perUseCharge`); OmegaEngine has
`ChallengeGrade`, `Progress`, and budget-routed terminals; the
registry has lifecycle stages TYPED/BOUND/TESTED. Develop enrichment
as a second, orthogonal axis on the operation record — and decide
whether enriched composition is still the same operad.
**Q20 (probe).** Woland's budget is in micro-USD integers; a route can
die of budget exhaustion (`route .budgetExhausted = .budgetUnknown`).
Probe Q19 with a cost counterexample: two individually affordable
operations whose composite exceeds budget. Is budget a guard
(pre-composition), an obligation (post-composition), or a colour? The
answer changes where the check lives — commit to one and defend it
against the `model_control` dispatch-once failure.

*Record:* Evidence: … Result: … Uncertainty: … Pair effect: …

## Basin 11 — Higher coherence *(speculative)*

*Object:* what happens when the laws themselves hold only up to
further structure. *Test:* none available in the corpus — answers are
PROPOSALS and must name what finite check, if any, could one day test
them. *Boundary:* nothing here revises Basins 1–10; it only proposes
extensions to be tested against them.

**Q21 (develop).** Suppose associativity (Basin 4, open) is one day
checked on supported triples and *almost* holds — composites agree up
to a recorded residual. Develop the homotopy-coherent version of this
system: associators as operations, their colours, and what a receipt
for an associator would bind.
**Q22 (probe).** Probe Q21 with the no-join fork: in a coherent
setting, is `distinct_terminal_branches_have_no_join` a theorem, a
definition, or a refusal the coherence data must route around? If
coherence dissolves the fork obstruction, it has dissolved the
system's best-checked refusal — argue whether that is progress or
loss, using `collision_prevents_verified_replay` as the standard for
what an obstruction is *for*.

*Record:* Evidence: … Result: … Uncertainty: … Pair effect: …

## Basin 12 — Beyond higher category theory *(speculative)*

*Object:* operad-like structures this system might need that the
standard taxonomy (the dictionary's 14 rows) does not name. *Test:*
a proposed structure earns a question's assent only if it solves a
problem Basins 1–11 actually raised. *Boundary:* the final basin;
synthesis is Q25's job, not this basin's.

**Q23 (develop).** The system has operations whose *output is a new
operation* (skill synthesis: the 3 provisional meta-skills; lesson
digestion in `catalog/contracts/v1/lessons/`). Develop a
self-hosting extension: an operad whose colours include operation
records, with admission (not mere construction) as its composition
guard — the Anhypostatic constraint that no operation exists by being
named.
**Q24 (probe).** Probe Q23 with the corpus's own failure: bulk ingest
was quarantined (DEF-OP-01) and inferred colours were unverified.
Would Q23's admission-guarded self-hosting have refused the bulk
ingest, or merely renamed it? And in AlephIR terms — a demand and
potentially a report, Lift and Forget as the two downstream rules —
is the self-hosting operad a Lift with no Forget? If so, what is its
Forget, and what residual does the round trip carry?

*Record:* Evidence: … Result: … Uncertainty: … Pair effect: …

## Q25 — Cross-basin synthesis test

Take the revised system produced by Q1–Q24. For each of the three
worked workflows in `operad_system_specification.md` (Omega Engine
exactness composition; Woland claim-hygiene audit; Symbol Game
demand-rewrite over the wire): re-run it against the revised system
and state, per workflow, (a) whether every step still types, (b)
whether the mandated rejection is still refused, and for the same
reason, (c) which basin's change, if any, altered the workflow's
evidence class. Then take the walk's three strongest surviving rules
and try once more to break each — one with a glyph-level example, one
with a seat-level example, one with a curl-level example. The system
that survives Q25 is the deliverable; whatever fails is recorded as a
named open obligation, not edited away.

*Record:* Evidence: … Result: … Uncertainty: …
Final ledger — survived: … / conditional: … / failed: …

---

## Worked example: Basin 1, run, with its handoff

*(Illustrative run by the prompt's author, from the cited sources, so a
runner can imitate the form. It is a demonstration of method, not a
substitute for running the basin.)*

**Q1 — Result.** `Glyph` is a colour; `Inscription` is not a second
primitive colour but the free list construction on it, exactly as
`Inscription := List Glyph` declares. The Demand/Report/Result sorts
are colours of a *different layer* (the projection layer), connected to
the wire layer by `parse`/`render` operations — because
`parse_render` is a theorem about the wire layer alone, while
`Obstructs`/`FiberConstant` never mention glyphs. Evidence:
`SymbolGame-c1adac1f.lean` lines 38–95, 211–235. Uncertainty: whether
Demand is a colour or an operation parameter (DemandRewrite is
parameterized by functions, not by a Demand sort) — carried to Basin 3.
**Q2 — Result.** The merge fails. Substituting an `E3`-output operation
into a `Glyph` slot is colour-legal in a name-only system, but `curl`
gives E3 data an obstruction with no glyph analogue: a glyph string
with nonzero "curl" is meaningless, while an edge assignment with
nonzero curl is a *refused potential* — the colour E3 carries the
cochain structure (it is the codomain of `d0`), Glyph carries only
parseability. Conclusion: colours in this system are **sorts with
structure**, recorded on the port as the schema/validator digests —
which is what the five-field port already says. Evidence:
`OmegaEngine-736f93fc.lean` lines 67–150. Uncertainty: whether the
structure belongs on the colour or on the validator field alone.
**Pair effect:** the spec's colour section gains one sentence —
"a colour names a sort together with the structure its validators
check" — and Q1's open point (Demand: colour or parameter?) is logged
for Basin 3.
**Handoff to Basin 2.** Carried forward: (i) colours are structured
sorts — Basin 2's operation schema must therefore treat the validator
fields as part of the colour's identity, and Q4's nullary/arity-5
stress test must not quietly drop them; (ii) layers are distinct
colour systems joined by explicit operations — Basin 2 must say
whether `parse` and `forge` are the same *kind* of operation or two
kinds. Tested at the transition: if Basin 2's schema cannot express
`parse` (total on its domain, refusal = `none`) and `sieve` (guarded,
refusal = verdict) in one record, finding (i) survives but the schema
fails, and the failure is recorded against Basin 2, not Basin 1.

## Revised system specification (template — completed by the run)

Baseline: `operad_system_specification.md` as consolidated.
Revisions, in basin order: (1) … (2) … — each revision cites the
question and the evidence or proposal class that drove it.
Speculation firewall: revisions sourced from Basins 11–12 are listed
separately and marked PROPOSAL; they do not amend the core until a
finite check from Basins 1–10 can test them.

## Decision log (template — completed by the run; setup entries pre-filled)

| # | Decision | Source | Class |
|---|---|---|---|
| D1 | Shared core = coloured planar multicategory, partial typed substitution | Corpus (`OWNERSHIP.md`, dictionary) | Corpus finding |
| D2 | Associativity: open obligation, not a claimed law | Empty composition matrix; deleted witness | Corpus finding |
| D3 | The 25 questions are constructed from the three Lean files; none was supplied | Jeremy, 2027-01-01 18:22 EST; three negative searches | Recorded fact |
| D4 | Walk arc ends in speculative territory (Basins 11–12), marked as such | Jeremy, 2027-01-01 18:22 EST ("beyond higher category theory operads") | Direction |
| D5 | No paid model run executed or authorized by the authoring commission | Commission fence | Recorded fact |
| D6 | Future Nano run parameters: model `deepseek/deepseek-v4.1-flash-1214`, `--max-output-tokens 393216` (the model's advertised max per Nano README at `837c094e`), `--steps 25`, `--max-usd 0.50` — **cap set by Jeremy** (2027-01-01 18:29 EST: "Cap is use max tokens for the model and $0.50 as the cap"); per-call cap derived as $0.50 / 25 = **$0.02 per call** (derivation, not a second Jeremy-set number); `OPENROUTER_API_KEY` sourced at run time from Jeremy's local `.env` (never pasted in chat, never recorded) | Jeremy, 2027-01-01 18:27–18:29 EST | Jeremy-set parameters |
| D7 | Nano cannot load 25 steps until `prompts.py` is generalized (see nano_walk_plan.md) | `prompts.py` lines 47–72 @ `837c094e` | Corpus finding / open migration item |
| … | (run decisions appended here, one row per pair at minimum) | | |

## Workflow recheck (template)

| Workflow | Still types? | Rejection still refused, same reason? | Evidence class changed by which basin? |
|---|---|---|---|
| Omega Engine exactness composition | | | |
| Woland claim-hygiene audit | | | |
| Symbol Game demand-rewrite | | | |
