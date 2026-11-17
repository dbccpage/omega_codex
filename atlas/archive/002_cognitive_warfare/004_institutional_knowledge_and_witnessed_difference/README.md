# Institutional knowledge and witnessed difference

**Research paper — draft 0.1, consolidating the dated notes of 2026-10-31.**
Jeremy H. Carroll.

Paper 004 in the [papers index](../README.md). It merges three dated inputs from the
retired `research/` directory into one text:

- *Proof, knowledge, institutions and witnessed difference*: an analytical
  extraction of a 27-turn conversation (notes 1–5).
- *Genesis and the limits of institutional knowledge*: the topic notes (1–6) written
  around a synthesis supplied by the author, retained byte for byte as
  [sources/00_supplied_synthesis.md](sources/00_supplied_synthesis.md).
- The *development review and decisions* of the same day.

**Status.** Research notes. Mathematical deductions are conditional on explicit
models; institutional proposals are normative; foundational and consciousness
proposals remain open. "Institutional completeness without a universal knowledge
container" is a research proposal, not a proved completeness theorem. Candidate
novelty means a direction worth developing, not established priority. Synthetic
examples, record schemas and acceptance cases are editorial elaborations, not source
quotations or completed experiments. Existing verification applies only to the
[finite-core claim ledger](../../../documentation/programme/claims.md).

## Thesis

A useful reasoning system, and an institution, should account for the conditions
under which an answer becomes usable knowledge: what was assumed, which
distinctions survived, what the available evidence cannot decide, and who may act.
An institution need not possess an account of everything that could exist. It should
distinguish its admitted witnesses, constructions, evaluations, outstanding
obligations and authorizations. A new presentation can change that account without
establishing a previously existing universal inventory.

The governing discipline is **no unearned containers**: using an abstraction does
not alone establish its physical existence or the authority of conclusions drawn
from it. The discipline applies equally to this proposal's own witnesses, rules,
identities, comparators and notation.

> The difference is sufficient to begin. Everything subsequently introduced carries an obligation.

This is the supplied synthesis's closing maxim, not a substitute for the admission
rules and evidence that its proposed constructions still require.

## 1. Proof, knowledge and outstanding obligations

A proof checker establishes that a formal conclusion follows from admitted premises
under its rules. Whether that conclusion answers an intended question depends on
more: definitions may have changed the question, a hypothesis may be unsupported,
an observation may discard the distinction the question asks about. An institution
may also lack permission to act on a well-supported answer. A complete workflow
therefore keeps separate accounts of **formal validity, evidential support,
remaining obligations and authority**. Generating more theorems cannot discharge an
obligation about information absent from the theorem's inputs.

*Example.* A synthetic ledger exposes only the sum of two reserves. Both `(80, 20)`
and `(120, -20)` give `100`. "The total is at least 100" holds in both; "both
reserves are nonnegative" does not. The missing obligation is an observation that
distinguishes the cases, with snapshot, units and source binding.

**Knowledge as a scoped judgment.** For a model family `M`, accepted evidence `E`
and compatible set `C(E)`, a Boolean query `q` is *supported* (C nonempty, q holds
throughout), *refuted* (C nonempty, q fails throughout), *underdetermined*
(compatible states disagree), *inconsistent* (C empty) or *not evaluated*
(processing, evidence or checker unavailable). The model may omit a relevant state;
an accepted source may be wrong. An empty compatible set must never become success
by vacuous truth, nor a processing failure a refutation.

**Obligations as first-class results.** An obligation record names the target
question and intended use; the unresolved premise, interpretation, observation or
permission; a collision witness when available; the required evidence or check and
responsible role; model, source, unit, snapshot and checker identities; and a state
(open, discharged, failed, waived). Waiving records a policy decision; it adds no
information. A hash binds bytes, not the truth of their contents. When work changes
hands or representation, the receiving stage must establish the missing bridge; it
cannot inherit a green badge while dropping the first stage's assumptions.

**Proposed comparison.** A proof-centred assistant against the same assistant plus
an obligation ledger and independent task checker, on tasks with changed hypotheses,
insufficient observations, inconsistent evidence and missing authorization, at equal
model, inputs and budget. Measure correct judgments, invalid acceptance, useful
ambiguity witnesses, obligations preserved across stages, false refusals and cost.
The general observation that proofs depend on assumptions is not claimed as new; the
candidate contribution is the executable composition of these accounts. The local
working note `proof_knowledge_obligations_mvp.md` specifies this ledger experiment;
no run of it is reported here.

## 2. Compression, reconstruction and communication

A category can preserve some answers while merging others. The conversation's
car/OLAP-cube analogy (colour, orientation, shape, function and context vary while
the description stays "car") illustrates this; it does not establish the ontology of
cars or the dimension of spacetime.

### The exact recoverability question

Admit finite sets `X`, `Y`, `A`, an observation `Q: X -> Y` and a target query
`q: X -> A`. An exact decoder `d: Q(X) -> A` with `d(Q(x)) = q(x)` for every `x`
exists exactly when `q` is constant on each nonempty fiber of `Q`.

**Proof.** If a decoder exists and `Q(x) = Q(x')`, applying it gives `q(x) = q(x')`.
Conversely, if each fiber has one query value, assign that value to its observation;
the assignment is well-defined, and its behaviour outside `Q(X)` is irrelevant. ∎

A pair with equal observations and unequal query values certifies failure of exact
decoding on the declared domain. This is a standard factorization principle, not a
novelty claim; it is a precise obligation generator. *Certificate:* with states
`(color, door_count)` in `{red, blue} × {2, 4}` and `Q` returning only `car`, the
query "is it a car?" is recoverable; "how many doors?" is not, since `(red, 2)` and
`(red, 4)` collide. Refining `Q` to `(category, door_count)` resolves it and still
does not determine colour. Task-relative sufficiency is weaker than full
reconstruction. [Paper 006](../006_uncertainty_abstraction_and_observer_limits/README.md)
applies the same condition to coarse-grained dynamics.

### A compression audit should expose four accounts

| Account | Question |
| --- | --- |
| Preserved | Which queries still factor through the new representation? |
| Collapsed | Which source distinctions now share a report? |
| Introduced | Which labels, ordering choices, assumptions or licences were added? |
| Repairable | Which extra observation or retained witness resolves the target ambiguity? |

Calling a field a witness does not make it informative. For a chain
`X --Q--> Y --S--> L`, a collision under `Q` remains a collision under `S ∘ Q`, and if
`q = d ∘ S ∘ Q` then `d ∘ S` already decodes `q` from `Q`: downstream deterministic
processing of the same report cannot repair an earlier exact-query obstruction. A
stage checked against one query has not established preservation of another or of a
joint action constraint; compose the contracts and recheck the actual target.

**Unequal intelligences.** If a receiver's *entire available transcript* is identical
in two cases whose required answers differ, the receiver cannot decode the answer
exactly from it. Interaction, experiments, richer language, teaching and new
observations change the channel; guessing under a prior is a different claim. No
universal ceiling on intelligence and no permanent human inability to learn a
machine's concepts follows. The strongest communication test is **independent
reconstruction**: can another participant start from the declared admissions and
reproduce the result? It tests agreement on a declared task, not shared experience
or the truth of an ontology.

**Continuum and time.** The proposal that continuum descriptions arise from finite
constructions is an open conjecture. A testable target states the query class,
finite representation, decoding rule, approximation error, resource bound and scope;
no finite sample supplies the missing universal quantifier. Records and clock
comparisons support operational ordering under a declared model without settling
the ontology of time.

## 3. Institutional presentations without a universal container

The supplied synthesis writes an institutional presentation as
`I_T = (W_T, R_T, A_T)`: admitted witnesses, rules and evaluation procedures, and
authorized claims and actions. Another presentation `I_T'` has its own triple.
Neither `W_T ⊆ W_T'` nor a common containing institution is assumed; `T` and `T'`
label distinguishable presentations, not fundamental physical time. The tuple is a
descriptive scaffold that already uses metalanguage distinctions.

**Account-relative completeness** rejects measuring an institution against a
hypothetical inventory of all knowledge. It must not become the claim that every
account is consistent, correct, exhaustive for its own queries, or free of
obligations. Distinguish what the institution records, which declared queries that
record determines, whether an obligation is discharged, whether the account
corresponds to an independent target, and whether a calculus has a specified
completeness property.

**Unknown unknowns are not objects.** An epistemic limitation does not by itself
authorize a corresponding ontological object. This is an admission rule, not a proof
of non-existence: declining to admit a proposition does not establish its negation,
and a later receipt can justify a claim about an earlier event. What is rejected is
automatic retrospective attribution. The [finite core](../../../documentation/programme/research_core.md)'s
residual is uncertainty within an admitted candidate family; changing the family is a
new admission.

**Continuity and discovery.** Witnesses may be added, withdrawn or reinterpreted;
rules and mandates change. *Example:* a board's signature rule changes and a retained
inspection receipt is no longer accepted; neither "more knowledge" nor monotone
inclusion describes this. Comparison needs an admitted interface (corresponding
record identifiers, preserved rule meanings, witnessed differences). A newly found
vulnerability is a new observation; whether an earlier institution *failed* needs an
applicable obligation, responsible role, capability and evidence of non-discharge.
Obligations may already apply before a defect is known, or come from an external
governing institution that cannot be escaped by omission. The supplied synthesis's
PHP incident is a motivating reference only; no finding is reached about it.

**What the reasoning institution records.** The synthesis writes
`K_I = {c | exists finite packet p, Verify_I(p, c) = 1}`. This is acceptance relative to
an admitted verifier; it implies neither truth, soundness of the verifier, authority,
nor a finite enumeration. An executable specialization is a finite *current ledger* of
submitted packets, verifier versions, results, residuals and separate authorization
records. Changing the verifier cannot rewrite the historical meaning of an earlier
acceptance.

**Candidate first finite study (proposed, not implemented).** Two finite local ledgers
with local witness identifiers, rule versions, claims, open obligations and mandates,
plus a finite, possibly partial correspondence record. Conditional target: if an
authorized finding requires a checked evaluation and matching mandate at the receiving
presentation, transmission or ledger revision alone cannot create one. Acceptance
cases: explicit witnessed mappings between different identifiers; absent mappings
return unresolved correspondence; retraction or rule change triggers re-evaluation;
later discovery does not generate an earlier breach without an applicable obligation;
forged authority labels fail while honest testimony is retained; new local witnesses
need no global registry update; verifier changes preserve earlier receipts. Success
would show that *this protocol* needs no fixed global registry as an operational
input, not that all metatheoretic containers are eliminated. Reuse the existing
receipt checker and authority separation where their contracts apply, but do not
import its fixed model universe silently; keep that universe where the existing
minimax and impossibility claims depend on it.

## 4. Testimony, communication and authority

Experiencing discomfort, reporting it, interpreting another's behaviour, transmitting
that interpretation and issuing an authoritative finding are different transitions:

`reported evaluation ≠ independently evaluated finding ≠ authorization to act`.

A service desk receiving "this exchange felt hostile" can accurately state that a
concern was reported; a finding of misconduct additionally needs a governing standard,
admissible evidence, evaluation, scope and the issuer's mandate. A rule may authorize
precautionary separation on receipt of a complaint without determining misconduct.
This preserves both testimony and its evidential status. One categorical notification
can be compatible with many interactions, interpretations and rules; compression can
erase that residual from view without resolving it. The
[fiber criterion](../../../documentation/programme/research_core.md#3-task-relative-sufficient-compression-act-02-act-03)
tests whether a common action survives compression; it does not establish an issuer's
mandate or the truth of an allegation.

| Record kind | Required distinctions |
|---|---|
| Testimony | Reporter, content, context, provenance; directly experienced versus inferred |
| Interpretation | Interpreter, premises, scope, competing explanations |
| Evaluation | Standard and version, admitted evidence, result, residual, evaluator |
| Authorized finding | Evaluated claim, authority basis, issuer, scope, review/appeal route |
| Communication | Record conveyed, transformations applied, information omitted |

Proposed preservation property: serialization or compression cannot upgrade
unevaluated testimony into an authorized finding. Its proof needs a type discipline,
transition rules and tests of lossy messages.

**Conversation as observer refinement.** An admissible clarification can distinguish
interpretations, establish disagreement or leave uncertainty unchanged. The proposed
ethical rule is to defer a stronger judgment when appropriate, safe, voluntary
communication could resolve the uncertainty. It creates no obligation to remain in an
unwanted interaction; a person's right to disengage is distinct from a platform's
evidential basis for a categorical assertion about another person.

## 5. Institutions, freedom and participation

Membership carries duties of competence, service and regard for others; prestige does
not cancel them and low status does not erase dignity. Respect for an office's
procedures does not require personal agreement with its occupant, criticism can be
part of a participant's duty, and leadership remains bound by its own obligations.
(The speaker emphasizes discipline and deference to office; the assistant added
reciprocal accountability and protected challenge.)

**Freedom and permissiveness are separate questions**: one concerns capacities for
self-government and participation, the other which conduct is tolerated. A
professional association (many choices, enforceable rules, replaceable leaders), a
discretionary patron (many indulgences, revocable without appeal), a voluntary
technical team (strict change control, retained dissent and exit) and a coercive
organization (strict obedience, no challenge or exit) separate the two axes. These
are synthetic possibilities, not measurements.

**Participation does not require complete assent.** Keep separate: (1) a participant
reports significance; (2) a practice has observable effects on attention,
coordination or conduct; (3) a theological or ontological explanation is correct.
The first is a report, the second an empirical question, the third needs its own
argument. The risk to model is meaningful participation converted into a demand for
unquestioning obedience.

**Epistemic and institutional duties together.** A review board may require orderly
presentation while guaranteeing a right to challenge. A chair's status does not make a
claim true; a challenger's procedural compliance does not make an objection correct.
Record claim, evidence, challenged assumption, responsible role, permitted action,
appeal route and policy version separately. Candidate study: synthetic review
organizations varying evidence access, duties, discretion, appeal and obligation
handoff, keeping willingness to comply distinct from agreement.

## 6. Foundations and witnessed irreflexivity

Turn 26 of the conversation used *reflexive*; turn 27 corrected it to
**irreflexive**, and the correction controls. "First" concerns a proposed condition of
reference, not chronological priority inside an assumed time. The speaker asks
whether primitive difference can supply the basis of reference and states that no
satisfactory formalization yet exists; the assistant developed *witnessed
irreflexivity* as a research target.

**Audit the primitives rather than renaming them.** Do not assume objects, observers,
relations, boundaries, time or an enclosing space in an argument meant to derive their
admissibility. Replacing a physical container with a mental, higher-dimensional or
omniscient-observer container does not meet the demand; "difference" and "witness"
also need declared formation and checking rules.

**Irreflexivity alone does not provide ignition.** `not R(x, x)` already uses a
domain, identity, a relation and negation. The empty relation is irreflexive on any
carrier, so irreflexivity guarantees neither an occurrence nor an informative witness.
In a nonvacuous model, a checked occurrence `R(a, b)` plus irreflexivity entails
`a ≠ b` by substitution; this uses identity and cannot derive it. The open problem is a
witness construction that is not empty, tautological or dependent on the primitives it
claims to generate.

**Two ledgers.** A *metalanguage* ledger (symbols, syntax, identity, inference rules,
checking, host arithmetic) and an *admitted-construction* ledger (what the
foundational system has licensed at each step). They are not automatically identical;
"only bookkeeping" does not prove machinery harmless. A failed step should return the
missing admission. *Obstruction example:* two labels `u`, `v`, a report merging them,
and a binary orientation calling one "inside"; swapping labels and orientation leaves
the report unchanged, so no decoder recovers both orientations. This is
observation-relative ambiguity in an admitted model, not a derivation of labels or a
proof that inside/outside never exist.

## 7. Consciousness, dreams and presentation

**Hypothesis (GIK-07).** Some of what is called the mystery of consciousness may
concern presentation, observer access and reconstruction limits rather than evidence
for an additional substance. Inability to reconstruct a process from a report does
not alone demonstrate a new primitive, nor prove such proposals false, nor explain
experience. A rich configuration yielding a linear self-report while losing
distinctions could explain properties of reports; without further argument it does
not explain or eliminate experience, the separation drawn in Chalmers's
[*Facing Up to the Problem of Consciousness*](https://consc.net/papers/facing.pdf),
with reports of puzzlement studied separately in his
[*Meta-Problem of Consciousness*](https://consc.net/papers/metaproblem.pdf).

| Target | What a result would need to establish |
|---|---|
| Report generation | A declared mechanism produces specified reports under tested conditions |
| Reconstruction limit | Two admitted mechanisms give the same report but differ on a specified query |
| Reports of puzzlement | A mechanism accounts for specified judgments about an explanatory gap |
| Experience | An explicit argument connects the construction to the phenomenal target rather than renaming it |
| Ontological economy | Extra primitives can be omitted while preserving the claims and predictions at issue |

**Dreams and waking.** "I dreamed that I was flying" and a claim about bodily motion
in a shared setting have different targets and evidence. A comparison can admit
independent observations, bodily records and repeatable interventions; these are
additions, not consequences of the report. The proposal questions whether practical
significance alone establishes metaphysical priority; it does not make every
presentation equally reliable or erase differences in consequence.

## 8. Quantum and computational interpretation

`Mathematical admissibility does not, by itself, establish physical ontology.` This
does not prohibit abstraction; it asks what supports each step from formal
construction to physical interpretation, and applies to any Genesis reconstruction
too. Quantum theory's predictive success constrains any alternative account. The
synthesis challenges the inference from quantum predictions to many worlds and
separates suppression of interference from literal collapse; these criticize
inferences and refute neither Everettian accounts nor decoherence. Reconstruction
targets (not completed): finite preparation, transformation and observation records;
admitted algebra, probability model and correspondence rules; a named interference
benchmark; effective classical descriptions under declared coarse-graining with
approximation errors; and the interpretive claims that remain underdetermined.

Efficient prediction within an admitted computational system differs from what
licenses that system's states, rules and interpretation. Describing a mathematical
totality such as the Ruliad does not alone demonstrate its physical existence; a
detailed critique would first need a precise version of the construction. As in the
[WCGR bridge](../../../documentation/programme/research_core.md#9-adaptive-reasoning-and-omega), expressible
configurations, constraint-satisfying states, reachable trajectories and
evidence-compatible models are different objects. The finite-quantum and WDP owners in
the [source map](../../../documentation/programme/sources.md#pinned-repository-map) keep the mathematical
development; this repository documents institutional and observer implications only.

## 9. Programme map

Connections express research ownership and obligations, not a completed derivation.

| Programme layer | Role here | Owner / source route | Obligation at the connection |
|---|---|---|---|
| Pre-Genesis and Genesis | Audit what is admitted before carriers, reference, rules or observers | [Genesis source route](../../../documentation/programme/sources.md#pinned-repository-map), including `19L57G1` | Distinguish host metalanguage from constructed objects |
| S(n), MSS-N, Genesis Ongoing | Supply actual constructions where established | [Omega Codex](https://github.com/dbccpage/omega_codex) and its sources | Pin results and assumptions before reuse |
| WDP, projection/obstruction | Track witnessed distinctions, lost information, repair | [WDP/PFP/FQM sources](../../../documentation/programme/sources.md#pinned-repository-map) | A residual is not automatically a topological obstruction |
| Finite quantum and physical models | Quantitative physical reconstruction | [Theory of Finite Quantum Mechanics](https://github.com/dbccpage/theory_of_finite_quantum_mechanics) | Representation is not automatically ontology |
| Biology and adaptive reasoning | Constrained adaptation, active observation, repair | [Theory of Adaptive Reasoning](https://github.com/dbccpage/theory_of_adaptive_reasoning), WCGR | Separate admissibility from reachability, unknown feasibility from impossibility |
| Actors, cognition, institutions, economics | Presentations, intuition, communication, mandates, costs | This repository | Tie claims to task evidence, accountable roles and measurable questions |
| LGGR and PFP | Evaluation, authority, fidelity, provenance across transfers | [Pinned LGGR/PFP owners](../../../documentation/programme/sources.md#pinned-repository-map) | A local proof or passing test cannot silently upgrade scope or mandate |
| Integrated executable capability | The reasoning institution and its revision mechanisms | [Project Anomalon / Bolin](https://github.com/dbccpage/anomalon), which **is the Omega Engine** | Versioned contract, real callable path, independent checking, measured behaviour |

The [integration contract](../../../documentation/programme/institution.md#engine-contract-v1) records the actual status of the
finite demo. Omega Codex is the systematic foundational exposition, not a substitute
owner for every specialist implementation.

## 10. Claim ledger and candidate contributions

IDs are local to this paper (`GIK`, from the Genesis bundle). None promotes an earlier
claim to a proof, empirical finding or engine capability. Source sections refer to
[the supplied synthesis](sources/00_supplied_synthesis.md).

| ID | Proposition / target | Source | Status | Main open obligation |
|---|---|---|---|---|
| GIK-01 | Institutional accounts need not be measured against a universal knowledge inventory | §1, conclusion | Conceptual proposal | Account-relative completeness that is neither tautological nor query/semantic/proof-theoretic completeness |
| GIK-02 | Presentation change need not preserve witness inclusion or institutional identity | §1, §12A | Modelling proposal | Continuity, partial comparison, rule change, correspondence |
| GIK-03 | Epistemic limitation alone does not authorize a hidden ontological object | §2, §11 | Admission discipline | Distinguish non-admission from negation and from justified historical inference |
| GIK-04 | Retrospective blame requires an applicable obligation and evidence of non-discharge | §3 | Normative proposal | Capability duties, external obligations, disputed evidence; no PHP verdict |
| GIK-05 | Transmitting testimony does not automatically authorize a finding | §4, §11, §12B | Governance principle | Typed evaluation/mandate rules, preservation proof, lossy-message tests |
| GIK-06 | Voluntary clarification can refine observer-relative uncertainty | §5 | Communication and ethical proposal | Informative questions, costs, consent and withdrawal constraints |
| GIK-07 | Consciousness puzzles may partly concern presentation and reconstruction limits | §6 | Working hypothesis | Say which phenomena are explained, rather than renamed |
| GIK-08 | Dream/waking differences can be studied without starting from ontological priority | §7 | Interpretive proposal | Operational targets, correspondence, reliability, consequences |
| GIK-09 | Quantum representation and predictive success do not alone settle ontology | §8 | Interpretive distinction | Primary-source comparison and matched quantitative predictions |
| GIK-10 | Computational limits within a system differ from justification for admitting it | §9 | Methodological distinction | Precise computational claim and Ruliad interpretation before critique |
| GIK-11 | Omega should keep witnesses, claims, proposals, residuals, evaluations and mandates separate | §10, §12E | Proposed capability | Versioned contracts, retained history, callable path; acceptance is not truth |
| GIK-12 | Finite local institutions can be compared and revised without a pre-enumerated global state space | §12A/C/E | Candidate first theorem/demo | Local inputs, correspondence, metatheory ledger, counterexamples; not implemented |

**Reconciliation with the implemented core.** The fixed finite compatible-model family
is an application assumption, not an inventory of realities; GIK-12 must say where it
departs from it. Monotone refinement by truthful observations holds only for unchanged
models and observation rules. An empty action intersection is impossibility relative to
declared tests and permissions. Query factorization does not derive the carrier or
confer truth or authority. A future Anomalon contract supplies boundary requirements;
these ledger proposals do not advance its integration status.

| Candidate contribution | Evidence needed before claiming an advance |
|---|---|
| Obligations that survive composition across agents, representations and institutions | Executable contracts, decisive counterexamples, retained failures, comparison with existing assurance approaches |
| Compression audits that return repairable knowledge gaps | Checked query-preservation rules, collision witnesses, introduction records, useful evidence-acquisition choices |
| Institutional models joining evidence duties with role authority and protected challenge | Explicit policy semantics, synthetic demonstrations, later empirical studies |
| Communication tests based on independent reconstruction | Declared channel, target distinctions, reconstruction protocol, before/after augmentation |
| A noncircular witnessed-difference construction | Explicit primitives, nonvacuity, independent checking, dependency argument for each derived notion |

Factorization on fibers, ordinary irreflexivity and the assumption/conclusion
distinction are not claimed as novel theorems. Progress means: for mathematics, a
precise statement, declared metalanguage, proof or counterexample, independent
checking; for a mechanism, executable behaviour, retained failures and matched
comparisons; for an empirical claim, observations, controls and limitations; for a
normative rule, an explicit authority basis and accountable review.

## 11. Development review and decisions, 2026-10-31

Approved sequence: documentation reconciliation; executable evidence and obligations;
institutional revision and transfer; native Anomalon integration. Reference and engine
work remain separate reviewable milestones. [Runnable guide](../../../documentation/programme/institution.md) ·
[claim ledger](../../../documentation/programme/claims.md) · [dependency crosswalk](../../../documentation/programme/README.md#genesis-to-reality-dependency-crosswalk).

**Decisions.** Use finite local ledgers and explicit partial correspondence. Keep
proof, support, obligations and authority separate. Retain original source snapshots
and historical receipts. Rewrite active guidance rather than adding disclaimers
beneath overclaims. No cloud, paid API, database, UI or real external action is needed.
Main at `41a64cd58f30f178e75a56a58a1606f295df8b1c` was the reference implementation
base; upstream active versions of overlapping notes were retained and local variants
archived with hashes.

**Corrections recorded.**

- "Complete institution" is a proposal, not an established completeness theorem.
- Query determination does not establish truth or confer a mandate.
- Fixed-family minimax/impossibility does not survive arbitrary model revision unchanged.
- A disagreement is not by itself a nonzero cohomology class.
- The wiki's success ratio supplied no empirical defensive guarantee.
- Brain-rate, motivational and neurochemical assertions require claim-level evidence.
- The personal case study is an attributed report; its framing cannot establish intent.
- Manufactured scarcity and intermittent-contact conditioning are withdrawn from active
  communication advice (see the [original note](sources/dating_message_optimization_8_levels.original.md),
  retained as historical source only).
- Cached test orderings remain illustrative, not learned intuition.
- Native v2 action planning is a separately tested local path; broad production
  deployment is not established.

**Evidence and next research.** The reserve experiment and revision demo have
executable checks and Lean statements. The competent checklist matches the obligation
evaluator on all frozen verdict cases; report this equality, and do not claim that a
larger system is inherently better. Next empirical work must separate measured
runtime/storage from stipulated observation prices, training costs and institutional
losses. For learned proposal ranking, freeze training and held-out task families,
isolate the observation oracle, charge preparation, and replay every proposed action
with an independent checker. No training or biological claim follows from the
cached-order demonstration. The maintained implementation-status ledger is
[documentation/programme/claims.md](../../../documentation/programme/claims.md); upstream theorems and known decision-region
results remain prior art.

## 12. Sources, attribution and custody

**Conversation.** [Respond To Thread](https://chatgpt.com/share/6ae64e82-ff24-83e9-bd51-326d5b31ec7b),
accessed 2026-10-31 through rendered browser content after a web fetch failed. Its 27
prompt positions supply the turn numbers; the relative date label is not a reliable
absolute date. The opening uploaded image was not transcribed, so the other person's
original thread remains outside the evidence. This is an analytical extraction, not a
byte-sealed transcript. Personal anecdotes and judgments about groups are not promoted
into findings.

| Turns | Contribution and attribution | Treatment |
|---|---|---|
| 1–2 | User challenges proof generation as a sufficient account of progress; assistant drafts the proof/knowledge/obligation distinction, which the user adopts | Jointly developed; §1 |
| 3–4 | Small demonstrator, reproducibility, showing work | Delivery advice only |
| 5–13 | Personal observations on inference from sparse presentations | Context only |
| 14–16 | User: service, standards, deference to office; assistant: reciprocal accountability and challenge | Normative; §5 |
| 17 | User distinguishes freedom from permissiveness | Core proposal; §5 |
| 16, 18–19 | User: participation and significance versus assent; immanent interpretation | Experience report and proposal |
| 18–20 | User challenges assumed spacetime, observer, history, container | Investigation rule; §6 |
| 21 | User: continuum as approximation of finite structure; assistant: finite-witness target | Open conjecture; §2 |
| 22–23 | Admission discipline; car/data-cube analogy | Representation analysis; §2 |
| 18, 23–24 | Unequal intelligences and transmission; assistant's channel models | Conditional analysis; §2 |
| 24–25 | Challenge to qualia and inside/outside primitives | Research question; §6–7 |
| 26–27 | Correction from reflexive to irreflexive; witnessed irreflexivity | Correction controls; §6 |

The assistant's statements about frontier leadership, named recent research,
researcher interest and a reported 3,600-session experiment are not independent
evidence and are not repeated as findings. The working notes
`proof_knowledge_obligations_mvp.md`, ORPNI-002 and LEVIN-001 were available locally
during extraction; the [source catalogue](../../../documentation/programme/sources.md#supplied-working-notes)
records ORPNI and LEVIN hashes. Their presence establishes neither implementation nor
validation.

**Supplied synthesis.** The text attachment of 2026-10-31 titled *Genesis and the
Limits of Institutional Knowledge: From Human Communication to Quantum Foundations and
Artificial Superintelligence*, preserved byte for byte as
[sources/00_supplied_synthesis.md](sources/00_supplied_synthesis.md), SHA-256
`917a8b257e344c2dca9e911839d18c211afeab69921382644e177a19678c7cd7`. It is archival: do
not rewrite it to make later formulations appear original. It is a synthesis, not the
original transcript; speaker attribution, the interpersonal incident and the PHP
incident were not reconstructed, and its closing "My assessment" is part of the
supplied text, not an independent novelty assessment.

**Other retained source.** [sources/dating_message_optimization_8_levels.original.md](sources/dating_message_optimization_8_levels.original.md),
SHA-256 `856fc084bd466888b90cc40886b97d2f8fe2fe516bc57d7817f31787cf061f1a`: the original
communication working note behind the repository's revised
`dating_message_optimization_8_levels.md`. Historical material, not current advice.

**Earlier local drafts.** Pre-reconciliation drafts of the conversation extraction
(and a pre-institution root README snapshot, SHA-256
`0e60d4bc630dc07c6234bd50c1aa0e2339bb2df3c20fcefea4090644c477bfb8`) were archived on
2026-10-31 and are retired here; they remain in Git history. They differed from the
versions consolidated above only in typography (en dashes, curly quotes), in linking
root working notes directly instead of through the source catalogue, and in lacking the
paragraph on what independent reconstruction does not establish (§2).
