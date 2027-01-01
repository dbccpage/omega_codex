# Can intelligence stick and grow?

Research programme, 2026-11-01; dependency crosswalk reviewed 2026-10-31.
Updated 2026-12-31 from the [ANA-011-COGOPS index](../../ANA-011-COGOPS/README.md). AuthorityEffect: None.

Section index: [research core](research_core.md) (canonical finite manuscript) ·
[claim ledger](claims.md) · [sources and prior art](sources.md) ·
[institution](institution.md) (run guide, engine contract, delivery and review) ·
[crosswalk to 19L57G1](crosswalk_19l57g1.md) ·
experiments: [economics](../experiments/economics.md), [longitudinal](../experiments/longitudinal.md),
[ranking](../experiments/ranking.md), each linking its protocol.

The central question is how actors and institutions accumulate, retain and improve
their ability to answer relevant questions—and how that process stalls, degrades
or is disrupted. More stored claims or more computation alone are not evidence of growth.

## Where the manuscripts now stand (ANA-011-COGOPS, 2026-12-31)

The [ANA-011 index](../../ANA-011-COGOPS/README.md) groups the later manuscripts. Each result holds only on its manuscript's stated terms and comparison class. None is a measured fact about people or institutions.

**Claim-mining correction, 2026-12-31.** The six bullets this section previously gave for manuscripts 011-036 were lifted from the ANA-011-COGOPS README's table, not checked against any paper text, as the PR that added them disclosed. Checking them now: manuscripts 011-036 do not exist anywhere in the current repository. They were folded into merged files (`mergedjson.json`, `mergedlean.lean`, `mergedmarkdown.md`, `mergedpython.py`, `mergedtext.txt`) by commit `c0829c04f4` ("consolidation of cogops papers", 2026-12-24), and those merged files were themselves removed by later housecleaning commits. A full-text search of the live tree for each bullet's distinctive phrases ("rotating desks", "serial desks", "independent vetoes per remedy", "interchangeable labels", "eight-case register", "store-local replacement") finds no match anywhere except the stale README table itself. The README's own links to manuscripts 011-036, and its lower "Paper 004/005/007/008" links, are also dangling (missing targets), confirming it is a stale index the PR should not have treated as a source. So:

- **Memory and handoff, locating faults, stopping and remedies, shared referents, warrant-and-mandate manuscripts 020/021/032/033, and custody-and-counts manuscripts 021/025-031** (i.e. manuscripts 011, 012, 013, 014, 015, 016, 018, 019, 020, 021, 022, 025-033): no longer in the repository; their specific numeric claims (retained-bit counts, diagnosis costs, regret values, veto counts, custody-register cases, etc.) cannot currently be checked against any paper and should not be cited as repository claims until the papers are restored or the claims are re-derived from the merged files in git history (pre-`c0829c04f4`, commit `8d471997a8^` or earlier).
- **Intelligence claims** (005, now `atlas/ANA-011-COGOPS/005_what_a_claim_about_intelligence_has_to_carry/`): confirmed against the paper and its own claim ledger — it is the surviving-sections reading of George Hotz and his sources, and the paper's own `REPORT.md`/`paper_claim_ledger.md` (ledger row M6) confirm the original P-numbered claim ledger is missing from the repository, matching this file's caveat.
- **Papers 000-008**: the live folders are `000_relational_reasoning_and_rsi_impossibility`, `001_contextual_prediction_and_self_certification`, `002_institutions_that_can_know`, `003_bell_positive_extensions_and_projection_residuals`, `004_carrier_relative_first_contact`, `005_what_a_claim_about_intelligence_has_to_carry`, `006_actors_intuition_institutions_and_witnessed_decisions`, `007_institutional_vs_actor_perception_divergence`, `008_cognitive_warfare_exploit_matrix`. The previous line's topic-to-number mapping (institutional knowledge at 004, cognitive warfare at 005, observer limits at 006) was the README's old numbering and does not match these live folders; corrected here.

Caveats. The ANA-011 claim ledgers for papers 000-008 have not been audited against the papers and DAG, so treat each claim as unverified until checked; manuscripts 011-036 are additionally unverifiable because they are absent from the repository (see correction above). Where this file says "admitted", read "on terms": the word "admission" is retired in favour of "terms" (Jeremy, 2026-11-17). The sections below keep their 2026-11-01 wording until a rename pass.

## The conceptual spine

An actor has presentations: context-dependent ways of distinguishing possibilities.
An institution combines a family of presentations through admitted correspondence,
retention, comparison and rules for use. Those connections are substantive assumptions,
not consequences of putting records in one file.

Information concerns distinctions preserved by presentations. Knowledge in the finite
formal work is determination of a particular query under admitted hypotheses; a checked
derivation, a conditionally determined answer, a truthful observation and permission
to act differ. Agreement with reality requires a justified
target and adequate observation relations. A coherent institution can be wrong.

Wisdom remains a research question about policies: what to investigate and preserve,
when to demur, repair or act under uncertainty and limited resources. We have
components, not a derived definition or universal score for wisdom or intelligence.

Intelligence "sticks" when relevant, previously established capabilities survive time,
task changes and ordinary handoffs. It "grows" when new presentations extend what the
institution can determine correctly and usefully. Revision may properly remove warrant;
retaining an obsolete certainty is not success. These capabilities are measured against
named questions and tasks, not treated as an absolute property of an institution.

Cognitive warfare is deliberate interference with observations, correspondence,
provenance, attention, retention, or incentives for assertion and correction; similar
failures arise accidentally. Our experiments simulate failure mechanisms, not another
person's intent or an empirical theory of real conflict.

Economics supplies resource accounts for acquiring, checking, retaining and repairing
understanding, subordinate to which capabilities persist and improve.

Knowledge vocabulary: record possession, query determination, verifier acceptance,
evidence support, obligation discharge, correspondence and authorization are different
predicates. Fixed-model monotonic refinement is not institutional monotonicity after
model enlargement, withdrawal or changed rules.

## What the existing milestones contribute

Finite mathematics supplies query determination, task-relative compression and action
sufficiency; the institutional reference, independent checking, versioned custody and
the evidence/obligation/authority distinctions; native planning, a bounded execution
path. The economics and ranking studies expose costs and tradeoffs; their static
results do not demonstrate cumulative learning.

Genesis and Genesis-Ongoing supply scoped foundational results; PFP and LGGR, fidelity,
recovery and custody contracts within their hypotheses and licenses. Ownership and the
open Genesis-to-WDP and physical bridges are recorded in the crosswalk below; Anomalon
owns integrated runtime capabilities.

## Genesis-to-Reality dependency crosswalk

A connection is not a completed derivation.

| Connection / owner | Kind | Pin and admitted evidence | Remaining obligation |
|---|---|---|---|
| Genesis to actor presentations / 19L57G1 | conditional | [actor/institution source](https://github.com/dbccpage/19L57G1/tree/14d23a98830a4e6916b0e50810f0bc6ca17a05cf/research/actor_institution); admitted tables and factorization | Correspondence to an application; upstream proofs not rerun here |
| Genesis to WDP / finite QM | unresolved derivation | [finite-QM ledger](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/843f047a414c071dc74569640741a956c95f7dff/README.md); GAP_NO_DERIVATION and GEN-WDP obligations | Discharge upstream bridge obligations; do not recast as proved |
| Fixed observations to action sufficiency / this repo | derived, conditional on model | [finite theorem](research_core.md); complete finite tables, nonempty action carrier | Evidence admission and application adequacy |
| WDP query cost to institutional action cost / PFP, Anomalon | conditional extension | [PFP owner](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/adbc0a8e2ad0c3adb56dc58a0198136766347801/code/rust/core_wdp/src/observation_cost.rs); new native action terminal predicate | No equivalence between arbitrary action sets and pair-only query separation |
| Institutional reference to Anomalon | integration | engine base bade9746cbc3016145f32d27c29e03cdb2669003; local v2 native tests and source-bound receipts ([native boundary](institution.md#native-boundary)) | Deployment, authentication and broader engine validation |
| LGGR to scope/provenance discipline | imported | [institution monograph](https://github.com/dbccpage/local_green_global_red_lggr/tree/90d941cece517b55caf011a5524570e7507e97e4/papers/012_rsi/002_institutions_that_can_know) | Text attribution; PolyForm Noncommercial code cannot be treated as Apache |
| WDP to quantum physics / finite QM | conditional/imported | current finite-QM ledger above | Preserve declared scalar, probability, composition and dynamical assumptions; quantitative predictions required |
| Biology to WCGR / Adaptive Reasoning | analogy and research allocation | [assigned owner](https://github.com/dbccpage/theory_of_adaptive_reasoning/tree/37a38c6d03960c2c5beacdefb894de3a78c5592b); title-only README at pin | Tested mechanism, reachability/control model; no biological result inferred from reference solver |
| All specialist sources to Omega Codex | exposition integration | [assigned owner](https://github.com/dbccpage/omega_codex/tree/84038ed5d695d882bcb5494f085772eb507bc924); title-only README at pin | Source-backed exposition and explicit assumptions, not ownership transfer |

The [local cogwar application DAG](../../atlas/archive/005_cognitive_warfare_and_optimization/dag.md)
schedules curation, source-repair experiments and domain adapters; it is not a
replacement derivation graph. Upstream result/obligation ledgers remain canonical.
Consciousness, dreams, ontology and broad intelligence claims remain hypotheses with
separate empirical and philosophical obligations.

## The next falsifiable step

The [longitudinal experiment](../experiments/protocols/longitudinal_protocol.md)
([results](../experiments/longitudinal.md)) follows a small institution across new
actors, changing questions, withdrawal, disrupted correspondence and source error,
using the existing finite solver/checker and ledger custody. It compares raw-evidence
with latest-answer retention; a competent evidence-retaining checklist tests whether
the ledger adds any epistemic advantage (equal results are informative). It measures
which fixed queries remain determined and correct, which are lost through retention
policy, which capabilities appear, and how much repair is needed. A separate truth
adjudicator can expose a confidently wrong institution. Cost is recorded alongside,
without a composite winner.

The hypotheses can fail: retention may not help under some tasks or budgets; a simple
checklist may match the ledger; and all methods can fail when a trusted source is
wrong. A result about three bits is a mechanism demonstration, not a measurement of
human intelligence, biological learning, institutional welfare or real-world warfare.

Further integration or learning features should name the failure they address and
the measured capability they preserve or improve. Larger models, additional frameworks
and broad ontological claims are not the next milestone.

# Actors, intuition, institutions, and witnessed decisions

Research synthesis prepared for Jeremy H. Carroll, 2026-10-31: conditional mathematics,
synthetic reference implementation, and candidate empirical programme. AuthorityEffect: None.
Claim IDs in headings refer to the [claim ledger](claims.md).

## 1. A concrete institutional problem

A synthetic review board has three compatible models of an application. Its stipulated
rules permit `A(m1)={a,b}`, `A(m2)={b,c}`, and `A(m3)={a,c}`. A cheap receipt can make
the decision defensible without identifying which model describes the application.
Neither these permissions nor the receipt costs are measured institutional facts;
the board's mandate is a separate supplied policy.

We distinguish full model identification, identification of a specified query, and
selection of an action valid in every remaining model. These targets need different
amounts of evidence. Compatibility is always relative to an admitted model family;
it does not certify that the family contains the actual situation.

## 2. Typed presentations and non-reciprocity [ACT-01]

Write `O_(A<-B): C_A × X_B -> Y_(B|A)` for A's presentation of B. Context includes
policy, access, task, instrumentation, and history. `X_B` is an admitted latent state
space, not a witnessed object granted by notation. The reverse map
`O_(B<-A): C_B × X_A -> Y_(A|B)` has separately typed inputs and outputs.

In the synthetic permit office, both models give A the transcript
`public -> summary, audit -> detail`. M0 gives B `public -> u, audit -> u`;
M1 gives B `public -> u, audit -> v`. Thus both satisfy all forward evidence, but
the reverse query at `audit` differs. Any function of the forward transcript takes
the same value in both models, so cannot answer that reverse query correctly in both.
An independently supplied B-side `audit=v` receipt selects M1. An A-side
`public=summary` receipt leaves both. A coupling law could also exclude one model,
but would be a new premise needing justification. See [fixture](../../dag/derivations/presentation_evaluation/fixtures/presentations.json).

This proves elementary model-relative non-identifiability: observational equivalence
is not identity. The two models and contexts are enumerated only inside the toy model
and do not exhaust a real model family [erratum 2026-11-06: formerly
"presentation family"; see §10]. A changed presentation does not
demonstrate a changed subject; a displayed claim is evidence of display, not of its
content. No metaphysical or universal unknowability conclusion follows.

## 3. Task-relative sufficient compression [ACT-02, ACT-03]

Let P be finite, Q:P->D a total compression, U a nonempty action carrier, and
`A(p) ⊆ U` supplied permitted-action sets (possibly empty). The implementation uses
finite U and enumerated tables; permissions are stipulated normative premises.
For a deterministic total policy `a:D->U`:

`(exists a, forall p, a(Q(p)) in A(p))`
iff every **nonempty** fiber `Q^-1(d)` has nonempty intersection of its action sets.

**Complete proof.** If a exists, its value a(d) belongs to A(p) for every p in the
fiber, hence belongs to the intersection. Conversely, there are finitely many occupied
fibers. Choose one element from each nonempty intersection and assign it to that
fiber's label. Assign a fixed default element of U to unused labels. Then for each p,
the chosen value lies in A(p). If P is empty the condition is vacuous and the default
still gives a policy. Without nonempty U the unrestricted statement fails when P is
empty and D nonempty. Restricting D to Q(P) avoids the unused-label obligation.

For a query q:P->Y, a readout on Q(P) exists iff q is constant on every fiber.
**Proof.** Necessity follows from equal compressed inputs having equal readout outputs.
For sufficiency define the readout at d as q(p) for any p with Q(p)=d; constancy makes
this well-defined. A total readout on a larger D needs nonempty Y or an explicit
default. [Lean](../../lean4/Finite.lean) proves both total-map statements with nonempty
codomains; its general statement uses classical choice. The finite prose proof needs
only finitely many selections. The executable test compares the criterion with all
deterministic policies for 585 cases (0..3 inputs, two labels, two actions, all subsets).

A model-valid policy does not confer a mandate. `replay` receives the mandate from
the caller and refuses authorization when it is absent; a list of allowed action
names is a fixture, not an authentication or legal-authority implementation.

## 4. Pairwise checks miss a conflict [ACT-04]

For `{a,b}`, `{b,c}`, `{a,c}`, each pair intersects (at b, a, or c), but the triple
intersection is empty. The exact checker enumerates inclusion-minimal nonempty
subsets with empty intersection: conflict hyperedges. Here the sole edge is
`{m1,m2,m3}`. Checking only pairs incorrectly accepts the entire unresolved family.
Pairwise sufficiency requires an additional property of the admitted set family
(for example a proved 2-Helly property), and is not assumed here.

Decision regions `R_a={m:a in A(m)}` may overlap. Actionability means that the whole
compatible set lies in some R_a. This is directly related to established
[decision-region determination and hyperedge cutting](https://proceedings.mlr.press/v33/javdani14.html);
neither representation is claimed as an invention.

## 5. Finite witness acquisition [ACT-05, ACT-06]

Tests are deterministic total tables with strictly positive integer costs in declared
observation units. t1 costs 1 and returns `(0,1,1)` on `(m1,m2,m3)`; t2 costs 10 and
returns `(0,0,1)`. After t1 the family is `{m1}` or `{m2,m3}`, permitting a (or b)
or c respectively. Zero tests leave an empty common intersection. Thus optimal
worst-case action cost is exactly 1: an upper witness and a positive-cost lower bound.

For identification neither test alone suffices. If t1 is first, its outcome 1 needs
t2; if t2 is first, outcome 0 needs t1. Both paths cost 11, and using both tests
distinguishes all three states. This proves adaptive worst-case identification cost
11. Fixed sets (pay for every selected test, regardless of outcomes) also cost 1 and
11 respectively; the equality is incidental, and fixed and adaptive policies are distinct.

Let K be a nonempty compatible family and T the unused tests. Define V(K,T)=0 if
K has a common permitted action. Otherwise:

`V(K,T) = min informative t in T [c(t) + max nonempty outcomes o V(K_(t,o), T\{t})]`.

The minimum over no feasible tests is infinity, represented as an explicit no-solution
result, never a large numeric cost. For identity replace the terminal predicate by
`|K|=1`. Reusing deterministic tests cannot split K again; tests are forbidden to repeat
along a path. The maximum path observation cost must fit the requested integer budget.
The exact oracle computes the finite optimum then compares it with this budget. Its
CPU work is exponential and is **not** bounded by the observation budget; inputs are
capped at 12 models and 10 tests. No scalability claim is made.

**Why the recurrence is correct.** At a nonterminal node any successful policy must
eventually use an informative test; uninformative positive-cost tests can be deleted.
After its first informative test the worst child must be solved, giving the lower
bound in the recurrence. Attaching optimal child policies attains it. Induction on
the number of unused tests proves the claim and termination.

**Separate impossibility certificate.** Partition models by their complete signature
over every available test. If one such class has empty action intersection, no test
sequence can distinguish its members, so no valid action policy exists. Conversely,
if every full-signature class has a common action, acquiring all tests yields a policy.
The checker accepts a nonempty conflicting subset whose members have identical full
signatures as a sufficient certificate. This is relative to the declared witness
family, stationary model, and permission tables. New instruments may change it.

Outputs distinguish `certified` (a plan fits the budget), `unresolved_budget` (the
exact solver found the optimum above budget), and `impossible` (separate certificate).
Certification of a plan precedes the observations needed to select its actual leaf.
The independent checker replays every predicted outcome branch, cost, and residual;
it never calls the solver. It verifies feasibility and the reported tree cost, **not
the global optimality claim**. The exact fixture's lower-bound proof above and
exhaustive tests provide separate optimality evidence. A hash binds a fixture;
it does not authenticate an external measurement. Caller-supplied trusted journals
and fixtures are part of the checking boundary.

Expected cost requires a probability law over models and observations. Regret requires
a loss and comparator (such as an informed policy), and is not observation cost alone.
This oracle implements worst-case minimax, with no hidden prior or expected-loss claim.

## 6. Candidate economics of distinctions [ECON-01, ECON-02]

Consider a planner minimizing `C_acquire + C_verify + C_retain + C_delay + L_decision
+ C_appeal`, all converted into one declared unit, e.g. dollars per case over one year.
Hours require disclosed conversion rates; ethical constraints need not be monetized.
Constraints include evidential sufficiency, authorized actions, retention permission,
and a resource ceiling. Without a distribution use a worst-case objective over the
declared uncertainty set. Expected loss needs an explicit joint distribution over
states, signals, task changes, and costs; none is inferred from finite enumeration.

| Role | Acquisition / verification | Delay / error / appeal | Control / benefit / authority |
|---|---|---|---|
| Intake office | Pays collection and handling | May pay little error cost | Controls compression; saves handling cost; no final mandate |
| Applicant | Supplies receipts, may pay fees | Bears delay, denial, appeal | Benefits from correct decision; can challenge, cannot authorize |
| Reviewer | Pays verification | May bear correction costs | Evaluates retained evidence; authority is separately assigned |
| Institution | Pays storage and governance | May bear liability | Sets retention and mandate policy; planner objective differs from staff incentives |

A deterministic accounting example: retaining a receipt costs the intake office 2
units; discarding it saves those 2 but, on a stipulated later appeal, costs the
reviewer 8 to reacquire. Private savings shift cost to another party. If no appeal
occurs, or reacquisition costs 1, retention costs more overall. This is accounting,
not an equilibrium theorem. Any equilibrium claim must specify players, available
actions, private/public information, utilities, timing, and an equilibrium concept.

**Finite task switch.** States `(x,y)` range over `{0,1}²`. Two compressed records
(`x=0`, `x=1`) suffice for today's action `route-x`. Tomorrow's required `repair-y`
does not descend: each compressed record merges two incompatible actions. Retaining
the correctly linked y receipt repairs the loss. If tomorrow's task remains route-x,
the receipt has no decision benefit. If a future y-task occurs with stipulated
probability p, reacquisition costs 8, and retention costs 2 with negligible retrieval,
net expected saving is `8p-2`; retention is favorable only when p>1/4. This distribution
is a scenario assumption, not an observed frequency. See `task_switch()`.

| Candidate prediction | Test and measure | Counterexample / boundary |
|---|---|---|
| Compression lowers current cost but raises correction cost | Randomize record granularity in a synthetic queue; record handling and later repair units | Stable task, irrelevant discarded fields, or cheap reacquisition |
| Externalizing errors weakens acquisition incentives | Vary who pays declared error penalties at fixed evidence cost | Binding audit requirement or intrinsic accuracy preference |
| Task-relative acquisition beats identification | Compare exact costs at matched information and permissions | Singleton disjoint action sets force identification; shared global action costs zero |
| Task change invalidates compression | Recheck fibers under new action table | New task factors through the same record |

These are falsifiable programme targets, not findings about actual institutions.
Townsend, Sims, Blackwell, information design and mechanism design are background; [prior art](sources.md#prior-art-comparison) bounds the candidate contribution.

## 7. Intuition as a proposal mechanism [INT-01]

**WORKING HYPOTHESIS:** intuition can be modeled as a learned, compressed mechanism
ranking hypotheses, actions, or useful tests from incomplete context. It need not
expose every intermediate step to help. Proposal quality, calibration, acquisition
cost, decision quality, explanation quality, and authorization are separate outcomes.
A correct proposal can lack sufficient explanation; a persuasive account can be false.

Genesis's actor theory admits finite presentation tables and does not define
intelligence or intuition by them. This mechanism is an additional actor capability,
not a replacement definition. The existing wiki's fast-heuristic/System-1 discussion
motivates comparison, but its broader geometric and neurobiological claims are not
premises of this finite construction. 4E cognition supplies research questions about
body, environment, action, and external memory; this toy does not simulate those mechanisms.

The archived intuition experiment compares both uniform test permutations,
a cached t1-first ranking, evidence-directed selection, and cached ranking with an
independent all-compatible-model action check. It adds a deliberately misleading
t2-first ranking and shifts from overlapping permissions to singleton permissions.
Every method sees the same explicit tables and has a total cap of 16 abstract units:
initialization/cache preparation 1, ranking/selection the number of remaining tests,
proposal 1, optional check 1, plus the fixture observation prices. There is no training
dataset; cached ordering is stipulated, not learned performance. Tables are tiny;
these declared units are not wall-time measurements. Hidden identity is used only by
the observation oracle and adjudicator. All hidden models are reported, without a prior.

Unchecked proposals can fail after task shift. Checked versions retain every compatible
model and return unresolved when the remaining budget cannot validate the proposal;
a low heuristic score never becomes an impossibility certificate. This is a small
mechanism comparison, not a trained-model benchmark. Future tests should include
measured precomputation and training, held-out environments, calibration scores under
a declared distribution, blind explanation assessment, and realistic compute budgets.

The later [learned-ranking study](../experiments/ranking.md) implements a train-only
linear fit and isolated numeric proposer on structurally distinct held-out tasks.
Its 5,400 equal-cap trials compare fixed, cheapest-first and learned ordering, with
independent action checking, separate cost accounts and raw teacher-cost diagnostics.
Performance varies by task shift and budget; these results do not establish a theory
of biological intuition. Blind explanation assessment remains unimplemented.

## 8. Institutional knowledge and intelligence limits [INST-01]

Actor X observes x; actor Y observes y in the four-state example. Neither alone
determines parity `x xor y`, while the institution retaining both correctly linked
receipts does. Correspondence (that the two records concern the same case and context)
is an admitted rule, not supplied by aggregation. Discarding y loses parity; a constant
extraction is invariant but cannot answer a nonconstant query. Constants do factor
through every map, so lack of general discrimination does not forbid trivial tasks.

Acquisition, retention, correspondence, evaluation, and authorization are distinct.
A formal proof certifies a conditional theorem; it cannot supply a missing observation.
Even an arbitrarily powerful reasoner restricted to the same forward evidence and
uncoupled model family cannot distinguish ACT-01's two reverse answers. Additional
channels, interventions, or defensible restrictions can change that limit. This does
not establish that superintelligence is impossible.

Presentation control and provenance loss can make an institution act on an inadequate
compression. Defensive resilience means retaining relevant receipts, testing disputed
correspondence, exposing residuals, and enforcing mandate boundaries. Our examples
are synthetic; no claim about a particular person's intent or platform mechanism is used.

## 9. Adaptive reasoning and Omega

WCGR means **Witnessed Constraint-Guided Repair**: evidence-compatible models, active
tests, witnessed constraints, permitted repairs, and proposals for structural enlargement.
Keep syntactically imaginable configurations, constraint-satisfying states, reachable
trajectories, and epistemically compatible models separate. Unknown feasibility is
not witnessed impossibility. Levin's biology motivates questions; it does not establish
that planarians run WCGR software or search unconstrained combinatorial assignments.

The [versioned interface](institution.md#engine-contract-v1) assigns reference ownership here, adaptive
reasoning ownership to its specialist repository, and production capability to
Anomalon/Bolin, which IS the Omega Engine. Callable research code is not callable
engine integration. The [institutional milestone](institution.md) adds a
versioned local ledger, native action-set integration and synthetic computational
accounting. Realistic intuition, noisy evidence, retention optimization and
institutional field studies remain explicit work.

## 10. Erratum, 2026-11-06: "presentation family" renamed "model family"

§2 used "presentation family" for the set of possible presentations of one
subject, that is, the model-uncertainty set. The 19L57G1 research trees use the
same words for a different object: the finite list of presentations an
institution retains (`Q : List (Nat → Nat)`). This repository adopts the
[crosswalk](crosswalk_19l57g1.md), which takes the finite 19L57G1 definitions as
the core and reads the objects here as declared lifts:

- the model-uncertainty set of §2 is the carrier, a finite listed set of models
  or states, and is called the **model family**, as §1 already does;
- "presentation family" is kept for an institution's retained list of
  presentations, as in the [programme README](README.md);
- an actor with many presentations is read as a finite family `F` through its
  joint presentation; the two readings know the same claims (lemma L0,
  `Joint.knows_family_iff_joint`, proved in Lean in 19L57G1).

Only the wording of §2 changed. No claim, theorem, fixture or result here
changes. The proofs are in
[`research/institution_forces`](https://github.com/dbccpage/19L57G1/tree/main/research/institution_forces)
of 19L57G1, merged to its main branch on 2026-11-06 (pull request #298).

# Institutional vs actor perception divergence

Finite model, Lean statements and Rust residual checker. Prepared 2026-11-14.
AuthorityEffect: None. Conditional toy mathematics; no historical figure below is a
measurement made here.

**One line.** Same institution, two beliefs: engineers ~1/100, management ~1/100,000.
The model reproduces that 3-order gap from one mechanism (reclassification after
"successful" anomalies), shows every edge passes its local check while the top belief is
globally wrong (local green, global red), and proves no rule reading only the top report
can repair it: some state stays off by at least ⌈3/2⌉ = 2 orders of magnitude.

| Artefact | Path | Check |
|---|---|---|
| Lean statements, 15 theorems, no `sorry` | [`lean4/Divergence.lean`](../../lean4/Divergence.lean) | `lean lean4/Divergence.lean` |
| Rust crate, std-only, 12 tests | [`code/divergence`](../../code/divergence/src/lib.rs) | `cargo test --manifest-path code/divergence/Cargo.toml` |
| Challenger report (JSON) | [`bin/divergence.rs`](../../code/divergence/src/bin/divergence.rs) | `cargo run --manifest-path code/divergence/Cargo.toml --bin divergence` |

Both checks run in [the Rust repository verifier](../../code/rust/src/bin/verify_repository/main.rs).

## Assumptions

Every numeric table here is stipulated. Each is referenced by tag in code and proofs.

| Tag | Assumption | Why it matters |
|---|---|---|
| A0 | Source figures: Feynman's Appendix F gives ~1/100 (working engineers) to ~1/100,000 (management) for **loss of vehicle**, not O-ring failure specifically | The model uses the O-ring as the carrier of that overall gap |
| A1 | Pooled private evidence = worst case (max) over upstream actors' signals | Max is conservative; `Pool::Median`/`Min` give different gaps. Bayesian LLR pooling needs signal independence, which is not assumed |
| A2 | K = 4 severity levels: 0 none, 1 erosion, 2 blow-by, 3 cold-temperature blow-by | Coarse, ordinal |
| A3 | Belief map `E(s) = 5 − s` (log10 exponent: 0 ↦ 1/100,000, 3 ↦ 1/100); one map shared by all nodes | Calibrated to A0 endpoints; intermediate values arbitrary. Shared map isolates the channel as the only source of divergence |
| A4 | Residual = institutional exponent − pooled exponent; positive = institution believes it is safer | Log units keep everything integer |
| A5 | Institutions apply `reclass θ`: a level below θ is reported upward as 0 ("within experience base"); channels are identity unless stated | Bias is modelled as reclassification, not lying |
| A6 | After a flight observed at level `o` with no failure, `θ := max(θ, o + 1)` | Vaughan's mechanism; success treated as evidence of safety (Feynman's "Russian roulette") |
| A7 | Stylized record: STS-2 (1981) erosion = 1; STS-41B (1984) = 2; STS-51C (Jan 1985, 53°F) blow-by = 3 | Dates real, level assignments stylized |
| A8 | Kuran room thresholds `[0,0,3,3,4]` | Illustrative only; no historical threshold is known |

Not assumed: common priors, common knowledge of rules, rational expectations, any
continuous distribution. Everything is a finite table plus a fold.

## 1. Literature: formal cores

| Paper | Finite object | Assumed from nowhere | Measurable gap |
|---|---|---|---|
| Vaughan 1996, *The Challenger Launch Decision* | Sequence of anomaly → engineering analysis → "acceptable risk" → flight → expanded bounds. Not formal; formalized here as A6 | That no-failure flights are evidence; work-group and production cultures as given | Distance between design spec (no erosion) and accepted threshold θ_t |
| Kuran 1995, *Private Truths, Public Lies* (formal core in Kuran 1989, *Public Choice*) | Private preference x_i, public expression y_i ∈ {0,1}, threshold τ_i on observed public share; equilibrium = fixed point of share map | Threshold distribution; reputational utility; observability of share | Private minus public support (falsification); distance to tipping point |
| Crawford & Sobel 1982, *Econometrica* | State θ ~ U[0,1], sender bias b, quadratic loss. Equilibria are partitions; max cells N(b) = ⌈−½ + ½√(1 + 2/b)⌉ in the uniform-quadratic case | Common prior; b common knowledge; continuum state | Receiver residual variance; here: fiber spread of a coarsening channel |
| Bénabou 2013, *REStud* "Groupthink" | Agents in a joint project choose to process or deny a bad signal; anticipatory utility. Denial is a strategic complement when others' delusion hurts you ("mutually assured delusion"); multiple equilibria | Belief-based utility; memory technology; payoff structure | Collective posterior vs signal-implied posterior |
| Prendergast 1993, *AER* "Yes Men" | Worker gathers a signal, rewarded for matching the manager's signal; reports shade toward the manager's view | Evaluation by agreement; manager's signal correlated with truth | Report minus private signal (conformity bias) |
| Garicano 2000, *JPE* knowledge hierarchies | Problems drawn from a known distribution; lower layers solve common ones, pass exceptions upward at cost h; optimal knowledge sets are intervals | Problem distribution known; exceptions recognised as exceptions | Mass of problems wrongly absorbed as routine. **Normalization of deviance is exactly an exception reclassified as routine, so it never escalates** |
| Bikhchandani, Hirshleifer & Welch 1992, *JPE* | Binary state, binary signals of equal precision, sequential observed actions; cascade once revealed counts differ by 2 | Common prior; precision known; tie rule | Pooled private signals minus frozen public index (implemented: `bhw::run`) |

Common pattern: each paper has a finite (or finitely-parameterised) report map and
an aggregation rule, and its gap is information lost by the report map. That is the
object below.

## 2. The divergence object

Evidence states `S` (vectors of private signals), report map `report : S → R` (actors
through biased channels and institutions' rules), pooled belief `pooled : S → ℤ`, and an
institutional aggregation `agg : R → ℤ`.

```
residual(s) = agg(report(s)) − pooled(s)
```

**Zero-residual criterion** (`zero_residual_iff`). Some `agg` makes the residual zero
everywhere iff `report s = report t → pooled s = pooled t`. Pooled belief must be
constant on report fibers.

**Obstruction** (`collision_lower_bound`). If `report s = report t`, every `agg` satisfies
`|res s| + |res t| ≥ |pooled s − pooled t|`. So the worst-case residual is at least
⌈max fiber spread / 2⌉, and the midpoint rule attains it.

**LGGR reading.** Local: each edge's channel is order-preserving, never inflates severity,
and the receiver's θ equals the value its own record justifies. Global: the composite
report map has a collision fiber. The certificate is a pair of evidence states, the same
decoder-or-collision shape as LGGR's
[`descent.rs`](https://github.com/dbccpage/local_green_global_red_lggr/blob/main/code/rust/src/descent.rs).

## 3. Minimal model reproducing the Challenger gap

N = 3 actors (Boisjoly = 3, Thompson = 3, a third engineer = 0), K = 4, chain
`actors → Thiokol engineering → Thiokol management → MSFC SRB project → Level I/II`,
one threshold rule (A5, A6).

| After flights | θ | Level 3 reported as | Belief top | Pooled | Residual |
|---|---|---|---|---|---|
| none | 1 | 3 | 1/100 | 1/100 | 0 |
| STS-2 | 2 | 3 | 1/100 | 1/100 | 0 |
| + STS-41B | 3 | 3 | 1/100 | 1/100 | 0 |
| + STS-51C | 4 | **0** | **1/100,000** | 1/100 | **3** |

Engineering works from raw evidence (θ = 1), so its residual is 0. Every line node is
off by 3. All 6 edges are locally green. At the top, signals `(0,0,0)` and `(1,0,0)`
already collide (report 0, exponents 5 and 4). The fiber of report 0 spans exponents
2..5, so no rule reading the top report can do better than 2 orders of magnitude in
the worst case.

Normalization of deviance is the fold `θ_{t+1} = max(θ_t, o_t + 1)`. `theta_mono`:
it never decreases, so no flight record restores the stricter classification. Only an
outside reset (a new θ0, or a channel around the reclassifying node) does.

Kuran overlay, room `[0,0,3,3,4]`: public dissent stalls at 2, a falsification gap of 3
if all five privately doubt. One more actor with threshold 2 tips the room to 6/6
(`room_tips`). The minimum tipping intervention is computed by `kuran::tipping_gap`.

## 4. Formalization

**Lean** ([`Divergence.lean`](../../lean4/Divergence.lean), core only, Lean 4.35.0).

| Theorem | Statement | Kind |
|---|---|---|
| `zero_residual_iff` | ∃ agg, residual ≡ 0 ↔ pooled constant on report fibers | general |
| `collision_lower_bound` | shared report ⇒ total residual ≥ pooled gap | general |
| `theta_mono` | θ never decreases under any record | general |
| `kstep_mono`, `kstep_le` | Kuran step monotone and bounded by N | general |
| `drift`, `gap_by_prefix` | θ: 1,2,3,4; gap opens only at STS-51C | instance |
| `challenger_gap` | residual = 3 | instance |
| `no_drift_no_gap` | θ = 1 ⇒ residual 0 on all 64 states | instance |
| `gap_nonneg` | reclassification only hides severity (θ ≤ 5, all states) | instance |
| `local_green`, `global_red` | locally justified; no repairing aggregation exists | instance |
| `room_stalls`, `room_tips`, `falsification_gap` | Kuran overlay | instance |

Axioms: only `propext`, `Classical.choice`, `Quot.sound` (choice used only to build the
decoder in `zero_residual_iff`).

**Rust** ([`code/divergence`](../../code/divergence/src/lib.rs), std-only, no dependencies).
`Dag::validate` (ranges, acyclic, actors are sources), `evaluate`, `residuals`,
`local_checks`, `descent` (decoder or collision certificate by bounded enumeration,
`k^actors ≤ 2^22`), `irreducible` (⌈spread/2⌉), `normalize`, plus `kuran` and `bhw`
modules. Tests are pinned to the Lean statements by name.

**Prior formal economics (not exhaustively searched).** Isabelle/HOL has social choice
(Nipkow 2009, Arrow and Gibbard–Satterthwaite; Brandl, Brandt, Eberl & Geist 2018,
probabilistic social choice via SAT plus Isabelle). I found no Lean 4 or Rust
formalization of cheap talk, cascades, preference falsification or knowledge hierarchies.
Treat that as "assume little exists", not as a novelty claim.

**Owner repositories searched for reusable code (2026-11-14).** `theory_of_finite_quantum_mechanics`,
`omega_engine_archive`, `omega_codex`, `local_green_global_red_lggr`: **no economics crate
found** (path, Cargo name and `.rs` content search). At the time this search
recorded a local Python prototype. The Omega economics crate may live on
a local machine only. Reused: LGGR's decoder-or-collision pattern (concept, not code).

## 5. Mapping to the actors/institutions DAG

| DAG element | Model object | Residual attachment |
|---|---|---|
| Actor node | `Kind::Actor { signal }`: holds private evidence, source only | none (actors are the reference) |
| Institution node | `Kind::Institution { pool, theta, theta0, history }` | `Residual` per institution vs pooled evidence of its upstream actors |
| Edge | reporting channel `map: Level → Level` (bias, coarsening) | local check (green/red) |
| Institution record | `history` of observed levels | local check that θ is justified |
| Fiber collision | pair of upstream signal vectors | certificate on the node (global red) |

Feeding Omega: each institution emits `{node, report, pooled, institutional_exp, pooled_exp,
residual}` plus edge verdicts and an optional collision pair. The Rust binary prints exactly
that JSON. It is a candidate interface, not an integrated one.

## Open obligations

1. `cascade τ` is a fixed point of `kstep τ` in general (pigeonhole over a monotone
   sequence in `[0, N]`). Proven only for instances; the Rust loop checks it at runtime.
2. A general Lean DAG (`Fin n` nodes, acyclicity witness). Lean currently covers the
   chain; Rust covers arbitrary DAGs.
3. Calibrate A3 against the Rogers Commission record, or replace it with an ordinal-only
   statement (residual measured in levels, not exponents).
4. Crawford–Sobel partition bound and Garicano escalation cost as edge parameters.
5. Locate and reconcile the Omega economics crate if it exists outside GitHub.
