# Actors, intuition, institutions, and witnessed decisions

**Paper ID:** `ANA-006-COGOPS/006`
**AuthorityEffect:** None.
**Status:** Consolidation, 2026-12-27. Assembled from the `atlas/999_consolidation`
programme package (base main `dcf97bc1703a846237c51de9a7107deaf392af33`) after a
content-level census established that this material existed nowhere else in
`atlas/`. No new theorem, test, or execution is claimed by the consolidation;
every evidence status below is the status stated in the source documents and
is labelled as such. Claim IDs (ACT-*, ECON-*, INT-*, INST-*, GOV-*, REC-*,
LIM-*, INTG-*, INS-*, ENG-*, SYN-*, COM-*, ECO-*, LEARN-*, CW-DAG-*) are
defined in the companion claim ledger (`paper_claim_ledger.md`), carried over
from the package's `claims.md` without status changes.

**Consolidation map.** Part I is the package's canonical manuscript
(`research_core.md`, complete). Part II is the programme framing from
`can intelligence stick and grow.md` (conceptual spine, dependency crosswalk,
next falsifiable step; its link index is superseded by this paper's own
structure). Part III is the executable-institution record (`institution.md`,
complete, including its dated 2026-11-16 `wo_008` annotations). Appendix A is
the 19L57G1 crosswalk, Appendix B the derivation-unit taxonomy, Appendix C
the source-custody and prior-art record (`sources.md`, complete).

---

# Part I — Research core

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

---

# Part II — Programme framing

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

---

# Part III — Executable institutional reasoning

Status, 2026-10-31: local synthetic reference and separately tested Anomalon action-set
path. This page is the run guide, the engine contract, the delivery record and the
pre-publication review. Decisions are in the
[development review](../../atlas/archive/004_institutional_knowledge_and_witnessed_difference/README.md#11-development-review-and-decisions-2026-10-31); claim status is in
the [claim ledger](claims.md); connections are in the [programme crosswalk](README.md#genesis-to-reality-dependency-crosswalk).

Project Anomalon, codename Bolin, IS the Omega Engine, the integrated executable
reasoning system. Reference research does not imply production integration.

## What runs

```powershell
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin finite_decisions_demo
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin replay_reserve_obligations -- --check
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository --record evidence/institution-run
```

Verification is read-only unless a **new** record directory is named; existing receipts
are never overwritten. Frozen archives preserve source bytes; link validation covers
active Markdown paths and heading anchors, not archive links or remote URLs.

The demo starts with 121 compatible states (101 true, 20 false), retains a checked
total theorem, requests evidence about B, resolves positive and negative branches,
checks each receipt independently, and applies a local simulated mandate.
Counts are not probabilities. A hash binds bytes, not a truthful source.

## Public reference interface

Dated note, 2026-11-16 (wo_008): this section is the removed Python reference. Those modules were removed on 2026-11-15 in commit `9b6570f`. The bullets below are unchanged historical text. They are not a live implementation.

- `reserve_request()`: declared model, predicate, scope, checker, proof packet and local policy.
- `evaluate(request)`: deterministic receipt with separate proof, support, obligation and authorization fields.
- `institution_checker.check(trusted_request, receipt)`: independently enumerates and validates the submitted result; never calls its producer.
- `Ledger(initial)`, `append(kind, data)`, `Ledger.replay(initial, events, trusted_head)`: versioned JSON event chain.
- `compare(left, right, correspondence)`: admitted partial mapping, conflicts and unmatched witnesses.
- `retrospective_breach(obligation, discovery)`: explicit historical applicability/capability check, not fact discovery.

Registered reserve predicates are `both_nonnegative` and `total_threshold`.
Registered observations are `total`, `b`, and `b_nonnegative`.
No arbitrary supplied code or theorem is executed. The Lean adapter compiles the
repository-owned declarations, records source/toolchain/axioms, rejects additional
packet premises, and treats unavailable execution as unevaluated.

The CLI accepts `evaluate REQUEST.json`, `check REQUEST.json RECEIPT.json`,
`init REQUEST.json`, `replay INITIAL.json EVENTS.json TRUSTED_HEAD`, and
`append INITIAL.json EVENTS.json TRUSTED_HEAD KIND DATA.json`. Results go to stdout;
callers save JSON explicitly. `compare LEFT_BUNDLE.json RIGHT_BUNDLE.json MAPPING.json`
accepts the bundles emitted by init/replay/append. Use a separately trusted genesis
and head when replaying untrusted histories.

## Institutional lifecycle

Observation, withdrawal, supersession, waiver and revision change the presentation
version. Revisions may change the model, claim, scope, verifier or policy.
An unsupported verifier remains in history but cannot yield a checked evaluation.
Testimony and interpretation are retained separately from evaluation and authorization.
Each non-authorization event invalidates the cached evaluation; a fresh receiving
evaluation is necessary before authorization. New local IDs need no global registry.

An explicit waiver changes an open obligation to waived without adding evidence.
Evidence from another scope is rejected, opens a scope obligation and cannot discharge
the current evidence requirement. Inconsistent evidence never yields vacuous support.
Proof acceptance alone never determines the evidence verdict. Conversely, independent
finite evidence may support a claim even when an unrelated proof packet is rejected.

Roles, source identity and policy are caller-supplied, not authenticated identity
management. No external action occurs. A complete replacement history could be rehashed
by an attacker: custody requires an independently retained trusted head.

## Formal and experimental evidence

[Institution.lean](../../lean4/Institution.lean) proves the two-state ambiguity, impossibility
of a total-only exact readout, Boolean-observation sufficiency under Domain, and narrow
protocol non-promotion properties: eight new conditional declarations alongside the
original two finite declarations. These are mathematical models of the contract;
no verified refinement from Python or Rust into Lean is claimed.

The frozen [11-case suite](../../dag/derivations/institutional_decisions/fixtures/institution_cases.json) precedes comparison scoring.
The competent interval checklist and executable evaluator both obtain 2/2 supported,
2/2 refuted and 7/7 correct abstention outcomes, with 0/9 unsupported acceptances.
The deliberately bad proof-promotion baseline has 8/9 unsupported acceptances.
This establishes no superiority over the checklist. The ledger adds reproducible
receipts, lifecycle handling and automated enforcement. Additional raw metrics record
obligation accuracy, authorization, integrity detection and deterministic replay; the
wrong-actor, waiver, revision and checker-timeout boundaries have direct tests.

Dated note, 2026-11-16 (wo_008): both suites are named here. The paragraph above is the earlier Python comparison on `dag/derivations/institutional_decisions/fixtures/institution_cases.json` (2/2 supported, 2/2 refuted, 7/7 abstention, 0/9 unsupported acceptances). The reserve suite is the 11 cases of `dag/derivations/proof_knowledge_obligations/fixtures/cases.json`: checklist and executable 2 of 2 supported, 1 of 1 refuted, 8 of 8 abstained, 0 of 9 unsupported; proof promotion 8 of 9. Those reserve counts are what `replay_reserve_obligations --check` and `code/rust/tests/proof_obligations.rs` pin. The earlier Python set is not that suite.

The first accounting study covered all 121 states under three workflows, each correct
in 121/121 cases. Runtime, verification time and retained JSON bytes were measured
locally; observation units and payer allocations are stipulated; shared Lean preparation
is reported separately. This is not institutional field evidence or an incentive result.
The earlier `witnessed_decisions.economics` remains historical; the current
[controlled economics study](../experiments/economics.md) (2,178 raw trials, all methods
726/726 correct, repair and receipts adding measured work) supersedes it.

## Native boundary

Anomalon's `omega_wdp::action_observation` owns the new version-2 action-set algorithm.
A focused Rust host compiles that exact source, avoiding a full engine dependency build.
The P4 `plan_actions` method and cognitive-operation `ActionObservationRequest` invoke
solve and then a separate native check process; missing or stale binaries refuse.
The focused host is anomalon `omega_engine/crates_rs/omega_wdp_action_host/` (it compiles the owner by `#[path]`). Woland's contact with this repository is the [binding page](woland_binding.md).

The native contract accepts 1–12 states, at most 10 deterministic instruments, positive
integer costs capped at 1,000,000,000, an observation budget, a bounded compute limit,
per-state permitted action sets, and a nonempty context map. Empty state input is
inconsistent, and zero instruments are valid. Complete Bellman rows witness optimality
within this finite model. The shared engine CheckReceipt and custody issuer are reused;
all native outputs retain AuthorityEffect None. Native check replies bind both request
and certificate digests; a loss need not be stalled.

Legacy pair/query and distinct-image contracts retain their existing behavior; their
previously unexposed adapter paths are not silently replaced by this integer-cost v2
path. Native v2 supports bounded integer-cost finite tables, not every proposed
[v1 field](#engine-contract-v1). General rational prices, future-operation preservation,
authenticated mandates, and full engine deployment remain separate obligations.

## Engine contract v1

Status: this research-to-Anomalon v1 contract remains a future design. The implemented
v2 integer-cost action-set slice ([native boundary](#native-boundary)) has local native
caller tests; it does not implement every v1 field.

### Ownership and versions

This repository owns the institutional research reference, its action-set
fixtures, and its institutional economics and intuition hypotheses.
Theory of Adaptive Reasoning owns WCGR research, including search, observation
selection, reachability and control. Anomalon owns the production implementation and
future adapter; it must integrate these capabilities into the engine itself. Omega
Codex owns foundational exposition. Existing WDP query-completion owners and pinned
implementations are cited, not reassigned or forked by this contract.

Wire identifier: `institution-witness-decision/v1`. The following types specify a
future adapter; they are not claimed to be a deployed or fully validated wire API.
Breaking semantics requires v2; a receipt binds the exact request, schema, reference
version and source commits. No private engine source is copied here.

```text
DecisionRequestV1 {
  request_id: string; schema: literal "institution-witness-decision/v1";
  task_query: {kind: "action" | "identity" | "query", query_table?: map<ModelId,Value>};
  presentation_context: {observer: ActorId, subject: ActorId, policy_ref: string,
                         access_ref: string, task_ref: string, instrumentation_ref: string,
                         history_ref: string, direction: string};
  model_assumptions: list<{id: string, statement: string, source_ref: string,
                           status: "stipulated" | "externally_witnessed"}>;
  model_catalog: map<ModelId, ModelDefinition>;
  witness_catalog: map<TestId, {outcomes: map<ModelId,Value>, cost: PositiveInteger,
                                cost_unit: string, preconditions: list<ConstraintRef>}>;
  constraint_provenance: list<{constraint: string, source_ref: string, scope: string}>;
  admissible_actions: map<ModelId, list<ActionId>>;
  authority_policy: {policy_ref: string, principal: ActorId, mandate_ref?: string};
  budget: {path_observation_units: NonnegativeInteger, compute_limit: ResourceLimit};
  trusted_observations: list<ObservationReceiptRef>;
}
DecisionReceiptV1 {
  request_digest: string; assumptions_digest: string; schema: string;
  status: "certified_actionable" | "unresolved_budget" | "impossible_witness_family";
  chosen_test?: TestId; proposed_action?: ActionId; policy_tree?: Tree;
  rejected_alternatives: list<{id: string, reason: string,
                               kind: "heuristic_rank" | "witness_exclusion", evidence_ref?: string}>;
  residual_uncertainty: {compatible_models: list<ModelId>, unresolved_queries: list<string>,
                         model_completeness: "assumed" | "not_established"};
  impossibility_certificate?: IndistinguishableConflict;
  cost: {observation: NonnegativeInteger, verification: NonnegativeInteger,
         precomputation: NonnegativeInteger, unit: string};
  authorization: {status: "pending" | "denied" | "authorized", policy_ref: string};
  replay_reference: {request_ref: string, fixture_digest: string, journal_ref: string,
                     checker_version: string, source_commit: string};
}
```

A heuristic rank cannot exclude a compatible model. Constraint-satisfying states,
reachable trajectories, representable configurations and compatible models need
distinct types in a WCGR adapter. An empty family means inconsistent evidence/model
admission, not vacuous authority. A receipt reports unresolved obligations instead of
using an empty intersection or absent field as permission.

### Actual research API and checking boundary

`core.solve(fixture, budget, target="action"|"identity") -> dict` creates a version-1
policy receipt. `checker.check(fixture, receipt, budget, target)` independently checks
its tree or impossibility certificate. `checker.replay(fixture, receipt, journal,
mandate, budget, target)` follows caller-supplied observations and gates the leaf action.
`demo` calls these functions and has been run. The future contract's general query
mode, rich context objects, compute limits and authenticated mandates are not implemented.

Local receipts carry the fixture digest, full assumption list, budget, target, replay
command, and either a full policy with exact residual models or an impossibility subset.
Alternative tree branches retain possible outcomes; the intuition harness records
rejected proposals separately. Observation provenance in the toy is the literal
`synthetic-oracle-v1`; it is not a cryptographic identity. The checker trusts the
separately supplied fixture/journal and checks plan validity, not acquisition truth,
model completeness, global optimality, or a real-world mandate. Mutation tests cover
assumptions, prices, residuals, actions, missing branches, and budget changes.

### Historical v1 integration status

The table describes the original v1 milestone; the [native boundary](#native-boundary)
records the implemented v2 slice. Each cell means exactly its stated scope. “Checked”
means separate code-path replay, not a second human review. Source presence is not
execution evidence.

| Capability | Specified | Implemented | Independently checked | Integrated into Anomalon | Callable | Validated |
|---|---|---|---|---|---|---|
| Finite reference action policy | Yes | Python v1 | Tree/certificate replay and adversarial tests | No | Local `solve/check/replay` | Synthetic fixtures only |
| Fiber and query statements | Yes | Prose + Lean | Lean 4.35.0, named axiom census | No | Lean check command | Conditional mathematics only |
| Existing WDP query-cost code | Upstream source | Source found at pins | Not rerun here | Existing placement found; new capability unverified | Named functions present; not executed here | No new validation |
| Institutional action-set adapter | This v1 design | No | No | No | No | No |
| WCGR reachability/control adapter | Boundary only | No | No | No | No | No |
| Empirical intuition/economics | Agenda | Toy comparison/accounting only | Synthetic regression checks | No | Local illustration only | No institutional/biological validation |

Before advancing integration cells: agree authoritative production owner and version;
implement the overlapping-action terminal predicate without collapsing it to pairwise
query conflicts; bind context, constraints, costs and trusted observations; authenticate
mandates; expose a real engine entry point; replay these fixtures plus noisy/misspecified
and task-change controls through that entry point; retain exact source SHAs and execution
receipts. Production admission must explicitly handle resource exhaustion and observation
outcomes outside the model family.

## Delivery record

Dated delivery reports are historical snapshots; the [pre-publication review](#pre-publication-review)
gives the current findings.

### Reference v1: `codex/witnessed-decisions`, 2026-10-31

**Inspection.** The local checkout began at `6bec5916a2db5b4380f99f3ec7b40d60de8f9338`
(large README index, seven unrelated untracked Markdown files, left unchanged and
unstaged). Refreshed remote main `f335e1e9360f3b586aea1c96c28ba25bb5a630f2` held only
README, LICENSE and ignore rules; the branch starts there. Old and requested repository
names resolve to GitHub repository ID 1439211145. No applicable AGENTS.md, site, Python
or Lean project, or build configuration existed; the installed Lean toolchain allowed a
dependency-free two-theorem file without Lake or downloaded libraries. The wiki was
inspected at `7aca625c3b03e7d29b9d731f58085060750bf803`. The manuscript stayed canonical
in the [research core](research_core.md) (then `docs/research.md`); wiki additions are
navigation only. The historical README index is preserved in Git.

**Historical checks.** The recorded run used the following commands:

```powershell
& 'C:\Users\a343o\anaconda3\python.exe' -m unittest discover -s dag/derivations/institutional_decisions -p 'test_*.py' -v
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin finite_decisions_demo
& 'C:\Users\a343o\anaconda3\python.exe' -m witnessed_decisions.intuition
lean +leanprover/lean4:v4.35.0 lean4/Finite.lean
```

Results and input hashes: [verification.json](../../dag/derivations/publication_records/evidence/verification.json),
[test log](../../dag/derivations/publication_records/evidence/python-tests.txt), [demo](../../dag/derivations/publication_records/evidence/demo.json),
[comparison](../../dag/derivations/publication_records/evidence/intuition.json), [Lean output](../../dag/derivations/publication_records/evidence/lean.txt).
All **11 tests passed**, including **585** fiber-policy cases and **144** exhaustive
two-state comparisons against an independent closed-form optimum; a separate fixture
(adaptive cost 2, fixed cost 3) prevents conflating the objectives. The policy checker
does not invoke the solver and certifies conditional feasibility and cost; optimality
rests on the recurrence proof, fixture lower bounds and the exhaustive comparison.
Both Lean declarations reported exactly `propext`, `Classical.choice` and `Quot.sound`.
The intuition output has 36 enumerated runs: under the shifted singleton-action task the
cached baseline makes one incorrect proposal in three models, while the checked cached
version returns two unresolved cases and one valid proposal within the same cap. Uniform
ordering covers both permutations (six cases per environment), so raw counts need their
denominators; these are illustrations, not statistical generalization. The local-link
check covered target paths, not remote availability or rendered anchors. No hosted CI,
Rust/Cargo build, upstream Lean replay, engine integration, field study, biological
replication or public deployment was run.

**Environment.** Sandbox network calls failed; authorized elevated GitHub CLI reads
succeeded. The Windows `py` launcher could not start its Store interpreter; Python 3.10.9
at the explicit Anaconda path ran. A non-elevated branch write was denied by the sandbox;
authorized elevated creation succeeded. None were test failures or caused source changes.
An unrelated untracked `research/2026-10-31_proof_obligations_and_witnessed_difference/`
directory appeared and was left unstaged; staging used explicit owned paths.

**Metadata.** All six requested writes (description and topics on three repositories)
were rejected with HTTP 403 `Resource not accessible by personal access token`: the
account reports admin permission but the credential lacks the endpoint capability.
Nothing changed. [Requested payload](../../dag/derivations/publication_records/evidence/metadata-requested.json) and
[before/after/error receipt](../../dag/derivations/publication_records/evidence/metadata-result.json) are retained;
The retired metadata script attempted the change set, skipping
matching fields. This is an authorization failure, not an approval-review rejection;
README prose is not an About update. The target repository remained private, wiki
enabled, Pages absent, homepage `www.anomalon.com`; the other two remained public with
null homepages; permissions, merge settings and feature flags were unchanged.

**Delivery.**

- Implementation commit `4ceb3a192099dc6a8d019481548c5c16c9f47e5f` on
  `codex/witnessed-decisions`, pushed. Every source hash in `dag/derivations/publication_records/evidence/verification.json`
  matched `git show HEAD:path` (zero mismatches); the report/navigation receipt is a later
  documentation-only commit.
- [Draft PR #3](https://github.com/dbccpage/cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence/pull/3)
  targets `main` at `f335e1e9360f3b586aea1c96c28ba25bb5a630f2`; open, not merged, no hosted CI asserted.
- Wiki research route pushed at `ebf455859457412fb8a6a685b5fb97f236e6768e` and read back; only Home, sidebar
  and the new page changed, pinning the implementation commit and labelling the draft.
  [Patch](../../dag/derivations/publication_records/evidence/wiki-navigation.patch) and [receipt](../../dag/derivations/publication_records/evidence/wiki-result.json) retained.
  The published wiki pages were emptied on 2026-11-15. The route those pages pointed at is
  [paper 004](../../atlas/archive/004_institutional_knowledge_and_witnessed_difference/README.md)
  and the [research core](research_core.md).

Operations used: `git fetch origin`, `git ls-tree`, `git ls-remote`,
`git switch -c codex/witnessed-decisions origin/main`, explicit-path `git add`,
`git diff --cached --check`, `git commit`, `git push -u origin codex/witnessed-decisions`;
for the wiki, a temporary clone, three committed paths, push to master and `git ls-remote`.
Authenticated `gh api` read metadata, pins and raw sources; the GitHub connector created
the PR. The retired metadata script issued only PATCH description and PUT topics with
read-before/after snapshots. A final custody check corrected a transcription typo in the
LEVIN-001 hash against unchanged original bytes; the wiki then pinned source revision
`6047c917d944e8df241fc2b4c11811dc12727747`.

### Institutional milestone, 2026-10-31

The reference implements finite evidence admission and support, independent receipt
checking, scoped obligations and waivers, local simulated mandates, an append-only
institutional event history, partial correspondence, and revision/transfer handling.
The CLI emits inspectable JSON.

Anomalon's native action-set owner, focused host, P4 adapter and cognitive caller:
local commit `1019096787938db15c5127876a8c075b0ba33768` on `codex/institution-action-sets`
(legacy contracts intact). Six active wiki chapters and Home: local commit
`1a183b5903528f9c1efc418117946a7034f836f4` on `codex/institution-guidance`. Neither was
pushed at delivery. The original dirty checkout was preserved; work used the isolated
`codex/institution-ledger` worktree from main `41a64cd58f30f178e75a56a58a1606f295df8b1c`.
Source variants and the original communication note were byte-preserved in the then `research/archive`;
the communication note is now in [paper 004 sources](../../atlas/archive/004_institutional_knowledge_and_witnessed_difference/sources/dating_message_optimization_8_levels.original.md)
and the superseded variants remain in Git history.

Verification at delivery:

- 28 reference Python tests, including exhaustive finite-policy regressions.
- Original two Lean declarations plus eight institutional declarations; no sorryAx or custom axioms.
- 4 focused native Rust tests.
- 22 focused engine Python tests: new real native-caller checks plus legacy P4/wave2 regressions.
- Active local Markdown path/anchor checks and changed wiki navigation.
- Staged native source hashes matched the final source-verification manifest.

A broader P4/wave1/wave2 run passed 22 of 23 tests; the bounded-routing test needs the
unbuilt `evaluate_wdp_functionals` executable. No full-engine build/CI or deployment is
claimed; the focused host compiles the canonical owner source rather than replacing it.
Reference outputs: `dag/derivations/publication_records/evidence/institution-20261031-final/` (preceding capture
`dag/derivations/publication_records/evidence/institution-20261031/`). Native outputs and a real caller receipt: Anomalon's
`omega_engine/crates_rs/omega_wdp/action_host/evidence/`, final normalized-source test
binding in `final/`, preceding capture retained.

Dated note, 2026-11-16 (wo_008): anomalon commit `d9e518657` removed `omega_wdp/action_host/evidence/`, `evidence/review/` and `final/`. The delivery sentences above are unchanged.

The next experiment then specified, since run as the [learned-ranking study](../experiments/ranking.md):
isolate a proposal process from the oracle, freeze training and held-out task families,
charge preparation, check every action independently, and compare against exact
enumeration, uniform ordering and a competent checklist, keeping the cached-order demo labeled.

## Pre-publication review

Reviewed reference commit b615610e5fe7cd1b25eb78eae1bc4196b4ed9441,
Anomalon commit 1019096787938db15c5127876a8c075b0ba33768, and wiki
commit 1a183b5903528f9c1efc418117946a7034f836f4 (2026-10-31).

| Finding | Reproduction and correction |
|---|---|
| Receipt replay could accept a proof-checker outage | A forged supported receipt with a matching not_evaluated proof result was accepted. Replay now rejects unavailable proof evaluation, including ledger admission. |
| Python equality admitted numeric type substitutions | Boolean/float witness coordinates compared equal to integer states; Boolean sequence numbers could match integer event indices. Witnesses now require exact integer types and event replay compares canonical digests. |
| Malformed nested records could crash replay | A list in counts reached .values(). Receipt and request record shapes now fail closed; malformed inputs produce diagnostic outcomes. |
| Missing historical fields could establish a breach | Missing role, snapshot and time compared as None == None. Complete string correspondence and nonnegative integer event ticks are now required. |
| Produced receipts aliased caller data | Mutating request scope/state after evaluation could mutate the receipt. The producer now returns an independent snapshot. |
| Native loss metadata overstated stalling | No winning policy does not imply no refining observation. The native checker reports whether a strictly refining initial observation exists. |
| Native protocol/caller failures escaped typed refusals | Non-object replies, malformed action payloads and an invalid legacy refusal enum could raise exceptions. They now return typed refusals; duplicate/nonfinite replies and duplicate nested native request keys are rejected. |
| Native acceptance lacked explicit response binding | Check replies now carry exact request and certificate digests, validated before the engine CheckReceipt is constructed. |
| Wiki navigation contradicted revised teaching | Home and sidebar still promoted withdrawn geometry, ratio and personal-case claims. Active navigation now reflects the revised chapters; catalogues are labeled historical. |

The source-manifest check also detects newly added source files instead of checking
only the previously recorded names. Historical receipts and source archives were
retained unchanged.

**Validation.** The reviewed reference passes 33 Python tests, both original Lean
declarations and eight institutional declarations, the 11-case comparison, the
121-state accounting study, and active Markdown links/anchors; receipts are under
`dag/derivations/publication_records/evidence/review-20261031/`. The reviewed native slice passes 6 Rust tests and 27 Python
caller/legacy tests; receipts are in Anomalon's
`omega_engine/crates_rs/omega_wdp/action_host/evidence/review/`. The focused host uses
the same owner source exported by omega_wdp; this is not a full-workspace build or
hosted-CI result.

Dated note, 2026-11-16 (wo_008): anomalon commit `d9e518657` removed `omega_wdp/action_host/evidence/`, `evidence/review/` and `final/`. The validation paragraph above is unchanged.

**Publication.** The user authorized two separate PRs and publication of the corrected
wiki. Reference and native branches target their existing main branches; the wiki
publishes by fast-forward to its existing master. PR opening does not merge either code branch.

## Remaining obligations

- The separate wave1 routing test still requires the unrelated evaluate_wdp_functionals executable; no full-engine pass is claimed.
- Roles, policy, observation sources and correspondence are trusted local configuration (see [lifecycle](#institutional-lifecycle)).
- The native integration covers action-set planning/checking, not deployment of the complete institutional ledger.
- Compute admission units count subset/instrument slots; they are not a CPU-time upper bound. A separate process timeout bounds native execution.
- Synthetic runtime/storage measurements do not establish institutional or biological effects; verdict accuracy and Lean-refinement limits are stated under [formal and experimental evidence](#formal-and-experimental-evidence).
- Historical corpus catalogues have not undergone a fresh claim-by-claim scientific or source-availability audit.
- Real institutions need measured costs, reliable observations, justified model admission, correspondence, authenticated mandates, appeal policies and external validation. The v1 intuition comparison uses cached orders and stipulated cost units, not learned biological inference. Expected-cost objectives need distributions; equilibrium claims need games. Noise, changing contexts, model enlargement, production adapters and independent external review remain future work. Neither terminology nor this finite implementation establishes novelty.
- Learning, biology, consciousness, quantum ontology and the upstream Genesis-to-WDP bridge retain their separately stated obligations.

---

# Appendix A — Crosswalk to the 19L57G1 finite core

AuthorityEffect: None. 2026-11-06.

This repository and [19L57G1](https://github.com/dbccpage/19L57G1) use eight
words for different objects. The table settles them. The rule adopted: **the
finite 19L57G1 definitions are the core, and each object here is read as a
declared lift**, which must name its finite carrier before it is used. The
table is a reading, not a derivation of either repository from the other and
not a proved bridge, except where a row names a theorem.

19L57G1 bars external citation inside its own files, so this table lives here
and 19L57G1 does not link back. Lean names below are declarations of
`research/institution_forces` (IF-*) and `research/actor_institution` (AI-*)
in 19L57G1.

| Term | 19L57G1 core (Lean) | Object here, read as a lift | Obligation and where it stands |
|---|---|---|---|
| carrier | a finite list `D : List Nat` of cases or states | the admitted latent state space and the compatible-model set, restricted to a finite listed set | each use here names its finite carrier; an unbounded state space is not admitted. Open on this side. |
| presentation | `p : Nat → Nat` read only on `D`, that is a finite table `D → Nat` | a context-indexed presentation map with a finite context set becomes the finite family of its sections, one table per context | none: a definition. `Nat → Nat` is metatheory; only the table on `D` is internal. |
| actor | one presentation | an actor with many presentations becomes a finite family `F` read through its joint presentation `pQ D F` | **L0, proved**: `Joint.knows_family_iff_joint` (IF-00). The two readings know the same. |
| institution | `Q : List (Nat → Nat)`, a finite list of seats | the ledger institution is `Q` together with correspondence admissions, a retention policy, lifecycle events and a mandate, which are not objects in 19L57G1 | consistent with "an institution is a kind of actor", because `pQ D Q` is a presentation (L0). The added fields are this repository's. |
| presentation family | the institution's seat list `Q` | this repository used the name for its model-uncertainty set, which is the carrier `D` (or its set of tables), not `Q` | **renamed here: presentation family (model-uncertainty set) → model family**, see [research core §10](research_core.md). "Presentation family" is kept for `Q`. |
| fiber | a signature class of `pQ D Q` in `D` | the preimage of a compression over arbitrary types | the two fiber theorems here use the choice principle over arbitrary types; they need a constructive restatement over lists before 19L57G1 can import them. Not done. |
| knowledge, information | `Knows` (factoring through `pQ`); `classCount` | prose definitions | none beyond the renaming above. Separation redundancy (IF-01) is the robustness count added in 19L57G1. |
| authorization | `Rule`, constrained by the admission `ScopedSound` (AI-13) | "evaluated and mandated", with the mandate supplied from outside | keep both, as separate fields: `ScopedSound` is a soundness admission and the mandate is a jurisdiction grant. `ScopedSound` is **unpriced** and recorded so (IF-17o). |

## A correction to an earlier summary

`pQ_exact` says the institution separates exactly the *pairs* that some seat
separates. It does not say the institution knows only what some seat knows:
`Inst.exceeds_iff` and `institution_exceeds_members` prove the opposite, and
lemma L3 (IF-13) shows that ballots can lose exactly that excess.

---

# Appendix B — Derivation-unit taxonomy

The research archive is evidence, not a queue of derivations.  A derivation
unit is the smallest reusable result package: one theorem, lemma, hypothesis,
compressed invariant, or algorithmic result together with the definitions,
conditions, proof obligations, and executable checks that establish its stated
scope.  Splitting its prose into clauses does not create more derivations.

The source-group catalogue classifies original source statements, before they
were divided into claim-ledger clauses.  Its classes are deliberately distinct
from truth and from adoption by a consumer.

| Class | Meaning | Treatment |
| --- | --- | --- |
| `derivation_candidate` | The source names or states a theorem-like result, invariant, formal relation, bound, or algorithmic compression. | Consolidate into a named derivation only when a current consumer needs it. |
| `model_contract` | Definitions, assumptions, domains, interfaces, scope conditions, or admitted inputs. | Keep with the consuming derivation as a contract, not as a derivation of its own. |
| `executable_evidence` | Test, replay, fixture, experiment, checker, benchmark, or recorded run. | Attach as evidence to a result.  It does not itself establish a theorem. |
| `literature_scope` | Citation, comparison, external-result summary, or scope caveat. | Preserve provenance.  Do not import its result without a bounded bridge. |
| `archive_administration` | Versioning, release, tooling, licensing, build, path, or archival information. | Keep searchable outside the active derivation queue. |
| `expository_context` | Motivation, interpretation, narrative, informal explanation, or text too weakly structured for another class. | Keep as archive context.  It becomes active only after a consumer identifies a precise proposition. |

The catalogue is a deterministic, conservative first pass.  Its label means
only that the source text has the indicated shape.  It is not a proof,
scientific endorsement, or integration decision.  A group may be promoted to
a named derivation only with a compressed statement, explicit conditions,
dependencies, and evidence appropriate to its consumer.

This repository's reference implementation is at
`code/rust/src/bin/classify_derivation_units`. It takes a compatible DAG JSON
and an output path, or defaults to this repository's DAG and catalogue:

```text
cargo run --locked --manifest-path code/rust/Cargo.toml --bin classify_derivation_units
```

The output is [the source-group catalogue](../../dag/derivation_unit_catalogue.json).
The Atlas verifier regenerates the expected rows from the current DAG and
compares each source unit, member ID list, classification, and evidence field.
It also checks the catalogue totals against the taxonomy metadata in the DAG.
Other repositories may implement the same six classes in their native DAG
tooling. Their catalogue must retain the original-unit ID, member claim IDs,
classification, classifier signals, source types, and direct DAG-link count.

---

# Appendix C — Source custody and prior-art comparison

Inspected 2026-10-31. This map records source custody, not a fresh validation of all
upstream results. No upstream source code or manuscript is copied into this package.
The new synthesis is attributed to the supplied research programme of Jeremy H. Carroll;
implementation and editorial synthesis were prepared with Codex assistance.

## Supplied working notes

All four requested notes were available as untracked files for the October 31 review.
Their original bytes and the original proof and obligations MVP are now held with [Paper 012](../../atlas/archive/012_witnessed_constraint_guided_repair/readme.md#source-custody).
The hashes identify source bytes. The institutional manuscript uses synthetic examples.
The October 31 review did not independently access the notes' ChatGPT Library references.

| ID | Local source filename | SHA-256 |
|---|---|---|
| ORPNI-001 | [atlas/archive/012_witnessed_constraint_guided_repair/sources/observer_relative_presentation_nonidentifiability_2026-10-30.md](../../atlas/archive/012_witnessed_constraint_guided_repair/sources/observer_relative_presentation_nonidentifiability_2026-10-30.md) | `9018e568566a9fb28e6e52a6b8b0aa88fee2dc29a00bb3a02ce149f948c9257a` |
| ORPNI-002 | `ORPNI-002_contextual_presentations_invariance_institutions_2026-10-30.md` | `fb7ca0e02503d9475e916fbef83cb3278cfbc9548acbf992d349c171bd9dd6cf` |
| LEVIN-001 | `LEVIN-001_witnessed_constraint_repair_genesis_agentic_ai_2026-10-30.md` | `26ac4ed89a046a348bd478e94f033bd38ec25fbd50077fcd316cb2067bc09088` |
| LEVIN-002 | `LEVIN-002_wcgr_constraint_aware_tree_search_control_2026-10-30.md` | `7edb01d6ea3fcbdad44215a831b264acfa75e9d100347d7c32ff85af71305a66` |

ORPNI supplies separate observation directions, the constant-map negative control,
and institutional compression. LEVIN supplies WCGR interface and witness discipline.
The total-policy theorem now explicitly adds a nonempty action carrier to cover unused
labels. Personal observations are not republished or promoted to institutional facts.

## Pinned repository map

| ID / authoritative owner | Pinned source inspected | Reuse and limit |
|---|---|---|
| GEN / Genesis | [`research/actor_institution/README.md`](https://github.com/dbccpage/19L57G1/blob/45bb09864f9b52ed5ecf66e977ca81f0ed623de7/research/actor_institution/README.md) | Admitted presentations, factorization-based knowledge, joint knowledge, correspondence, residuals and authority; source reports proofs, not rerun here. Apache-2.0 repository. |
| LGGR | [`papers/012_rsi/002_institutions_that_can_know/README.md`](https://github.com/dbccpage/local_green_global_red_lggr/blob/90d941cece517b55caf011a5524570e7507e97e4/papers/012_rsi/002_institutions_that_can_know/README.md) | Recovery, side information, institutional reasoning and scope fences. Package text CC BY 4.0, code/Lean PolyForm Noncommercial 1.0.0 despite repository-level Apache metadata; link only, no code transplant. |
| PFP | [`code/rust/core_wdp/src/observation_cost.rs`](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/adbc0a8e2ad0c3adb56dc58a0198136766347801/code/rust/core_wdp/src/observation_cost.rs) | Fixed weighted hitting-set and adaptive minimax query-completion interfaces, full-table independent verification. Read source, no Rust build. Apache-2.0 repository. |
| FQM | [`code/rust/src/wdp/observation_cost.rs`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/86d8ccb0446e09ded828abd2a8ce5164b0a3aa51/code/rust/src/wdp/observation_cost.rs) | `ObservationInstance`, `solve`, `verify_certificate_json` located. WDP/projection research remains here; no quantum behavior attributed to our epistemic filter. Apache-2.0 repository. |
| ENG / Anomalon | [`omega_engine/crates_rs/omega_wdp/src/observation_cost.rs`](https://github.com/dbccpage/anomalon/blob/bade9746cbc3016145f32d27c29e03cdb2669003/omega_engine/crates_rs/omega_wdp/src/observation_cost.rs) | Same named fixed/adaptive query-cost interface found; new action-set capability not invoked through it. Recursive tree response truncated: selected path presence confirmed, whole-repository absence claims prohibited. No engine code copied. |
| Omega Codex | [`README.md`](https://github.com/dbccpage/omega_codex/blob/84038ed5d695d882bcb5494f085772eb507bc924/README.md) | Title-only at pin; programme ownership comes from the task, not a claim of implemented exposition. |
| Adaptive Reasoning | [`README.md`](https://github.com/dbccpage/theory_of_adaptive_reasoning/blob/37a38c6d03960c2c5beacdefb894de3a78c5592b/README.md) | Title-only at pin; WCGR ownership is the requested programme allocation, not implemented search inferred from README. |

The first six inspected recursive source trees other than Anomalon's reported
`truncated=false`. Source access succeeded for all named repositories; no inaccessible
source content was invented. The expensive upstream build/test layers were not run.

The existing query-cost implementation stops when a single-valued query is constant
and covers pairs with differing query values. Our stopping rule allows overlapping
action sets and needs higher-order conflicts. A fixed arbitrary action label per
model would change the problem. We reuse the established recurrence mathematically
and provide an independently authored Python reference for the changed terminal
predicate, rather than misrepresenting the existing Rust API as already supporting it.
Ownership and future adapter obligations are in [contract v1](institution.md#engine-contract-v1).

## Wiki and actor-theory reconciliation

Wiki `master` was inspected at `7aca625c3b03e7d29b9d731f58085060750bf803`:
33 pages, including Home, sidebar, a 4E/5E textbook, corpus catalogues, and governance.
Home, sidebar, syllabus, and the foundations chapter informed navigation and terminology.
The new route is additive. No existing biological, geometric, corpus-count, or operational
claim is independently certified by the finite demo. In particular, fast-heuristic
language is compatible with a proposed ranking mechanism without equating it to
neurobiology or treating a disagreement as a cohomology theorem.

Genesis calls its actor presentations admitted functions/tables and reserves stronger
meanings of knowledge, truth, wisdom, and intelligence. Our `query_sufficient` uses
determination in that scoped sense. Action sufficiency is a different predicate;
intuition is a proposed extra mechanism. No Genesis definition is silently replaced.

## Prior-art comparison

Primary papers, author repositories, publisher records, and the PMLR proceedings were
consulted. This is a focused comparison, not an exhaustive novelty search.

| ID / bibliographic source | Established background | Relationship and remaining obligation |
|---|---|---|
| BLACK: David Blackwell (1953), *Equivalent Comparisons of Experiments*, Annals of Mathematical Statistics 24(2), 265–272. [DOI/publisher](https://doi.org/10.1214/aoms/1177729032) | Comparison of experiments by decision performance; statistical decision-theoretic sufficiency | Our deterministic task-specific compression is narrower than experiment comparison across decision problems. Publisher content retrieval was limited; no new Blackwell theorem claimed. |
| TOW: Robert M. Townsend (1979), *Optimal Contracts and Competitive Markets with Costly State Verification*, Journal of Economic Theory 21(2), 265–293. [Author record](https://www.robertmtownsend.net/content/optimal-contracts-and-competitive-markets-costly-state-verification), [DOI](https://doi.org/10.1016/0022-0531(79)90031-0) | Verification costs enter contract and incentive design | Explicit payer allocations belong to established information economics; our accounting example supplies neither an optimal contract nor an equilibrium. |
| SIMS: Christopher A. Sims (2003), *Implications of Rational Inattention*, Journal of Monetary Economics 50(3), 665–690. [Author institution](https://collaborate.princeton.edu/en/publications/implications-of-rational-inattention/), [DOI](https://doi.org/10.1016/S0304-3932(03)00029-1) | Information-processing capacity constrains decisions | Our discrete priced witness catalog is not a Shannon-capacity model. Connecting them requires explicit distributions and processing assumptions. |
| KG: Emir Kamenica and Matthew Gentzkow (2011), *Bayesian Persuasion*, AER 101(6), 2590–2615. [Author PDF](https://web.stanford.edu/~gentzkow/research/BayesianPersuasion.pdf) | Strategic choice of information affects receiver action | Presentation control is related to information design; a strategic institutional model still needs sender/receiver utilities and beliefs. |
| MYERSON: Roger B. Myerson (1981), *Optimal Auction Design*, Mathematics of Operations Research 6(1), 58–73. [Publisher](https://pubsonline.informs.org/doi/10.1287/moor.6.1.58) | Mechanism design under private information and incentive constraints | A planner objective alone is not an incentive-compatible mechanism. No auction or equilibrium result is transferred to our fixture. |
| SIMON: Herbert A. Simon (1955), *A Behavioral Model of Rational Choice*, QJE 69(1), 99–118. [Publisher record](https://academic.oup.com/qje/article-abstract/69/1/99/1919737), [Author archive](https://findingaids.library.cmu.edu/repositories/2/archival_objects/22587) | Bounded rational choice | Resource accounting is antecedent, not a new theory of intuition. Full publisher text was not accessible; no detailed biological claims are inferred. |
| JAV: Shervin Javdani, Yuxin Chen, Amin Karbasi, Andreas Krause, J. Andrew Bagnell, Siddhartha Srinivasa (2014), *Near Optimal Bayesian Active Learning for Decision Making*, AISTATS, PMLR 33, 430–438. [Proceedings and paper](https://proceedings.mlr.press/v33/javdani14.html) | Overlapping decision regions and hyperedge-cutting active learning | Direct prior art for deciding without identification. Our tiny exact worst-case oracle is not their Bayesian approximation algorithm; its novelty is not the hypergraph representation. |
| LAV: Steven M. LaValle (2006), *Planning Algorithms*, chapter 12, Planning Under Sensing Uncertainty. [Author text](https://msl.cs.uiuc.edu/planning/ch12.pdf) | Information states, sensing uncertainty, and planning | WCGR must keep compatible-model filtering separate from physical reachability; a tested transition model and horizon are still owed. |
| CEGAR: Edmund Clarke, Orna Grumberg, Somesh Jha, Yuan Lu, Helmut Veith (2000), *Counterexample-guided Abstraction Refinement*, CAV, LNCS 1855, 154–169. [Paper](https://web.stanford.edu/class/cs357/cegar.pdf) | Abstraction refinement using counterexamples | Proposed WCGR structural enlargement is related, but cannot inherit soundness without its own abstraction relation and admissible repair semantics. |

Candidate contribution: a specific institutional model joining payer allocation,
provenance retention, task changes, evidence acquisition, residual reporting, and
authority. It needs a precise new result or independently supported measurement
beyond this finite reference. Terminology, formalization, and synthesis alone do not
establish originality. Biological claims in LEVIN remain motivation and were not
revalidated in this implementation.
