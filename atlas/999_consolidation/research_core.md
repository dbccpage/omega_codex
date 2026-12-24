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
