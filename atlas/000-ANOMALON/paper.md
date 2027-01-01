# Anomalon

**AuthorityEffect:** None. **Version:** 1.20 (2027-01-01), ANM-191 to ANM-209 added: when greedy acquisition is optimal
(`GreedyAcquisition.lean`) and quantitative duality for rule systems (`QuantitativeDuality.lean`), both read from
source at main `cfd7a26fcd4b3867f1334e9eefdf41f464832a76` and not built for this update. ANM-209's proof was completed on 2027-01-01
(PR #1994, merged); see the verification fence in the ledger.
**Records:** [claim ledger](paper_claim_ledger.md) · [change log](paper_change_log.md) · [audit](docs/audit_001.md) and [repairs](docs/audit_002.md) · [third audit](docs/audit_003.md)

## The question

How can a system learn, from its own failures, which distinctions a demand
forces it to make and which its present way of asking has imposed?

Start with a demand and a presentation. A **report** is what one reading of the
presentation makes available. **Terms** are what must hold between the parties
for a result to count: what may be used and what each party can check. A reader,
a persistent object, a comparison or a common space can each supply part of the
answer without saying so. The system owes an account of where it came from.

Everything below is finite or states its carrier. ‡ marks a claim that is
stated but not proved.

## 1. What a report can answer

A report suffices exactly when the cases it cannot tell apart share an
acceptable answer ([ANM-049](paper_claim_ledger.md#anm-049)). When it does not and each case has one right answer, a tag
repairs it exactly when conflicting presentations get different tags ([ANM-050](paper_claim_ledger.md#anm-050)). In general the
fewest tags is the chromatic number of a conflict hypergraph ([ANM-122](paper_claim_ledger.md#anm-122)). Agreement in pairs is
not agreement altogether ([ANM-051](paper_claim_ledger.md#anm-051)), and repairs can work only as a group
([ANM-052](paper_claim_ledger.md#anm-052)). Invariant reports factor through orbit labels ([ANM-054](paper_claim_ledger.md#anm-054)). A closed
language can leave a distinction only an outside context sees ([ANM-055](paper_claim_ledger.md#anm-055)).

## 2. Obstruction and repair

When a goal survives adding capabilities, failure is described by minimal
obstructions, and success means hitting all of them ([ANM-004](paper_claim_ledger.md#anm-004), [ANM-005](paper_claim_ledger.md#anm-005), [ANM-006](paper_claim_ledger.md#anm-006)).
Search by counterexample finds a cheapest repair or reports that none exists ([ANM-007](paper_claim_ledger.md#anm-007), [ANM-009](paper_claim_ledger.md#anm-009)). Without that
monotonicity, obstructions both require and forbid ([ANM-010](paper_claim_ledger.md#anm-010), [ANM-056](paper_claim_ledger.md#anm-056)). The strength of the
obstruction picture under score errors has a sharp radius ([ANM-123](paper_claim_ledger.md#anm-123)). Failures
carry certificates ([ANM-057](paper_claim_ledger.md#anm-057), [ANM-058](paper_claim_ledger.md#anm-058)). Hitting every obstruction of a goal that leaves out the protected
states does not give a repair that keeps them ([ANM-066](paper_claim_ledger.md#anm-066), [ANM-064](paper_claim_ledger.md#anm-064), [ANM-065](paper_claim_ledger.md#anm-065)), and when repairs undo
one another's results, it can happen that no order works ([ANM-067](paper_claim_ledger.md#anm-067)). For reachability every obstruction after a new
capability was one before, but a different one can become minimal. A goal that is not monotone can lose a success by gaining a capability ([ANM-066](paper_claim_ledger.md#anm-066)). Every finite obstruction family is realized by a smallest
assignment space ([ANM-062](paper_claim_ledger.md#anm-062), [ANM-063](paper_claim_ledger.md#anm-063)).
A goal that is not monotone is still made of monotone ones. It has no chain of m steps that alternates between success
and failure exactly when it is A₀ − A₁ + A₂ − ··· for m nested upward-closed sets, and the layers read off the chains are
the least such list ([ANM-144](paper_claim_ledger.md#anm-144)). On a finite set the depth is computed, negation moves it by at most one, and success
means hitting the blockers of one layer but not of the next ([ANM-145](paper_claim_ledger.md#anm-145)).

**Greedy acquisition.** Fix a family L of buildable states and an exact rational weight for each capability.
Greedy starts from the empty state and repeatedly adds a cheapest capability that keeps the state in L.
The language of the development — accessibility, completeness, the sum and bottleneck objectives, and the
exchange properties below — is [ANM-191](paper_claim_ledger.md#anm-191). When L is closed under subsets and contains the empty state, greedy is
optimal for every weight exactly when L has the matroid exchange property ([ANM-192](paper_claim_ledger.md#anm-192)). Without subset
closure the standing hypothesis is accessibility: every nonempty state can lose a capability and stay in L.
Then greedy is optimal for every weight exactly under strong exchange, the same holds for nonnegative
weights, and optimality for {0, 1} weights already gives optimality for all weights ([ANM-193](paper_claim_ledger.md#anm-193)). For the
bottleneck objective — the largest single weight in the final state — greedy is optimal exactly under a
bottleneck augmentation property, for arbitrary, nonnegative and {0, 1} weights alike ([ANM-194](paper_claim_ledger.md#anm-194)).
That property is weaker than strong exchange: strong exchange implies it, it forces all complete states
to have the same size, and on hereditary families it is the matroid exchange property again ([ANM-195](paper_claim_ledger.md#anm-195)).

**Greedy removal.** An upward-closed goal is described by its minimal obstructions, the sets a successful
state must hit. Removing capabilities greedily from the full state, always removing a heaviest one whose
removal keeps the goal, is optimal for the goal generated by a family of minimal obstructions exactly when
the obstructions have the circuit-elimination property; and every upward-closed goal has the same
characterization through its own minimal obstructions ([ANM-196](paper_claim_ledger.md#anm-196)). When strong exchange fails but
bottleneck augmentation holds, a greedy run still costs at most approxFactor L = 1 + (the number of layers
below the rank at which layerwise strong exchange fails) times the optimum, under nonnegative weights; the
factor is 1 exactly under strong exchange and is attained on an example ([ANM-197](paper_claim_ledger.md#anm-197)). Without bottleneck
augmentation no such bound exists: for every rational bound there are positive weights on which greedy
exceeds it ([ANM-198](paper_claim_ledger.md#anm-198)). A finite procedure decides strong exchange for a listed family and, when
it fails, returns a weight on which greedy is not optimal ([ANM-199](paper_claim_ledger.md#anm-199)). The countermodels separating these
properties, and the degenerate cases — the singleton family, the empty carrier, zero and constant weights,
complete states of different sizes, and families that are not accessible — are [ANM-200](paper_claim_ledger.md#anm-200) and
[ANM-201](paper_claim_ledger.md#anm-201).

## 3. Paths and games

Failure of protected reachability has certificates, and added capabilities obey a cut law
([ANM-011](paper_claim_ledger.md#anm-011), [ANM-012](paper_claim_ledger.md#anm-012), [ANM-068](paper_claim_ledger.md#anm-068), [ANM-013](paper_claim_ledger.md#anm-013), [ANM-069](paper_claim_ledger.md#anm-069)). Against an adversary, the sure-win region is
a least fixed point with a matching trap ([ANM-014](paper_claim_ledger.md#anm-014), [ANM-070](paper_claim_ledger.md#anm-070), [ANM-072](paper_claim_ledger.md#anm-072)). The terms must
require every action to have an outcome ([ANM-071](paper_claim_ledger.md#anm-071)). A player who cannot see the
state needs a plan over possible states ([ANM-015](paper_claim_ledger.md#anm-015), [ANM-044](paper_claim_ledger.md#anm-044)). Asking adaptively can
save exponentially many tests on one family ([ANM-076](paper_claim_ledger.md#anm-076)). Exact OR still needs
every bit on the all-zero input ([ANM-032](paper_claim_ledger.md#anm-032)).

**Success with probability one when the state is hidden.** Retrying a step that fails half the time succeeds with probability one and not surely
([ANM-179](paper_claim_ledger.md#anm-179)). Probability one is a limit of finite sums ([ANM-174](paper_claim_ledger.md#anm-174)). Whether it is reached from a start state is decided
by a fixed point on sets of possible states, in both directions, and the answer depends only on which probabilities are zero
([ANM-175](paper_claim_ledger.md#anm-175)). A set of states can have no common strategy though each state wins alone ([ANM-176](paper_claim_ledger.md#anm-176)). Acting on the current set
of possible states alone is not enough, two memory states are, and a set with one subset of it always is; on one family memory 2ⁿ is
needed ([ANM-177](paper_claim_ledger.md#anm-177), [ANM-178](paper_claim_ledger.md#anm-178)). Limit sure success is strictly weaker than almost sure success, already with 4 states, and it does depend on the numbers
([ANM-179](paper_claim_ledger.md#anm-179), [ANM-180](paper_claim_ledger.md#anm-180)). A procedure decides the first and returns the strategy ([ANM-181](paper_claim_ledger.md#anm-181)). Decidability of almost sure reaching under partial observation is known in the
literature; what is new here is the Lean proof, and no novelty is claimed for the results themselves. Strategies are deterministic. Deciding limit sure success is not treated.

**Certificates from a fixed language.** Failure to reach is always certified by a set from a fixed language that the
steps never leave exactly when every such failure is seen by a finite abstraction whose readings lie in the language
([ANM-142](paper_claim_ledger.md#anm-142)). In the topology the language generates, completeness makes reachability a closed relation. On a compact
space, closedness together with open one-step images is enough, and Cantor space shows that closedness alone is not.
Finite and cofinite sets certify the successor walk on ℕ but not on ℤ, though on ℤ they generate the same topology as all sets ([ANM-143](paper_claim_ledger.md#anm-143)).

**Quantitative duality for rule systems.** A rule system has starting facts, rules with premises and a
conclusion, and a target. A set of rules is enough when it derives the target; a cut is a set of rules
meeting every enough set. The closure, derivability and inductive derivation views of a rule system agree
([ANM-202](paper_claim_ledger.md#anm-202)). A packing assigns a natural or rational weight to each set of rules, zero on non-cuts, with the
weights through any one rule bounded by that rule's cost. Every packing total is at most the cost of every
enough set, in both the natural and the rational case; if the target is a starting fact there is no cut at
all, and if no set of rules is enough, natural packing totals are unbounded ([ANM-203](paper_claim_ledger.md#anm-203)). The least cost of
deriving a fact is attained, is infinite exactly when the fact cannot be derived, and is a distance that
every derivation respects ([ANM-204](paper_claim_ledger.md#anm-204)). When every rule has at most one premise outside the starting facts,
duality is exact: some enough set has least cost, and a threshold packing built from the distances attains
that cost, optimally among natural and rational packings alike ([ANM-205](paper_claim_ledger.md#anm-205)). The same equality holds when every
rule has at most one premise at all ([ANM-206](paper_claim_ledger.md#anm-206)). Conversely, a system that has such an equality for every cost
function admits no rational advantage: every rational packing is dominated by a natural one ([ANM-207](paper_claim_ledger.md#anm-207)).
The boundary is a triangle: in the countermodel system whose rules are three tokens with no premises and
three pair rules concluding the target, a set of rules is enough exactly when it contains one pair rule and
both of its tokens; the least cost is 3 under unit costs and 2 under a cost that charges the tokens and not
the pair rules ([ANM-208](paper_claim_ledger.md#anm-208)). The claimed natural
packing on the triangle system ([ANM-209](paper_claim_ledger.md#anm-209)) was recorded as open when this
section was added, because its proof text contained a `sorry`; the proof was completed on 2027-01-01
(PR #1994, merged) and verified in a standalone harness, so the row now stands as a result at
`LEAN_SOURCE` — a completed whole-file build of the Mathlib package is still owed, and no stronger
status is claimed for it. This is a different file from `DirectedQuantitativeDuality.lean`, whose
directed-path duality is [ANM-069](paper_claim_ledger.md#anm-069); no claim is carried over from that file to this one.

## 4. New operations

A target can be generated exactly when no invariant excludes it
([ANM-016](paper_claim_ledger.md#anm-016)). So an addition is enough only if it breaks each such invariant,
and a least addition need not exist ([ANM-077](paper_claim_ledger.md#anm-077), [ANM-078](paper_claim_ledger.md#anm-078)). An abstraction tells whether a
target can be generated, for every choice of seeds, exactly when each state that looks like a target can itself
generate one ([ANM-079](paper_claim_ledger.md#anm-079)). Protection does not
transfer from reachable states to all states ([ANM-017](paper_claim_ledger.md#anm-017)). A lift that does not
preserve steps or reflect obstructions can invent success ([ANM-018](paper_claim_ledger.md#anm-018), [ANM-036](paper_claim_ledger.md#anm-036)). A new operation can
shorten generation, and revising a generator can lose coverage ([ANM-039](paper_claim_ledger.md#anm-039)).

## 5. Sequences, contexts and memory

Agreement now says little about agreement later ([ANM-020](paper_claim_ledger.md#anm-020), [ANM-090](paper_claim_ledger.md#anm-090)). When each input leads to one
next state, the coarsest report that predicts every future is the future equivalence, reached by
refinement ([ANM-019](paper_claim_ledger.md#anm-019), [ANM-021](paper_claim_ledger.md#anm-021), [ANM-082](paper_claim_ledger.md#anm-082), [ANM-083](paper_claim_ledger.md#anm-083)). The price of an insufficient report is
the number of extra labels its worst fibre needs ([ANM-085](paper_claim_ledger.md#anm-085), [ANM-087](paper_claim_ledger.md#anm-087), [ANM-088](paper_claim_ledger.md#anm-088)). Joining
two computations needs a specific interface summary ([ANM-022](paper_claim_ledger.md#anm-022), [ANM-084](paper_claim_ledger.md#anm-084)).

**Interface modes.** Fix input slots and a demand on their joint values. A mode is a
product of per-slot predicates, all of whose combinations meet the demand; the cost is the
number of modes in a cover. On finite inputs a least cover exists. The least cover has zero modes exactly
when the demand is empty. For two slots a nonempty demand has one mode exactly when mixing
the first coordinate of any accepted pair with the second of another always stays accepted
([ANM-167](paper_claim_ledger.md#anm-167)). This is a cost for the stated product interface,
not a universal measure of difficulty.

Pairwise incompatible accepted inputs give a lower bound on the number of modes; equality
of two n-bit inputs needs exactly 2ⁿ modes. Such a witness need not be sharp: on four values,
inequality needs four modes but no pairwise witness has more than three
([ANM-168](paper_claim_ledger.md#anm-168)). Requiring modes to be disjoint can cost more:
one finite relation needs two overlapping modes and three disjoint ones
([ANM-169](paper_claim_ledger.md#anm-169)).

For a composite, expanding a cover of the outer demand by covers of the induced inner
demands gives a cover of the whole. Its size is an upper bound, not automatically the
minimum: even optimal local covers can expand to two modes when one suffices globally
([ANM-170](paper_claim_ledger.md#anm-170)). A forest of n operations has at most mⁿ modes
when every gate supports every output predicate with at most m modes; this bound is attained
for suitable examples. Bounds on unrelated demands do not imply this hypothesis
([ANM-171](paper_claim_ledger.md#anm-171)). The same development treats partial operations
by requiring an actual output: undefined inputs fail the demand
([ANM-172](paper_claim_ledger.md#anm-172)). For finite enumerated inputs and a complete finite
encoding of modes, exhaustive search returns a least cover and can certify that shorter ones
fail; no running-time bound is claimed ([ANM-173](paper_claim_ledger.md#anm-173)).

## 6. Local pieces and the whole

Consistent local answers glue on trees, and compatible ones under running intersection. On a cycle, answers can agree on every pair and have no global one
([ANM-037](paper_claim_ledger.md#anm-037), [ANM-046](paper_claim_ledger.md#anm-046), [ANM-092](paper_claim_ledger.md#anm-092), [ANM-093](paper_claim_ledger.md#anm-093), [ANM-097](paper_claim_ledger.md#anm-097)). A map can hide an incompatibility that was
there before it ([ANM-094](paper_claim_ledger.md#anm-094)). A fixed table of correlations can have no local
account at all ([ANM-099](paper_claim_ledger.md#anm-099)), and for balanced tables whose four CHSH winning probabilities sum
to at least 3 its distance to the nearest local one is known exactly ([ANM-124](paper_claim_ledger.md#anm-124)); the general case is below. For constraints that each read finitely many variables over finite domains, every
finite part solvable is enough ([ANM-121](paper_claim_ledger.md#anm-121)).
How many pieces must agree before all do depends only on the hypergraph. This number is at most 2 when the hypergraph is built
by adding ears, does not grow under gluing along a shared edge ([ANM-148](paper_claim_ledger.md#anm-148)), equals the number of edges on a cycle,
and is not fixed by which edges meet ([ANM-149](paper_claim_ledger.md#anm-149)). A verdict that ignores relabeling sees only orbits
([ANM-101](paper_claim_ledger.md#anm-101), [ANM-031](paper_claim_ledger.md#anm-031)).

**How far from one account.** On a cycle of two-valued variables the distance from a consistent table to the nearest
account has an exact formula: the worst violation of a cycle condition, spread evenly over the edges. The nearest account and
a certificate for the bound are computed ([ANM-182](paper_claim_ledger.md#anm-182)). On a general graph the cycles decide the distance for every consistent
table exactly when the graph has no K₄ minor. Already on four variables, all cycles can be at zero while the table is
1/12 away from every account ([ANM-183](paper_claim_ledger.md#anm-183)). Balanced tables need five variables for this ([ANM-184](paper_claim_ledger.md#anm-184)),
and for them the exact condition is that the graph has no K₅ minor ([ANM-187](paper_claim_ledger.md#anm-187), [ANM-188](paper_claim_ledger.md#anm-188)).
Without consistency the cycle conditions say nothing ([ANM-185](paper_claim_ledger.md#anm-185)). With more values per variable, a cycle of
length n is never more than 1/n away, and this is reached ([ANM-186](paper_claim_ledger.md#anm-186)). The exact distance is (1 − c)/n, where c is the most
weight on assignments that fits under the table on every edge. A cover of equal cost certifies it ([ANM-189](paper_claim_ledger.md#anm-189)). Finding c amounts to a
linear program, and weights of zero and one alone do not solve it ([ANM-190](paper_claim_ledger.md#anm-190)). The two-valued results are
close to known work on cyclic systems and cut polytopes.

**Contracts that assume each other.** Components that each rely on the promises of the others may be combined
when every promise is a nonempty safety property, reaches one step further than what it relies on, and the
premise is checked on prefixes ([ANM-134](paper_claim_ledger.md#anm-134)). Checked on whole traces only, the premise is enough
for two components and not for three. The class cannot be enlarged ([ANM-135](paper_claim_ledger.md#anm-135)), and promises that are sound
together need not be sound alone ([ANM-136](paper_claim_ledger.md#anm-136)). Contracts for a goal exist exactly when the closures
of the components meet inside it, so always for components that are safety properties ([ANM-137](paper_claim_ledger.md#anm-137)).
If contracts may mention shared variables only, this still holds for finite value sets and goals about those
variables ([ANM-138](paper_claim_ledger.md#anm-138)). The delay can be any well founded order on events ([ANM-139](paper_claim_ledger.md#anm-139)). When every
step loses a little, the loss grows at the mean of the two largest rates, not at the largest
([ANM-140](paper_claim_ledger.md#anm-140)). For finite automata all premises are decided, with a trace or a word when one fails
([ANM-141](paper_claim_ledger.md#anm-141)). Rules of this kind are known from model checking.

## 7. Learning and judging evidence

Monotone learning over finitely many facts stops ([ANM-023](paper_claim_ledger.md#anm-023), [ANM-024](paper_claim_ledger.md#anm-024)). Success on
one case does not license the next ([ANM-025](paper_claim_ledger.md#anm-025)), and withdrawing a premise must
remove circular support ([ANM-026](paper_claim_ledger.md#anm-026)). Detectors, gates and votes need stated
joint behaviour ([ANM-030](paper_claim_ledger.md#anm-030), [ANM-045](paper_claim_ledger.md#anm-045), [ANM-102](paper_claim_ledger.md#anm-102), [ANM-103](paper_claim_ledger.md#anm-103), [ANM-104](paper_claim_ledger.md#anm-104)). Averages and finite samples
do not fix a rule ([ANM-038](paper_claim_ledger.md#anm-038)). Votes alone cannot recover an independent truth bit. A sound
refutation remains valid despite contrary votes ([ANM-103](paper_claim_ledger.md#anm-103)). A rule that spends its levels
within q times its acceptances bounds expected false acceptances by q times expected acceptances at any stopping time,
but not the expected share of false ones; a fixed total budget bounds the share ([ANM-150](paper_claim_ledger.md#anm-150)). Whether a given rule
keeps a level under every stopping is decided exactly by backward induction ([ANM-151](paper_claim_ledger.md#anm-151)).

**Finding the weakest sound law from failures alone.** Fix a list of decidable laws and an unknown target T.
A learner sees every case outside T, in any order, and names a law after each one. Having a weakest sound law for each
target is necessary and not enough, even when every subset of ℕ has one ([ANM-159](paper_claim_ledger.md#anm-159)). What decides it is a finite sample of failures
that settles the answer for T and for every larger target in the class that fits the sample ([ANM-160](paper_claim_ledger.md#anm-160)). When the class holds every
target that leaves out finitely many cases, this becomes: some finite set of failures leaves unrefuted only laws below one sound law.
Then a learner that keeps its answer until refuted is enough, and for the class of all targets learning is possible exactly when the
list is closed under unions and has no infinite strictly descending chain ([ANM-161](paper_claim_ledger.md#anm-161)). If finitely many laws survive some sample, the
weakest law is enough. On a list of r laws up to mutual implication, a learner that keeps its answer until refuted changes it at most
r − 1 times, and on one family of n + 1 laws every learner can be made to change n times ([ANM-162](paper_claim_ledger.md#anm-162), [ANM-165](paper_claim_ledger.md#anm-165)). Asking whether a case is in T makes the failures unnecessary and can
help, but not always ([ANM-163](paper_claim_ledger.md#anm-163)). Computable learners and learning within ε are characterized the same way
([ANM-164](paper_claim_ledger.md#anm-164), [ANM-166](paper_claim_ledger.md#anm-166)). The law must be on a list given in advance, so this does not settle ANM-112.

**What "remove the obstruction, otherwise acquire structure" rests on.** Each step has its own
result, and none stands in for the next.

| Step | What is proved | What it does not give |
|---|---|---|
| Detect a failure | A realized report whose cases have no common answer ([ANM-049](paper_claim_ledger.md#anm-049)) | Which capability is missing |
| Certify it | A minimal obstruction, a trap or a balance certificate ([ANM-005](paper_claim_ledger.md#anm-005), [ANM-014](paper_claim_ledger.md#anm-014), [ANM-057](paper_claim_ledger.md#anm-057)) | A certificate in a language fixed in advance |
| Remove it | Hitting every minimal obstruction is enough for a goal that survives additions ([ANM-005](paper_claim_ledger.md#anm-005)) | Protected states kept, or an order in which steps run ([ANM-066](paper_claim_ledger.md#anm-066), [ANM-067](paper_claim_ledger.md#anm-067)) |
| Acquire | A target becomes reachable exactly when every excluding invariant is broken ([ANM-016](paper_claim_ledger.md#anm-016)) | A least addition ([ANM-077](paper_claim_ledger.md#anm-077), [ANM-078](paper_claim_ledger.md#anm-078)) |
| Acquire at least cost | A search by counterexample over a listed finite menu ([ANM-007](paper_claim_ledger.md#anm-007)) | An operation that is not on the menu |
| Keep going | A bound when the facts to learn are finite and fixed ([ANM-023](paper_claim_ledger.md#anm-023)), and an exact test for ending when repair changes the menu or the state ([ANM-129](paper_claim_ledger.md#anm-129), [ANM-131](paper_claim_ledger.md#anm-131)) | The measures the test asks for, except by search on a finite set ([ANM-133](paper_claim_ledger.md#anm-133)) |

**What a paid discovery buys later.** Fix an unknown report on n ≥ 1 cases. Each question asks whether a
total demand can be decoded on its realized reports. Keep the join of honest failure witnesses and the meet
of confirmed demand kernels. Their rank gap bounds the remaining calls, at most n − 1 from scratch.
If a repair changes the report on the same cases, justify the new bounds and charge any increase in the
gap ([ANM-126](paper_claim_ledger.md#anm-126)). With verdicts alone, certifying every proper Boolean cut
as obstructed on a constant report takes 2^(n−1) − 1 calls. With witnesses, repeatedly asking for the lower
endpoint needs at most one confirmation ([ANM-127](paper_claim_ledger.md#anm-127)). The call ceiling can
fall while a particular stream costs more. Pairwise questions have a different bound
([ANM-128](paper_claim_ledger.md#anm-128)). The [review](docs/whats_under_aleph.md) compares the costs of asking,
testing the stored bounds and evaluating the report directly.

**When repair changes its own measure.** Each stage can make finite progress and the whole still go round
forever, even if a menu change touches nothing but the menu ([ANM-131](paper_claim_ledger.md#anm-131)). What has to be compared is not one
step with the next but every configuration with every later one: if finitely many measures with values in ℕ suffice so that one
of them has fallen between any two, every run ends ([ANM-129](paper_claim_ledger.md#anm-129)). When the measures have heights k₁ to kₙ, a run has at
most (k₁ + 1)···(kₙ + 1) configurations, and this is attained ([ANM-130](paper_claim_ledger.md#anm-130)). For finitely many menus, when the steps at each fixed menu end, it is enough to look at
returns: one measure per menu, compared only when the run comes back to that menu. The first result is known
from program verification; for the others earlier versions were not searched for in depth.

**Hitting the obstructions of an unprotected goal does not give a protected repair.** This implication is
refuted. In a system with three states, a capability set hits every obstruction of the unprotected goal and
reaches the target only through the forbidden state, and no other set does better ([ANM-066](paper_claim_ledger.md#anm-066)).
The implication holds when each obstruction is stated for the protected goal, which also survives additions.
Whether one set can hit the first and avoid the second has a checked certificate either way: a tree of case splits
proves that no such set exists, or that each costs at least k, exactly when that is so ([ANM-146](paper_claim_ledger.md#anm-146)). Single repairs
combine when every banned set is a single element or has an element outside all obstructions. When all sets have at most
two elements, there is an exact criterion: a cycle through an element and its negation ([ANM-147](paper_claim_ledger.md#anm-147)). For larger sets no
condition that avoids search is known here.

## 8. Carrying a correction

This is the question the project is for. One small case is worked. A presentation
is an operation `op` on the natural numbers, the target is `op 0 (op 0 n) = n`,
and the law is `op 0 n = n`. Where the law holds, one proof serves every
presentation and every nesting depth ([ANM-106](paper_claim_ledger.md#anm-106)).

| Presentation | Law | Target | Shows |
|---|---|---|---|
| addition, maximum | holds | holds | One proof carries over |
| multiplication | fails at 1 | fails at 1 | A near match; its identity sits at 1 ([ANM-110](paper_claim_ledger.md#anm-110)) |
| swap 2k with 2k + 1 | fails everywhere | holds | The law is not necessary ([ANM-107](paper_claim_ledger.md#anm-107)) |
| identity below H, swap above | fails at H | holds | Probes below H see only the identity ([ANM-111](paper_claim_ledger.md#anm-111)) |
| swap with one broken pair | fails at 0 | fails at 2H | Same probes as the swap, other verdict ([ANM-111](paper_claim_ledger.md#anm-111)) |

**A failed law closes a route, not the demand.** The law is what one proof
needed. The swap meets the target without it, so knowing only whether the law
holds does not decide the target ([ANM-113](paper_claim_ledger.md#anm-113)).

**Probes do not discharge a law.** No finite list of them can ([ANM-111](paper_claim_ledger.md#anm-111)). Only a
proof or a counterexample settles it, and settling it can be as hard as any
statement of the form "P k for every k" while the target stays easy
([ANM-114](paper_claim_ledger.md#anm-114)). So an attempt ends in one of three ways: accepted with a proof,
refused with a witness, or open.

**Choosing the law takes the right evidence.** A ban that compares wording
misses a law that is worded differently and equivalent to the target ([ANM-108](paper_claim_ledger.md#anm-108)). Cases where the target fails cannot choose
among sound laws ([ANM-109](paper_claim_ledger.md#anm-109)). What can tell laws apart is a case where the target
holds and the law fails.

**Which law to try is a question about a language.** Take the laws one can
write as a finite list of tests. The best one to reuse is the weakest test that
still implies the target. It exists exactly when the list contains the join of
its sound tests. When the cases can be listed, a short search finds it or shows it is missing
([ANM-117](paper_claim_ledger.md#anm-117)). Left identity and "is the swap" are
both sound and neither implies the other, so a list holding just those two has
no best law. One added test repairs it, and the join of the two is the only
repair that certifies nothing new. The target itself, "`op 0` is an
involution", is the largest repair ([ANM-118](paper_claim_ledger.md#anm-118),
[ANM-120](paper_claim_ledger.md#anm-120)). The join needs only the verdict
"sound or not" for each listed test. Passed cases do not give that
verdict while some case the test accepts is left untried ([ANM-119](paper_claim_ledger.md#anm-119)).

This gives a rule for reuse:

1. Prove the law again on each new presentation. A proof on one is not a proof on the next.
2. If the law fails, go back to solving that presentation directly. Do not refuse the target.
3. Refuse the target only with a counterexample to the target.
4. Record a result that still assumes the law as conditional, never as accepted.

For ground equations the missing law can be searched for: if one added equation proves the target, one between two
subterms already present does as well, so the candidates are at most quadratic in number ([ANM-152](paper_claim_ledger.md#anm-152)), and quadratically many can be
needed ([ANM-153](paper_claim_ledger.md#anm-153)). With variables this is a draft: the subterm at which a rewrite got stuck
yields a short list of candidates ([ANM-115](paper_claim_ledger.md#anm-115) ‡). Whether left identity is the
weakest useful law of its form is open ([ANM-116](paper_claim_ledger.md#anm-116) ‡). Learning the law from
failures, without being given it, is open ([ANM-112](paper_claim_ledger.md#anm-112) ‡). Choosing the weakest sound law from a list given in advance is answered in section 7 ([ANM-159](paper_claim_ledger.md#anm-159) to [ANM-166](paper_claim_ledger.md#anm-166)).

## What is checked

| | |
|---|---|
| Claims | 207 |
| Backed by Lean core code | 134 |
| Backed by Lean with Mathlib v4.35.0 | 50 |
| Lean with a Python test | 1 |
| Draft or open | 3 |
| Lean source, not independently built for this update | 19 |

The previous 164 claims retain the recorded build status. The seven interface-mode claims are readings of
`InterfaceModes.lean`; [audit 003](docs/audit_003.md) compiled the file, made it a root of the core
package and raised those claims to the core count above. The nineteen claims ANM-191 to
ANM-209 are readings of `GreedyAcquisition.lean` and `QuantitativeDuality.lean` at main
`cfd7a26fcd4b3867f1334e9eefdf41f464832a76`, which were likewise not built for this update; both files import
Mathlib, so no core-only status is claimed for them. A text scan of `GreedyAcquisition.lean` finds no
`sorry`, `admit` or declared axiom, and the file ends with 22 `#print axioms` lines whose output was not
run or checked here. A text scan of `QuantitativeDuality.lean` at the 1.19 pin found one `sorry`, inside the proof of
`KUnitNatPacking_isPacking` (ANM-209); that proof was completed on 2027-01-01 (PR #1994, merged), the
merged file's text scan finds no `sorry`, `admit` or placeholder tactic, and the completed proof block
was verified in a standalone harness (axioms `propext`, `Classical.choice`, `Quot.sound` only, no
`sorryAx`). A completed whole-file build of the Mathlib package is still owed. The file has no
`#print axioms` lines. Lean 4.35.0 built the earlier cited
files from source. No declaration in either of those packages uses `sorry` or an
axiom outside `propext`, `Classical.choice` and `Quot.sound`. The [audit](docs/audit_001.md) compared each
sentence up to ANM-125 with the types it cites and corrected 23 of them or their terms. A [second reading](docs/audit_002.md) corrected more, and a [third](docs/whats_under_aleph.md#j-review-of-the-files-added-on-30-and-31-december) covered ANM-134 to ANM-153. Six files in
[lean4](lean4/README.md#not-built) are fragments whose definitions are lost. No claim uses them.
Six files with Mathlib repeat results of core files. For each pair the theorems named in the bridge now follow from the core
([ANM-125](paper_claim_ledger.md#anm-125) and [ANM-154](paper_claim_ledger.md#anm-154) to [ANM-157](paper_claim_ledger.md#anm-157)); three of the pairs only for types in the lowest universe.

## Open work

- [Fifteen further problems](https://github.com/dbccpage/omega_codex/blob/7912deb208/atlas/000-ANOMALON/docs/prompts/campaign_029_043.md) that the audit found unanswered, written as independent prompts. Target 032 is answered by [ANM-129](paper_claim_ledger.md#anm-129) to [ANM-133](paper_claim_ledger.md#anm-133). Target 035 is answered by [ANM-134](paper_claim_ledger.md#anm-134) to [ANM-141](paper_claim_ledger.md#anm-141). Targets 029, 030, 031, 033, 037 and 040 are answered by [ANM-142](paper_claim_ledger.md#anm-142) to [ANM-153](paper_claim_ledger.md#anm-153). Target 039 is answered by [ANM-159](paper_claim_ledger.md#anm-159) to [ANM-166](paper_claim_ledger.md#anm-166). Target 043 is answered by [ANM-182](paper_claim_ledger.md#anm-182) to [ANM-190](paper_claim_ledger.md#anm-190). Prompts 034, 036, 038, 041 and 042 remain in [docs/prompts](docs/prompts).
- An expression without an optimization for the cycle distance with three or more values ([ANM-189](paper_claim_ledger.md#anm-189) gives a linear program), and whether zero-one covers suffice on three-cycles ([ANM-190](paper_claim_ledger.md#anm-190) is a four-cycle).
- Recover or retire the six fragments, each marked at its top as not compiled, listed in [lean4](lean4/README.md#not-built).
- [Fifteen next derivations](docs/whats_under_aleph.md#k-the-next-fifteen-derivations) for AlephIR, Woland and the parts around them.
- [35 ranked proof targets](https://github.com/dbccpage/omega_codex/blob/a8b16d1340/atlas/000-ANOMALON/foundations/recovered_mathematics/PHASE3.md) from the recovered claims.
- Discovery of rules from samples (C15-099 and C15-105 in [Phase 2](https://github.com/dbccpage/omega_codex/blob/a8b16d1340/atlas/000-ANOMALON/foundations/recovered_mathematics/PHASE2.md)).
- Carrying a correction without a supplied law ([ANM-112](paper_claim_ledger.md#anm-112) ‡).
- A test of the reuse rule in section 8 on a later corpus chosen independently: rule on, rule off
  and rule misapplied, on equal budgets, counting every wrong acceptance, refusal and timeout. It has not been run.
- In AlephIR, a record of each law attempt (law, presentation, proved, refuted or open, witness), and
  mining of stuck goals beside type patterns. Neither is built.

## The first formalization (v0.2.0)

This part was the separate v000 paper (status `DRAFT`, Lean 4.35.0, `Init` only, no Mathlib).
Its section numbers are kept. Its build counts, line counts and file paths are those recorded at the time; some of those files
have since been moved, changed or removed.

### 1. Terms, Scope, and Summary

Results in this document hold only on explicit **terms**: the carrier types, predicate assumptions, transition signatures, and exact rational arithmetic declared in `lean4/`. No claim extends beyond its Lean 4.35.0 statement or implies empirical properties of physical systems or trained language models.

The initial formalization performed four operations on the Anomalon Foundations corpus ([foundation question](https://github.com/dbccpage/omega_codex/blob/e3109821f4/experiments/.0_project_anomalon_codename_woland/foundations/foundations_v0.1.md), [foundations v2](https://github.com/dbccpage/omega_codex/blob/e3109821f4/experiments/.0_project_anomalon_codename_woland/foundations/foundations_v2.md), [foundations v3](https://github.com/dbccpage/omega_codex/blob/e3109821f4/experiments/.0_project_anomalon_codename_woland/foundations/foundations_v3.md)) and the committed pass-1 artifact (`lean4/001_monotone_acquisition.lean`, commit `cadf195c02`):

1. **Audits pass-1 independently**, recording 5 elaboration errors, 4 `sorryAx`-polluted theorems, and 7 Mathlib duplications without mutating the historical pass-1 files.
2. **Deduplicates against canonical Aleph owners** in `fm/lean/Aleph/` instead of re-formalizing existing obstruction, refinement, and custody lemmas.
3. **Compresses the shared machinery** into one `Init`-only core (`AnomalonV000.Core`: `BitSet n`, finite extrema, exact `QFrac` rationals, Galois polarity, and executable `lfpFin` fixed-point engine).
4. **Extends the development across all 12 requested domains** (directed/protected repair, adversarial repair, resource-bounded acquisition, generative closure, conservative extension, DDC tape semantics, contextual rewriting, certified learning, operad applicability, antibody scope, structural recognition, and compositional solution generation) together with concrete finite countermodels and executable constructions carrying correctness theorems.

#### Four-Point Artifact Summary

1. **What it supports.** The current package adds arbitrary-carrier fixed points, finite sure-winning belief policies, conditional finite FDP bounds, and a bounded-width solver that builds its own bag tables from a supplied decomposition. It also includes the Fugu 001–006 integration and checks the Semi-Thue simulation used in the CM28 reduction.
2. **Where the terms matter.** Gluing assumes running intersection and edge coverage. Sure winning requires every feasible observation branch to progress. The FDP mean bounds require the stated support and gate conditions, and the finite e-value bound assumes the stated weighted mean bound.
3. **Countermodels and source.** The [claim ledger](paper_claim_ledger.md) records the witnesses and exact axiom dependencies. The Fugu receipt (`fugu_integration_001_receipt.md`, not in the repository) records the integrated derivations.
4. **Open measurements and proofs.** CM28 still needs an effective universal machine construction for an unconditional undecidability result in the core package. With Mathlib, Aleph has an unconditional undecidability result for one fixed rule set ([ANM-158](paper_claim_ledger.md#anm-158)); its universal code is shown to exist and is not constructed. CM27 has hash-verified historical token and lexical records, and semantic acceptance measurements remain open. The companion Rust parity crate remains deferred.


### 2. Independent Audit of Pass-1 and Aleph Deduplication

#### 2.1 Committed Pass-1 Retrieval and Audit (`task-117`)

No standalone "Antigravity" branch existed locally or on `origin`. The committed pass-1 work resides in commit `cadf195c021cbc5bb5897ba9043978b64ba6c294` (ancestor of `3530d12362`) as `001_monotone_acquisition.{lean,md}`, no longer in the current tree.

Evaluating the untouched file with monolithic `import Mathlib` timed out past 60s (`task-64`). Checking a scratch copy with narrowed imports (`Mathlib.Data.Finset.Powerset`, `Mathlib.Data.Fintype.Basic`, `Mathlib.Tactic.ByContra`) against cached Mathlib `v4.36.0` exited `1` with 5 elaboration errors:

- Line 337 (`maximal_infeasible_hit_iff_minimal_edge_complement`): `x ∉ Finset.univ \ E` passed where `x ∈ E` was expected.
- Line 366 (`minimal_edges_of_hitting_representation`): `.2` used instead of `.1` on `hRep`.
- Line 368 (`minimal_edges_of_hitting_representation`): `.1` used instead of `.2` on `hRep`.
- Line 370 (`minimal_edges_of_hitting_representation`): `rfl` used where `(univ_sdiff_sdiff_cancel E).symm` was required.
- Line 468 (`blocker_involution`): `(hDouble.2 K ⟨hKE, hEq⟩) hKHits` had type `False` where `H E` was expected (missing `False.elim`).

Those 5 errors caused `sorryAx` to appear on `minimal_edges_of_hitting_representation`, `blocker_involution`, `blocker_involution_empty_family`, and `blocker_involution_empty_edge_case`.

#### 2.2 Mathlib Duplication and Aleph Crosswalk

Pass-1 redefined 7 items already present in Mathlib (`ProperSubset`, `UpwardClosed`, `Intersects`, `AreDisjoint`, `IsClutter`, copy-pasted `exists_max_card`/`exists_min_card`, and `univ_sdiff_sdiff_cancel`). Rather than pulling monolithic Mathlib into `AnomalonV000`, `Core.lean` implements a compact, executable `Init`-only `BitSet n` library with one parametric `exists_extremal_list`.

Canonical upstream owners verified under `fm/lean/Aleph/` (`Aleph.Obstruction`, `Aleph.Refinement`, `Aleph.Discovery.Pfp.{FutureTable,OperadicInterface,DetectorCustody}`, `AlephCore.{TwoRulesObstructionAlgebra,RepairMinimality,OperadAndLocalBounds,ExecutableObstructionSearch}`, `Anomalon.Interaction`) are cross-referenced in the [coverage ledger](https://github.com/dbccpage/omega_codex/blob/a98186ae39/atlas/000-ANOMALON/docs/coverage_ledger.md) §4 rather than duplicated.


### 3. Compressed Shared Core (`AnomalonV000.Core`)

`lean4/Core.lean` (558 lines) supplies four shared primitives reused across the remaining eight modules:

- **Finite subsets (`BitSet n := Fin n → Bool`):** Boolean operations, `card`, `weight`, exhaustive `allSubsets` with `mem_allSubsets`, decidable predicates (`eqb`, `subsetb`, `disjointb`, `intersectsb`), and strict cardinality/weight descent lemmas (`card_lt_of_ssubset`, `weight_lt_of_ssubset_pos`).
- **Parametric extrema:** `exists_extremal_list`, specialized to `exists_max_key` and `exists_min_key`, replacing duplicate cardinality maximization/minimization proofs.
- **Exact rationals (`QFrac`):** Integer numerator and strictly positive natural denominator with cross-multiplied `eqv`, `le`, `lt`, `add`, `mul`, `divPos`, and `le_of_mul_le`. No floating-point types occur anywhere in the development.
- **Galois polarity and executable fixed points:** Zero-axiom polarity (`galois_iff`, `perpL_closureL`, `closed_pair_iff`, covering `F308`/`F421`) and executable `lfpFin` iterating `F` `n` times from `empty`, with `lfpFin_is_fixed`, `lfpFin_least`, and `lfpFin_mono_op`. This single fixed-point engine backs `reachProtected`, `backReachProtected`, `winSure`, `genClosure`, and `groundedClosure`.


### 4. Acquisition, Hitting-Set Duality, and Bipolar Envelopes (`AnomalonV000.Acquisition`)

`lean4/Acquisition.lean` (841 lines) repairs all pass-1 `F305` theorems with zero `sorryAx` and adds:

- **Constructive existence:** `exists_maximal_infeasible_superset_dec` removes `Classical.choice` (`[propext, Quot.sound]`).
- **Executable obstruction and CEGAR-HS routines (`F306`):** `execObstructions` (`execObstructions_iff`), `execMinCostHittingSet` (`execMinCostHittingSet_some_optimal`, `execMinCostHittingSet_none_iff`), `execCegarHS` (`execCegarHS_some_optimal`), and `cegar_strict_progress`.
- **Bipolar and weighted structure (`F367`, `F369`, `F376`):** zero-axiom `orderConvex_iff_bipolar`; `min_weight_upward_iff` and `pos_weight_argmin_iff`, which use standard axioms; and `zero_weight_argmin_countermodel`, showing that at cost zero a cheapest set of the upward closure need not be feasible.
- **Signed exclusions, coarsest repair, and Helly failure (`F356`, `F362`, `F363`, `D4`):** `signed_obstruction_representation`, `unique_coarsest_repair_iff`, `downward_iff_sub_maximal_satisfiable`, `polarity_covers_maximal_satisfiable`, and `helly3_no_common_answer`.


### 5. Directed, Protected, Resource-Bounded, and Adversarial Repair (`AnomalonV000.DirectedAdversarialRepair`)

`lean4/DirectedAdversarialRepair.lean` (594 lines) instantiates `lfpFin` on finite directed graphs and two-player games:

- **Protected reachability lattice (`F313`, `F320`, `F340`):** `reachProtected` and `backReachProtected` yield `protected_reach_certificate_iff`, interval bracketing `protCert_bracket`, union/intersection closure, and countermodel `f340_interval_not_all_certs` (not every set inside `[I_min, I_max]` is a valid certificate).
- **Protected capability acquisition (`F315`, `F316`):** `capReachable_upward` and `protected_acquisition_iff_hits_cuts`.
- **Resource-bounded and bottleneck lifting (`F314`, `F321`, `F341`):** `boundedPath_iff_liftedPath`, `bottleneck_iff_threshold_reach`, and zero-axiom countermodel `zero_cost_lift_nonminimal`.
- **Adversarial sure-winning games (`F322`, `F358`):** `AdvGame`, controllable predecessor `cpre`, `winSure`, rank extraction `winRank`/`extractActionFrom`, exact trap duality `not_winSure_iff_advTrap`, `winning_step_has_action`, `adv_cap_mono`, `existential_not_sure_winning`, and the 2-state blind-move witness `blind_partial_obs_obstruction`.


### 6. Generative Closure and Conservative Extension (`AnomalonV000.GenerativeAndConservative`)

`lean4/GenerativeAndConservative.lean` (343 lines) models finite hypergraph operator closure and conservative lifting:

- **Generative closure (`F353`, `F365`–`F367`, `CM43`):** `FinOp`, `genClosure` (via `lfpFin`), `invariant_escape_iff`, `maximal_invariant_reduction`, `protected_gen_orderConvex`, plus countermodels `cm43_binary_escape_not_antitone` and `f366_reachable_protection_not_universal`.
- **Conservative extension (`F355`, `F371`, `F383`, `F386`, `F387`, `F392`):** `strong_conservative_lift_word`, zero-axiom `conservative_exactness_obstruction`, exact `QFrac` lower bound `quantitative_conservative_lift_bound`, zero-axiom `model_conservative_obstruction_persists`, `forward_only_lift_phantom_countermodel`, and `atomic_macro_bypass_countermodel`.


### 7. Contextual Rewriting and DDC Tape Semantics (`AnomalonV000.ContextualRewritingAndTapes`)

`lean4/ContextualRewritingAndTapes.lean` (376 lines) separates local observation equality from context-stable tape equivalence:

- **Congruence adjunction (`F318-S6`, `F336`, `F337`, `F346`, `F360`, `F361`):** zero-axiom `lemma_s6_contradiction`, `congInterior` and `congClosure` adjunctions (`congClosure_left_adjoint`, `congInterior_right_adjoint`, `cong_fixed_iff`), `restrictedKernel_isCong_iff`, `f361_non_concat_closed_still_cong`, and `f337_witness_refinement_nonunique`.
- **Future observation equivalence (`F388`, `F389`):** `f388_future_observation_obstruction`, `futureObsEq_equiv`, `futureObsEq_step_preserved`, and the strengthened Myhill–Nerode coarseness theorem `futureObsEq_coarsest` (via `runObs_factor`).
- **Tape congruence and boundary DP (`F390`, `F391`, `F414`–`F416`, `F483`, `CM24`):** `f390_endpoint_eq_not_tape_eq`, `PartialTapeMonoid` with `ctxTapeEq_sound_rewrite` and `ctxTapeEq_greatest`, triangle inequality `boundary_subadditivity` over `ComposableCost`/`IsMinCost`, and zero-axiom `cm24_boundary_indexed_opt_beats_greedy` (`3 < 6`).


### 8. Certified Learning and Grounded Revision (`AnomalonV000.CertifiedLearning`)

`lean4/CertifiedLearning.lean` (270 lines) models monotone knowledge accumulation and non-circular justification withdrawal:

- **Knowledge lattice and bounds (`F424`–`F426`, `F431`, `F445`, `F452`):** `SoundKnowledge` bijection (`toClassified_ofClassified`, `ofClassified_toClassified`), `unknown_shrinks`, `unknown_empty_iff_complete`, `finite_learning_bound` (`card(known_0) + k ≤ n`), and zero-axiom `uncommitted_join_exists_iff`.
- **Certified invariants and transfer separations (`F427`, `F449`, `F450`, `F453`, `F454`):** strengthened `certified_transition_invariant` over inductive reflexive-transitive closure `RStar` (zero axioms), `particular_transfer_sound_iff`, `particular_succeeds_universal_fails`, `transport_nonunique_not_conflict`, and `structural_validity_not_historical_fidelity`.
- **Grounded AND-OR justification (`F451`):** executable `groundedClosure` (via `lfpFin`) with `groundedClosure_mono`, `f451_circular_justification_excluded`, and `f451_alternative_proof_survives`.


### 9. Operad Applicability and Antibody Scope (`AnomalonV000.OperadsAndAntibodies`)

`lean4/OperadsAndAntibodies.lean` (252 lines) formalizes precondition non-uniqueness, type-guarded grafting, and scoped antibodies:

- **Weakest preconditions (`F420`):** zero-axiom `unique_weakest_pre_iff` and `Fin 3` countermodel `f420_no_unique_weakest_pre`.
- **Type-guarded coloured multicategories (`F501`, `CM33`(a)):** `ColouredMulticat` guards slot colour matching via `cs[i]? = some c` (addressing the `CM33`(a) defect noted in foundations v3). Extending with `WithNull` and two-sided ideals yields `quot_left_ideal_absorbs`, `quot_right_ideal_absorbs`, executable `quotExec_graft_comm_left`, and `concrete_taint_absorbs`.
- **Scoped antibodies and gates (`F502`, `AB168`, `F423`, `F406`):** 10-target `AntibodyTarget`/`ScopedAntibody` with `antibodyUnion` and `antibodyPullback`, `operad_antibody_conflict`, `antibody_not_domain_impossibility`, strengthened Boolean false-positive disjointness `two_signal_sound_iff` plus `f423_individually_unsound_jointly_sound`, `independent_two_signal_nonzero_fp` (`1/4 > 0`), and exact rational `treg_fdp_gate_exact` (`2/5 ≤ 2/5`, `3/6 > 2/5`).


### 10. Structural Recognition (`AnomalonV000.StructuralRecognition`)

`lean4/StructuralRecognition.lean` (299 lines) treats symmetry hierarchies, query complexity, dispatch adequacy, and exact channel break-even arithmetic:

- **Solution shapes and symmetry (`F482`, `F493`, `F494`, `CM22`):** `SolutionShape`, `transportShape`, `transitive_aut_preserves_invariant`, and `cm22_cyclic_transitive_not_full_sym` on `Fin 3`.
- **Query lower bound (`F485`):** `f485_query_lower_bound` shows in this model that any exact deterministic `BitQueryTree n` for `OR_n` inspects at least `n` bits on the all-zero input.
- **Executable dispatch and obstructions (`F486`, `F487`, `F489`):** strengthened `dispatchTable` with exact iff `dispatch_sound_of_kernel` over `Fin m`, `f489_embedding_collision_blocks` (aligning with `Aleph.Obstruction`), and `f487_span_local_not_sound` on 2×2 integer matrices.
- **Non-uniqueness and exact break-even (`CM25`–`CM27`, `F497`, `F498`):** `cm25_nonunique_min_signatures`, strengthened `cm26_nonunique_min_context` via `orthogonal2x2_det_sq_eq_one` with integer witnesses `(1,0,0,-1)` and `(1,1,0,1)`, and exact `QFrac` comparison `cm27_sparse_wire_breakeven` (`160 < 1250 < 3000`).


### 11. Compositional Solution Generation (`AnomalonV000.CompositionalGeneration`)

`lean4/CompositionalGeneration.lean` (311 lines) covers bilateral reductions, tree gluing, summary insufficiency, and generator divergence:

- **Bilateral reductions (`F488`, `F500`):** `BilateralReduction.comp` preserves both solutions and obstructions; `forward_only_fails_obs_reflection` separates forward-only transfer.
- **Acyclic tree gluing (`F503`, `F492`, `CM29`):** mutually inductive `ValidAssign`/`ValidChildren`, executable `glueTree`, soundness theorem `arcConsistent_glueTree_valid`, and 3-cycle pairwise-consistent countermodel `cm29_three_cycle_h1_obstruction`.
- **Failure learning and finite-sample limits (`CM30`, `CM31`, `F504`, `F505`):** `cm30_avg_insufficient_sumcount_hom` (exact `QFrac` collision at mean `3`, divergence after inserting `9`) and `cm31_finite_sample_underdetermined` for arbitrary `N`.
- **Coverage dynamics and generator separation (`F491`, `F506`, `F507`, `CM32`):** concrete `CoversFrom` word semantics giving `f491_monotone_coverage`, `f506_revision_can_shrink_coverage` (`[succ, double]` vs `[double]`), `succ_only_bound`, and `cm32_succ_vs_double` (`succ`-only requires at least `100` steps to reach `100` from `0`, while a 9-step `{succ, double}` word reaches `100`).


### 12. Verification Receipts and Deferred Rust Note

The [verification receipts](https://github.com/dbccpage/omega_codex/blob/24f26bfd9f/atlas/000-ANOMALON/docs/verification_receipts.md) preserve the v0.1.0 transcripts and record the current v0.2.0 verification. The original pass used the following commands and results.

- `lean --version`: `Lean (version 4.35.0, x86_64-w64-windows-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
- `lake build`: exit `0`, `12` jobs, zero errors, zero warnings.
- `lake env lean AxiomAudit.lean`: exit `0`, `141` declarations audited (`35` zero-axiom, `25` `[propext]`, `49` `[propext, Quot.sound]`, `32` `[propext, Classical.choice, Quot.sound]`, `0` `sorryAx`, `0` custom axioms).
- Forbidden-construct scan over `AnomalonV000.lean` and the 9 library modules: `0` code hits (`7` docstring/comment lines).
- Companion offline Rust crate (`code/` of the v000 package, never created): **deferred** per user instruction (`skip rust code for now`).


### 13. Coverage and Remaining Work

The [coverage ledger](https://github.com/dbccpage/omega_codex/blob/d00f6a4d38/atlas/000-ANOMALON/docs/coverage_ledger.md#5-coverage-and-open-gaps) records the proof, code, and evidence supporting each gap.

- **GAP-01.** The offline Rust parity crate remains deferred.
- **GAP-02.** Monotone operators on arbitrary powersets have least and greatest fixed points. The Kleene theorem requires preservation of ascending countable unions. The omega-iteration countermodel exhibits why that term is needed.
- **GAP-03.** The finite belief-space solver computes sure-winning actions. The first rank proof needs an observation stream that fits every belief and action, which many games lack ([AUD-008](docs/audit_001.md#aud-008)). `winning_belief_plays_to_goal` replaces it: from a winning belief, following the computed plan reaches the goal within $2^n$ steps, whatever allowed outcomes the environment picks. Probabilistic winning criteria remain open.
- **GAP-04.** Finite active runs meeting the support bound satisfy the mean FDP bound. Under the unprotected gate and strict support condition, stopped runs admit the stated overshoot allowance. The first-support counterexample rules out the same unconditional guarantee there.
- **GAP-05.** SymbolGame checks an injective edge encoding and canonical decoder, and classifies supplied pairs with either negative coordinate as unverified. The registered Lean hunter uses the nested-comment scanner.
- **GAP-06.** The solver builds tables by enumerating the finite domain, prunes them bottom-up, and checks the supplied width bound. Success gives a domain-valued assignment satisfying all constraints under running intersection and edge coverage. The triangle witness has pairwise-consistent local data and no global 2-colouring. Finding the decomposition remains a separate problem.
- **GAP-07.** CM28 checks executable steps, failure of any fixed search cutoff, a reduction from machine halting to rewriting, and decidability for length-reducing rules. The first undecidability corollary is empty, because its diagonal realization cannot hold ([AUD-007](docs/audit_001.md#aud-007)). Its replacement speaks about a class of functions and takes the undecidability of halting as a term. The broader corpus audit remains open.
- **GAP-08.** The CM27 source audit reproduces the recorded compression ratio and lexical counts. Measuring semantic acceptance with a specified model and verifier remains open.

## Where things are

| Folder | Holds |
|---|---|
| [code](code/README.md), [docs](docs) | Code with its tests; supporting documents, essays and merged dumps (not audited) |
| [lean4](lean4/README.md) | All Lean, including the first formalization; see its [coverage ledger](https://github.com/dbccpage/omega_codex/blob/d00f6a4d38/atlas/000-ANOMALON/docs/coverage_ledger.md) and [receipts](https://github.com/dbccpage/omega_codex/blob/24f26bfd9f/atlas/000-ANOMALON/docs/verification_receipts.md) |
| [recovery records](https://github.com/dbccpage/omega_codex/blob/a8b16d1340/atlas/000-ANOMALON/foundations/recovered_mathematics/RECOVERY_REPORT.md), in Git history | Claims recovered from the discussions; their Lean is in [lean4](lean4/README.md) |
| [two reports on carrying a correction](https://github.com/dbccpage/omega_codex/tree/7a6762198d/atlas/000-ANOMALON/foundations/to_review), in Git history | Sources of section 8, with their run records |
| [change register](https://github.com/dbccpage/omega_codex/blob/d00f6a4d38/atlas/000-ANOMALON/docs/change_register.md), in Git history | Earlier edits to the foundation question |

Related: the wider [project status paper](../ANA-003-WOLAND/paper_foundation.md)
and [ANA-000-ALEPH](../ANA-000-ALEPH/paper.md).

---

## Two Rules consolidation — 2027-01-01 (TRC)

Source evidence: the 20-round Symbol Game experiment, frozen at
`22e3409a931efa6075da462b3f92f74f60acf1c1`
(`experiments/sg0/the_two_rules/expedition_i/`, PR #1970).
`AuthorityEffect: None` throughout; the experiment did **not**
establish exhaustiveness of the two rules, a third primitive
rule, or the emergence of GR or QM — exhaustiveness of R1/R2
remains **OPEN** (full evidence record in ANA-000-ALEPH).

The shared mathematics is owned by ANA-000-ALEPH (its TRC
section and `fm/lean/Aleph/TwoRulesConsolidation.lean`, with
the pre-existing owners named there). This section records
only this paper's specific consequences.

### What changes in the overarching account

- The mathematical game (R1: remove an obstruction; R2: otherwise
  build structure) is unchanged. No experimental observation is
  elevated to an ontological axiom.
- The *system evaluating the game* is now distinguished explicitly
  from the game: certify / refuse / suspend / request-evidence are
  host dispositions that license or withhold a move; they are not
  moves. The coverage status W/A/U (witnessed / certified-absent /
  unresolved), owned by ANA-000-ALEPH
  (`TwoRulesConsolidation.ObstructionStatus`), is the reporting
  form of that distinction. U is not a third rule.
- Admissible lifts and repairs are demand-preserving by
  definition of admissibility here: a repair that changes the
  demand is a new obligation, not a discharge
  of the old one (TR-017, mechanized for a changed demand on
  the same carrier; the extension to changes of carrier, legal
  operations, acceptance criteria,
  coverage and evidence version is this consolidation's custody
  convention, ANA-100-CODA TRC-C02, not a theorem; antibody FAB-11, demand substitution).
- Memory and witnesses: an obstruction witness belongs to its
  original `(X, p, d)` terms. A witness not yet observed is not a
  witness refuted (TR-008/TR-016); a certificate issued under
  changed terms does not transfer silently (see ANA-100-CODA TRC).
