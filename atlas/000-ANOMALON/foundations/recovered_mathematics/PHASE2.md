# Foundations recovery · Phase 2

[Round one](https://github.com/dbccpage/omega_codex/pull/1834) and the
[Phase 2 checklist](https://github.com/dbccpage/omega_codex/pull/1837)
define this review. AuthorityEffect remains None.

The new proofs close the Boolean OR gap and separate two stopping questions
in the convergence discussion. A stable kernel means that further observations
cannot distinguish more states. The collection of observables can still grow.

## Reading the ledger

- [Adjudication](ADJUDICATION.tsv) resolves the 41 flagged rows. Ten survive
  as stated, 21 need qualifications, six admit stronger statements and four
  are replaced. Follow both links in the chain C07-019 → C07-083 → C07-146.
  Existence of a joined certificate alone gives no algorithm for finding it.
- [Concordance](CONCORDANCE.tsv) groups 104 entries under 50 shared results.
  Each row identifies the common mathematical content. Original examples,
  assumptions, refutations and proof status stay with their source IDs.
  The joined view also identifies 41 groups with identical extracted text.
  Matching text alone never transfers a proof between namespaces.
- [Evidence](PHASE2_EVIDENCE.tsv) lists 20 scoped proofs, seven countermodels
  and five partial results. The declarations are relative to `Recovered`.
  Four of the 32 claims already had a round-one link. Together the two
  passes link **67 distinct claims** out of 2,170. A link can cover just one
  clause. Of the 1,530 previously unlinked RETAIN, RETAIN_HYP, GENERALIZE
  or REPAIR rows, 1,506 still lack direct evidence. No global count of
  mathematically unique claims follows from this pass.

The [original ledger](RECOVERY_LEDGER.jsonl) and [inventory](SOURCE_INVENTORY.tsv)
remain byte-identical to c98b6c54f0. The 25 blobs at e3109821f4 contain 120,292
LF bytes and **120,298 physical lines**. Six final lines lack a newline. Five
already have section coverage. The joined view extends C14-117 through line
14844 of `alephir_discussion.md`. That last sentence restates the open question
of whether finite refinement can discover recursion without a supplied schema.
The interval check measures source coverage only.

## C14-064 and C15-082 · Minimum auxiliary bits for OR

**Statement** For n ≥ 2 the minimum number of binary auxiliaries for exact
max-quadratization of OR on n bits is ⌈log₂ n⌉ − 1.

**Holds On (Terms)** Count only auxiliary bits. After fixing them each branch
is a polynomial of degree at most two on the original Boolean cube. The lower
bound uses field arithmetic, so it applies in particular to rational quadratics.
The upper construction uses exact integer values of a rational quadratic.

**Discharges / Extends** For each branch qᵢ take the factor 1 − qᵢ. Their
product is nonzero at the origin and zero elsewhere. The difference of the
two restrictions to one coordinate reduces degree by one while preserving
this property on the smaller cube. Induction forces degree at least n. With
k auxiliaries the product has degree at most 2·2ᵏ. The existing upper proof
uses the Hamming weight s and the binary value t of the auxiliary bits.
The two consecutive factors (s − 2t − 1)(s − 2t − 2) give equality at
t = floor((s − 1)/2) for positive s. At zero choose t = 0.

**Counterexamples / Excluded Scope** The lower bound also allows independent
quadratic branches. It prices neither the bit length of coefficients nor
the cost of searching for an optimizer. The upper and lower Lean statements
use different representations for their respective tasks.

**Lean / Rust / Receipt Pointers** [Quadratization](../../lean4/Quadratization.lean)
`difference`, `spike`, `or_lower`, `matching_upper` and
[009](../../lean4/RepresentationDiscovery.lean) `or_quadratic`.
See `convergence_001.md` lines 4816–4862.

## C15-084 to C15-086 · Dual observable stabilization

**Statement** For a fixed initial equivalence R and deterministic actions,
the kernel at step k tests every action word of length at most k. The limit
is the greatest stable relation inside R. A report carries induced actions
exactly when its kernel is stable.

**Holds On (Terms)** Pullback tests agree with evaluating after each action.
The join used at a step becomes intersection on kernels. Identifying the
kernel of a limit join with the intersection also requires the corresponding
join law. These conditions allow infinitely many states and actions.

**Discharges / Extends** H.1 survives at the level of kernels. Strict steps
bounded by a decreasing natural rank stop by the initial rank. To conclude
observable equality from equality of kernels one can require reflection
on adjacent stages. An update on unused report values may return its input.

**Counterexamples / Excluded Scope**

countermodel: On one state take the powerset of natural indices with constant
kernel and successor image as pullback. It preserves arbitrary unions.
Starting at {0}, stage k contains 0 through k. Every kernel is universal.

obstructs: Finite equivalence height cannot force observable stabilization.
Induced state updates alone cannot imply that the observable family contains
its pullbacks.

**Lean / Rust / Receipt Pointers** [Stabilization](../../lean4/Stabilization.lean)
`kernel_iteration`, `depth`, `greatest`, `induced_iff`, `height`,
`reflect_stop`, `shift_union` and `invisible_growth`. The powerset example
implements the same obstruction as C15-086. See `convergence_001.md`
lines 4319–4326 and 4772–4795.

## C15-099 and C15-105 · What can stop on an infinite carrier?

**Statement** Kernel refinement stops at k exactly when every distinguishable
pair has some separating word of length at most k. For an increasing chain of
closed observable families, each finitely generated, the chain is eventually
constant exactly when its union is finitely generated under the same rules.

**Holds On (Terms)** A generator list belongs to the family and every closed
family containing the list contains the entire family. Each stage must be
closed under these fixed generation rules. The uniform depth bound concerns
all pairs, including pairs absent from a training sample.

**Discharges / Extends** Every generator in a finite list for the union first
appears by some finite stage. One stage contains all of them and hence the
union. Conversely an eventual constant stage supplies its finite list.

**Counterexamples / Excluded Scope** C15-105 remains open for discovery of
the rules and index language from samples. The examples in H.2 separate
specific operations. Proving that exactly four mechanisms suffice and are
necessary would also require a fixed class of mechanisms, a definition of
composition and a criterion for expressing one through others. C15-099
remains a conjecture. See lines 4330–4334, 4628–4630 and 4796–4815.

**Lean / Rust / Receipt Pointers** [Stabilization](../../lean4/Stabilization.lean)
`finite_depth_iff` and `finite_generators`.

## Seven priorities from the recovery report

| Source claims | Result and terms | Lean |
|---|---|---|
| C03-057, C03-069 | For finite states and nonnegative directed bounds, symmetrize, set the diagonal to zero and allow each intermediate vertex in turn. This gives the greatest dominated pseudometric and preserves exactly the feasible scalar functions. Adding the query as one observation shows every value in the intersection of the observed intervals is attained. | [Distances](../../lean4/Distances.lean) |
| C09-037, C09-031, C09-032 | Minimal supports are the minimal projections of augmented inconsistent cores. With p and ¬p the ordinary inconsistent pair projects above the singleton support. Necessity requires full entailment. True and false possibilities grow upward with budget. A partial order has finite minimal bases for every upset iff every infinite sequence has an increasing pair. | [Support](../../lean4/Support.lean), [Budgets](../../lean4/Budgets.lean) |
| C10-122, C10-123, C10-133, C10-134 | With an intercept and finite samples, exact zero sets are exposed minima. Elimination yields a unit-margin energy or a convex outside measure matching an affine inside measure. A minimal infeasible subset needs at most q+1 outside points, where q is evaluation rank on available energies vanishing on the demand. Adding columns keeps exactly the certificates with zero new residual. | [Energy](../../lean4/Energy.lean), [Sparse](../../lean4/Sparse.lean) |
| C06-017, C06-030, C06-047 | Colouring minimal conflicts is equivalent to covering each report fibre by repairs. Keeping the report costs the sum of the individual minima. A coarsest adequate equivalence exists iff pairwise compatibility is an equivalence and every class has one common answer. | [Repair](../../lean4/Repair.lean) |
| C08-118, C08-119, C08-133 | On disjoint row and column ports, merge positives and reject a negative within a component. Equality typing with k types is equivalent to k-colouring the contracted graph, including isolates. The executable reference checks duplicates and contradictions. It claims no path-compression or complexity bound. | [Interfaces](../../lean4/Interfaces.lean) |
| C11-031, C12-046 | For consistent linear data, a list C suffices when ker A ∩ ker C lies inside ker Q. Pivot rank of Q restricted to ker A gives the scalar minimum. Coordinates of Q attain it. The pinned derivation is in `0_aleph_38_initial_prompt.md` lines 1013–1029. | [LinearContext](../../lean4/LinearContext.lean) |
| C14-087, C10-001, C14-082 | An attained maximum of m distinct answers per fibre costs ⌈log₂ m⌉ side bits. For positive n the initial test has two classes. Coordinate flips generate every point test and distinguish all 2ⁿ states. A fixed generator needs a framed dimension header of floor(log₂ n)+1 bits. Selecting a particular point still takes n bits. The all-ones mask complements the input. | [Width](../../lean4/Width.lean) |

[Controls](../../lean4/Controls.lean) checks the two reader findings at v2 lines
16152–16154 and 16174–16180. A partial context outside the generated language
can separate a pair even with no operations. A spurious quotient label can
coexist with a genuine common answer. The latter rules out a strict drop to
zero. The file also checks the over-wide border failure for pattern 01.

## Comparison with the existing implementations

These are statement comparisons at e820409472. The local target imports the
nine original recovery modules. It does not import or rebuild the other trees.

| Existing source | Overlap and distinction |
|---|---|
| [Anomalon acquisition](../../lean4/Acquisition.lean#L746) | `unique_coarsest_repair_iff` requires pairwise answers. Transitivity suffices for that specification. Three sets each excluding a different one of three answers pass it but have no common answer. `Repair.coarsest_iff` checks joint adequacy. |
| [Anomalon tapes](../../lean4/ContextualRewritingAndTapes.lean#L258) and [local repairs](../../lean4/LocalRepairComposition.lean#L471) | `futureObsEq_coarsest` factors partial transitions and observations. The new depth theorem uses total actions. Protected partial repair composition has extra execution terms beyond static selection. |
| [CODA](../../../../atlas/ANA-100-CODA/lean4/Coda.lean#L479) | `image_factor_iff` and `image_factor_unique` concern a single demanded value on realized reports. [001](../../lean4/RepresentationAndDemand.lean) permits many acceptable answers, so a selector may be nonunique. |
| [LGGR streaming](../../../../atlas/ANA-090-LGGR/lean4/LGGR/Streaming.lean#L536) | `refinement_iff_separates` and `one_bit_insufficient` check separation and a three-answer obstruction. [005](../../lean4/RetentionAndReconstruction.lean) and Width give matching bounds for arbitrary attained finite width. |
| [Aleph](../../../../fm/lean/Aleph/0.0.0.0.4.FiberObstruction.lean#L359) and [AlephIR](../../../../fm/lean/AlephIR/KernelCongruence.lean#L117) | `recoverable_iff_fiberConstant` supplies the single-value case. `thetaFam_congr` uses closure, while `thetaFam_largest` additionally requires generated contexts. This is the missing condition in C03-136. |

## Replay and limits

Run from this directory with the original Git history, Python 3, jq and the
[pinned toolchain](../../lean4/lean-toolchain). The [audit](check_phase2.py) runs
`lake build Recovery` and obtains theorem types and dependencies from Lean.

```sh
./check_coverage.sh
python3 check_phase2.py
python3 check_phase2.py --statements > /tmp/recovery-statements.txt
python3 check_phase2.py --ledger > /tmp/recovery-claims.jsonl
```

The scoped target passed on Lean 4.35.0 with 113 original and 93 additional
theorems, including helper results and countermodels. The only reported axioms
were `propext`, `Quot.sound` and `Classical.choice`. The audit checks source
digests, physical spans, claim references, correction coverage, Lean names and
axiom output. Assessing whether each formal statement captures all of its
source prose still requires mathematical review. Historical experiments were
not replayed. The Atlas PostgreSQL client was unavailable, so the comparisons
use the committed sources and the [local claim ledger](../../../../atlas/ANA-000-ALEPH/paper_claim_ledger.md).
