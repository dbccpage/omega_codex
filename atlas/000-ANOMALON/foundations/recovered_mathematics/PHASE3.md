# Foundations recovery · Phase 3

[Phase 2](PHASE2.md) left 1,506 active claims without direct evidence, and a
second recovery ([PR 1838](https://github.com/dbccpage/omega_codex/pull/1838))
outside the build. This pass merges the two and sorts the claims.
AuthorityEffect remains None.

## One build

`lake build Recovery` now covers both recoveries. The eight files 000 to 007
from PR 1838 are gone. Their new results are in six modules, restated in the
vocabulary already used here and strengthened where the proof allowed it.

| Module | Results kept |
|---|---|
| [Distinction](../../lean4/Distinction.lean) | Apartness, tolerance, orbit labels, quotient factoring, XOR shares |
| [Descent](../../lean4/Descent.lean) | Triangle, joint conservativity, fibre aggregates, image faithfulness, finite conflicts. The three-repair example now holds for every n |
| [Invention](../../lean4/Invention.lean) | Halving, breaking an invariant without reaching the target, reachable protection, negation from monotone operations of any arity |
| [Implementation](../../lean4/Implementation.lean) | Trace against map, transport, hidden dynamics, the reversible gate, future equivalence with maximality |
| [Bell](../../lean4/Bell.lean) | The local bound for every mixture, where the earlier file had only fixed assignments |
| [Diagonal](../../lean4/Diagonal.lean) | The fixed-point theorem, its failed converse, the polarity laws |

[CheckDuplicates.lean](../../lean4/CheckDuplicates.lean) derives the removed statements
that already had a counterpart. Three removed items made no claim beyond
unfolding or arithmetic: `relay_composite_is_identity`,
`fl327_acquisition_not_monotone` and `empty_family_vacuous`. C10-136, the
budget claim behind the second one, stays in the triage as an example.

## The 1,506 claims

[TRIAGE.tsv](TRIAGE.tsv) has one decision per claim. The pointer names a target
below or the declaration a short proof would start from.

| Decision | Claims | Meaning |
|---|---:|---|
| prove | 259 | Belongs to one of the 35 targets below |
| covered | 98 | A declaration in the build states it, see [PHASE3_EVIDENCE.tsv](PHASE3_EVIDENCE.tsv). 73 in full and 25 in part |
| follows | 229 | A short consequence of the pointer, or a few lines alone. No proof is recorded |
| example | 424 | A finite instance or control with no general statement |
| definition | 217 | A definition, distinction or policy |
| machinery | 114 | Needs computability, complexity, analysis or quantum theory that core Lean lacks |
| record | 73 | A measurement, cost table or source defect |
| textbook | 58 | A known result to cite |
| restate | 34 | The ledger wording is too loose to prove or refute |

These are reading judgments made from the ledger statements and their listed
assumptions, without returning to the source passages. Only `covered` rows
have a proof behind them. Matching a statement to its declaration was also
done by reading, except for the rewordings derived in
[CheckClaims.lean](../../lean4/CheckClaims.lean).

## Worth proving

A target made the list when it is a general statement, has definite terms, is not
a standard textbook theorem on its own, and settles several claims at once or
extends a finished result. The order is by use to the reasoning engine and
then by effort. Claim counts include controls.

### First (15 targets, 144 claims)

| Target | Statement to prove | Use | Claims |
|---|---|---|---:|
| **P01 · What has to be added** | A target becomes reachable exactly when the added operations break every old invariant that excludes it. Give the version for operations of any arity and for protected paths, plus the lattice of cut certificates. | Tells the engine which missing capability a failure points to. | 11 |
| **P02 · Which checks a change can affect** | A propagation relation is valid exactly when it meets every witness set of a changed output. Valid relations compose. A least one exists exactly when each witness set contains a single forced input. | Selective retesting without missing a regression. | 7 |
| **P03 · What survives a retraction** | After premises are withdrawn, the surviving claims are the least fixed point of the remaining rules. Alternative proofs keep a claim and circular support does not. | The memory never keeps a claim whose support is gone. | 13 |
| **P04 · Three answers to a linear question** | For Ax = b and a question Qx, return exactly one of a contradiction certificate, two solutions with different answers, or the answer. | Every refusal carries its own proof. | 6 |
| **P05 · Adaptive questions within a budget** | A question plan of cost B exists exactly when the recursive value is at most B. Failure has a finite adversary tree. | Separates "cannot be known" from "costs too much". | 10 |
| **P06 · Sure success against an adversary** | The least fixed point is the set of states with a guaranteed plan. Its complement is a trap. Require every allowed action to have an outcome. | Plans that hold under every outcome. | 8 |
| **P07 · Counterexample-guided search** | One loop theorem. Each failed check adds a new constraint, the loop stops on finite data, and the final choice is optimal. | The separate search proofs become instances of one. | 10 |
| **P08 · Goals and forbidden sets** | A family of finite sets is given by required hits plus forbidden subsets exactly when it is convex under inclusion. For upward closed goals, a set with no removable member is minimal. | A normal form for "enough, but not too much". | 11 |
| **P09 · What a translation carries** | Conditions under which success or failure moves along a map or relation, how they compose, and a control for each dropped condition. | Reuse across domains without false transfer. | 25 |
| **P10 · Actions that may refuse** | The coarsest report that keeps answers and refusals after every action sequence. Weak partial congruences are the control. | A refusal is an observation and cannot be lost. | 6 |
| **P11 · Contexts for operations with several inputs** | The greatest congruence below a relation and the least one above it, with contexts whose parameters are generated. | Extends `opCore` past unary operations. | 16 |
| **P12 · Decoding a noisy report** | A decoder with reading error η exists exactly when cases with different answers are more than 2η apart. For general answers use a common ball. | An exact threshold for trusting a measurement. | 8 |
| **P13 · Fewest criteria to drop** | With B criteria, the least number to delete is B minus the largest number that one answer satisfies. Include positive costs. | The smallest honest repair of a contradiction. | 5 |
| **P14 · Savings that survive re-encoding** | If two encodings differ by a factor α and offset β, a saving larger than α²B + (α+1)β keeps its sign. | Guards every compression claim. | 3 |
| **P15 · Types recovered from compatibility** | A yes/no table comes from matching types exactly when it has no three-of-four rectangle. Minimal contradictions are one negative plus a positive path. | Interface types learned from logs. | 5 |

### Second (17 targets, 103 claims)

| Target | Statement to prove | Use | Claims |
|---|---|---|---:|
| **P16 · Local pieces that glue** | Gluing along a tree, joint conservativity through a nonempty common fibre, and local minimization that commutes with gluing. | Modular proofs and models. | 11 |
| **P17 · Distance of the Bell table** | The least worst-case distance from the 17/40 table to a mixture is exactly 1/10. | Completes `Bell.mixture`. | 4 |
| **P18 · Fewest witnesses** | The least number of witnesses that detect all satisfiable subsets equals the number of maximal satisfiable subsets. | Size limit for any test suite of this kind. | 6 |
| **P19 · Quadratic forms with auxiliary bits** | Every Boolean function is a maximum of quadratics. Parity needs at most about log₂ n bits and AND needs one. | Companion to the finished OR result. | 7 |
| **P20 · Interactions from approximate data** | Recover which groups of inputs interact when values have error ε. Relate the two standard coefficient systems. | Exact margin for claims of synergy. | 4 |
| **P21 · No saving from a tower** | Representations of representations collapse to one program for a fixed evaluator, up to stated overhead. The gain from shared structure is unbounded. | Honest accounting for self-description. | 5 |
| **P22 · How many tests rule out a class** | A finite test set excludes a class exactly when it meets every disagreement set. Add the density and dimension bounds. | How much testing a negative result needs. | 9 |
| **P23 · Many signed defects in one integer** | Balanced base three maps defect vectors one to one onto an interval. A linear report is lossless on D exactly when its kernel meets D − D only at zero. | Compact receipts. | 8 |
| **P24 · When randomness helps** | Zero error gains nothing over a countable family. Bounded error does. An uncountable family breaks the first claim. | Limits for randomized checks. | 4 |
| **P25 · What a report language cannot say** | Formulas built from predicates that factor through a report are constant on its fibres. Equality needs separate treatment. | Shows that a precondition cannot be written in the language. | 6 |
| **P26 · Cost of a composite** | The best cost through an interface is the minimum over boundary states. It equals the unrestricted best exactly when an optimal plan factors. | Shows when local optimization is enough. | 7 |
| **P27 · Jumping ahead in a repeated process** | Counts in repeated words settle after a bounded prefix. Rule 90 jumps 2ᵏ steps with one XOR per cell. | Verified shortcuts. | 7 |
| **P28 · Learning by elimination** | Halving makes at most ⌊log₂ N⌋ mistakes when a listed hypothesis is true. An unrestricted machine with n ≥ 2 states and m actions needs nm tests. | Upper and lower limits for acquisition. | 4 |
| **P29 · Resolving one failure** | A unique coarsest repair of one colliding pair exists exactly when its fibre has two points. Otherwise there are 2^(k−2). | Shows when a repair is a choice. | 5 |
| **P30 · Eliminating a hidden variable** | Extend the four-point star to 2m points and the scalar signed maximum case. | Generalizes `star_eliminated`. | 2 |
| **P31 · When small overlaps determine the whole** | A k-skeleton determines the complex exactly when no empty simplex of dimension k+1 occurs. | Shows when pairwise data is enough. | 4 |
| **P32 · Smallest order behind a table** | Minimum preorder and poset sizes agree. The crown table needs 2n elements as an order, n as a relation and 2ⁿ as a lattice. | Exact price of a structural assumption. | 10 |

### Needs more tooling (3 targets, 12 claims)

| Target | Statement to prove | Use | Claims |
|---|---|---|---:|
| **P33 · Rank gaps between representations** | (i − j)² has real positive semidefinite rank 2 and growing nonnegative rank. A second table separates real from complex rank. | Needs matrix facts absent from core Lean. | 2 |
| **P34 · Elimination in networks with rotations** | Eliminating interior nodes leaves contractive links plus positive masses, and every such operator arises this way. | The hardest item and the strongest link to the physics program. | 6 |
| **P35 · Smallest labels for composable arrows** | For a connected finite groupoid the smallest faithful label monoid has the size of one vertex group. Some finite categories admit no finite label monoid. | Depends on a small category library. | 4 |

C15-099 and C15-105 stay parked as open problems.

## Replay

```sh
./check_coverage.sh
python3 check_phase2.py
```

The audit builds the target, checks axioms for every theorem, runs the two
check files, and requires the triage to cover exactly the 1,506 claims.
