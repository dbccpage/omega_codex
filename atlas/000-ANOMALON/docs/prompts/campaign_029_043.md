# Independent proof campaign, targets 029 to 043

**AuthorityEffect:** None. **Status:** prompts only. No model has been called.
**Source:** [audit 001](../audit_001.md) of 2026-12-30. **Programme:** [paper](../../paper.md) · [claim ledger](../../paper_claim_ledger.md)

Fifteen problems that the audit found unanswered. Each prompt stands alone: it can be sent without
access to this repository, and none needs the output of another. No proof idea of ours is included.
The certificates after each prompt are for us and are not sent.

The layout follows the last campaign in the repository, targets
[010](https://github.com/dbccpage/omega_codex/blob/4c8cd39ef8/experiments/.0_project_anomalon_codename_woland/anomalon_v000/lean/010_nonmonotone_acquisition.md)
and 011. The template named in the request was not attached to it. Numbering continues after 028, the
highest number found in the files and history of this repository.

## 1. Model allocation

The allocation follows how open each problem is. It rests on judgment, not on measured performance.

| Configuration | Targets |
|---|---|
| Fugu Max V2 Extra High | 029, 032, 033, 034, 037, 038, 039 |
| Fugu Max V2 Max | 030, 031, 035, 036, 040, 041, 042, 043 |
| Fugu Ultra V2 | A second, separate attempt at 031, 033 and 039, sent without the first result |

## 2. Common system prompt

Send this with every call.

```text
You are an independent mathematical researcher and Lean 4 formalization specialist.

Your task is to solve the supplied mathematical problem as rigorously and generally as possible.

OUTPUT LEAN 4 SOURCE CODE ONLY.

Use `import Mathlib` where necessary.

Return one self-contained Lean file.

Do not return Markdown fences, prose explanations, research summaries, literature surveys, philosophical discussion, or implementation plans.

The Lean file must contain the mathematical definitions, theorem statements, complete proofs, and explicit countermodels necessary to establish the result.

MANDATORY RESTRICTIONS:

- No `sorry`.
- No `admit`.
- No new axioms.
- No opaque declarations concealing missing proofs.
- No assumptions that merely restate the desired conclusion.
- No weakening a theorem silently to make it provable.
- No replacement of a universal theorem with finite examples.
- No claims of computational verification without actual execution.
- No `native_decide` where the result can be established through ordinary kernel-checked reasoning.
- No dependence on unpublished modules or external project files.
- No unnecessary algebraic, topological, categorical, or classical assumptions.

Use constructive proofs wherever possible.

Use classical reasoning explicitly where necessary.

Prefer the weakest sufficient assumptions.

Handle empty carriers, empty families, empty menus, zero costs, degenerate cases, and non-surjective maps wherever applicable.

Separate mathematical existence from effective construction.

Separate feasibility from minimality.

Separate operational reachability from equivalence closure.

Separate soundness from completeness.

Separate preservation from reflection.

If a proposed theorem is false:

1. Formalize an explicit counterexample.
2. State and prove the strongest corrected theorem you can establish.
3. Do not retain the false theorem as an axiom or unproved declaration.

If the complete research target cannot be solved, return the strongest fully proved mathematical results obtained.

Use short Lean comments only where necessary to identify theorem boundaries, supplied assumptions, or unresolved targets.

Do not use comments to substitute for proofs.

Use meaningful declaration names.

At the end of the file, include `#print axioms` for the principal theorems.

The objective is not to produce an impressive-looking file.

The objective is to produce reusable, independently checkable mathematics.

ADDITIONAL RULES FOR THIS CAMPAIGN:

- A definition must not contain the theorem that is to be proved about it.
- If the hypotheses of a theorem cannot hold together, it is not a result. Give
  an instance that satisfies them.
- A theorem whose name ends in `_iff` states an equivalence.
- Do not state a law as an equation between two proofs of one proposition.
- A statement that something cannot be decided names the class of functions
  that is meant.
- When a target says "decide", either answer is a full answer.
```

## 3. Prompts

### 029 — Invariants drawn from a fixed language

**Output:** `029_invariant_language_completeness.lean`  
**Programme:** Obstruction completeness  
**Priority:** Critical, difficult  
**Reasoning:** Fugu Max V2 Extra High

```text
Decide when failure to reach a state is always certified by an
invariant taken from a fixed language.

SUPPLIED
A type X. A relation R : X → X → Prop. A family L of subsets of X
that contains X and is closed under complement and finite
intersection. Reach is the reflexive transitive closure of R.

An L-invariant is a set V in L with: V x and R x y imply V y.
(R, L) is complete when for all x and y with not Reach x y some
L-invariant contains x and not y.

PROBLEM
Find a condition on R and L that is necessary and sufficient for
completeness, and that does not quantify over invariants.

TARGETS
1. A topological necessary condition on Reach, for the topology
   generated by L.
2. Decide whether that condition is sufficient when the topology is
   compact. If it is not, give the counterexample.
3. A condition on one step of R under which sufficiency holds in the
   compact case, as weak as you can make it.
4. An exact criterion for arbitrary (X, R, L), or a proof that no
   criterion of the form you investigate can be exact.

CONVERSES
Does completeness for R imply completeness for the converse of R?
For Reach in place of R? For a subfamily of L that generates the
same topology?

COUNTERMODELS REQUIRED
The successor relation on the naturals and on the integers, both with
L = finite and cofinite sets. State the verdict for each and prove it.
One pair (R, L) where every single unreachable pair with fixed x is
certified and completeness fails for another x.

DEGENERATE CASES
Empty X. L = {∅, X}. R empty. R total. L = all subsets.

GENERALIZATION
Replace "contains x and not y" by "contains a given set A and misses a
given set B", for closed A and B.

COMPUTATION
For finite X and finite L given as a list, a verified procedure that
returns an L-invariant or a proof that none exists for the given pair.

SHORTCUTS NOT ACCEPTED
Do not take L to be all subsets. Do not assume that reachable sets lie
in L. Do not assume the separation property that is to be proved under
another name.

Return Lean only.
```

**Value:** It separates "there is no obstruction" from "our language cannot say what the obstruction is". A negative answer to target 2 would show that compactness, which is enough for constraint families (ANM-121), is not enough for dynamics.

<details><summary>Missing-result certificate</summary>

1. **Question.** Decide when failure to reach a state is always certified by an invariant taken from a fixed language.
2. **Source.** Section 7 table, row "Certify it": no result says when a fixed certificate language is enough (AUD-005, investigation 9.1).
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-011 and `protected_acquisition_iff_hits_cuts` allow every subset as a witness. ANM-121 gives compactness for static constraints.
5. **Closest in Aleph.** `Aleph` invariance lemmas (`greatest_invariant_relation`, `no_invariant_unary_separator`) concern fixed small languages.
6. **Closest in Apeiron.** R1 and R2 describe agreement under supplied comparisons, not reachability.
7. **Mathlib v4.35.0.** `PriestleySpace`, `CompactSpace`, `IsClopen`. Separation there is a hypothesis of the class.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** From "unreachable" to "an invariant in L shows it".
10. **Why the present results do not settle it.** Every existing cut theorem builds the reachable set itself, which need not lie in L.
11. **A proof would unlock.** A test for whether a repair engine with a fixed vocabulary of checks can report every failure.
12. **A counterexample would end.** The reading that a missing certificate means a missing obstruction.
13. **Uncertainty about novelty.** Related facts about closed orders on Stone spaces are in the literature. Whether the dynamic form is stated there was not checked.

</details>

### 030 — Alternation depth of goals and layered obstructions

**Output:** `030_alternation_depth_of_goals.lean`  
**Programme:** Nonmonotone acquisition  
**Priority:** Critical  
**Reasoning:** Fugu Max V2 Max

```text
Classify the goals on finite capability sets by how often growth can
turn success into failure.

SUPPLIED
A finite type U. A decidable goal F : Finset U → Prop with no
monotonicity assumed. The depth of F is the largest k such that some
chain S₀ ⊂ S₁ ⊂ ... ⊂ S_k has F S₀ true and F alternating along it, with
a separate convention for goals that never hold.

PROBLEM
Give an exact normal form for goals of each depth, with an obstruction
theory that specializes to minimal hitting sets when the goal is
upward closed.

TARGETS
1. F has depth at most k exactly when it is an alternating difference
   of a decreasing list of upward closed goals of a stated length.
2. A canonical such list, and the exact sense in which it is unique or
   least.
3. Minimal obstructions for each layer. S satisfies F exactly when a
   stated alternating hitting condition on the layers holds.
4. Decide whether taking minimal hitting sets twice, layer by layer,
   returns the canonical layers.
5. The largest number of times that a growing sequence of capability
   sets can lose the goal, in terms of the depth.

CONVERSES
Which lists of layers arise from a goal? Does equal depth of F and its
negation hold, and if not, how far apart are they?

COUNTERMODELS REQUIRED
A goal of depth exactly k for each k ≤ |U|. Two different lists of upward
closed goals with the same alternating difference.

DEGENERATE CASES
U empty. F constant. F true only at the empty set. F true only at the
full set.

GENERALIZATION
Replace finite subsets by a partial order in which every chain is
finite, then say what fails when chains are infinite.

COMPUTATION
From a decidable F, compute the depth, the canonical layers and a
satisfying set of least cost for costs in ℕ. Prove correctness and
termination. Make no running time claim.

SHORTCUTS NOT ACCEPTED
Do not define depth as the length of the normal form. Do not treat
only depth one and two.

Return Lean only.
```

**Value:** It turns "monotone or not" into a number, and says how much of hitting-set duality is left at each value.

<details><summary>Missing-result certificate</summary>

1. **Question.** Classify the goals on finite capability sets by how often growth can turn success into failure.
2. **Source.** ANM-066 after correction and AUD-005: a goal can lose a success by gaining a capability, and nothing says how often.
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-005, ANM-006 (depth one), ANM-008 (convex goals), ANM-056 (signed clauses without a depth).
5. **Closest in Aleph.** None found. `alternativeToSigned_unit` is unrelated.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** `UpperSet`, `LowerSet`, `Finset.Colex`. No alternating differences of upper sets. The external `cslib` copy has the Boolean hierarchy of complexity classes, a different object.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** A normal form indexed by depth, with a duality for each layer.
10. **Why the present results do not settle it.** Signed clauses describe any goal but do not measure it, and give no canonical layers.
11. **A proof would unlock.** A planner that knows how many times a plan may have to pass through failure.
12. **A counterexample would end.** The hope that hitting-set duality extends layer by layer.
13. **Uncertainty about novelty.** Difference hierarchies are classical. The duality in target 4 was not found.

</details>

### 031 — Repairs that must hit some sets and avoid others

**Output:** `031_two_sided_repair_certificates.lean`  
**Programme:** Protected repair  
**Priority:** Critical  
**Reasoning:** Fugu Max V2 Max, then Fugu Ultra V2

```text
Find exact certificates for the absence of a repair that meets every
obstruction and contains no forbidden combination.

SUPPLIED
A finite type U. Two finite families O and B of finite subsets of U. A
repair is a set S that meets every member of O and contains no member
of B as a subset. A core is a pair (O', B') of subfamilies with no
repair, minimal under removal of members.

PROBLEM
Characterize the pairs (O, B) without a repair by certificates whose
checking does not enumerate subsets of U.

TARGETS
1. When all members have at most two elements: an exact criterion by
   closed alternating walks, with a procedure that returns a repair or
   such a walk.
2. The exact largest size of a core in that case as a function of |U|,
   with a family attaining it.
3. For members of any size: a complete derivation system for "no
   repair", with soundness and completeness proved.
4. A structural condition on (O, B), not a size bound, under which
   "O can be met" and "B can be avoided" and all single conflicts
   between one member of O and members of B being solvable imply a
   repair.

CONVERSES
Is the condition in target 4 necessary for all pairs with the same
incidence pattern? From a repair for each core-sized subfamily, does a
repair for the whole follow, and with which size?

COUNTERMODELS REQUIRED
Each of O and B is harmless alone and no repair exists. For every m, a
core with at least m members where all members have two elements.

DEGENERATE CASES
∅ in O. ∅ in B. O empty. B empty. A member in both families. Singletons.

GENERALIZATION
Add costs on U. State a lower bound on the least cost of a repair from
a derivation, and decide whether it can be tight.

COMPUTATION
The procedure of target 1, executable on lists, with a checker for its
certificates proved sound separately from the search.

SHORTCUTS NOT ACCEPTED
A list of all subsets of U is not a certificate. Do not assume a repair
for the combined system. Do not restrict to B empty.

Return Lean only.
```

**Value:** The general implication is refuted. Without a condition that restores it, "remove the obstruction" is a theorem about goals with nothing to protect.

<details><summary>Missing-result certificate</summary>

1. **Question.** Find exact certificates for the absence of a repair that meets every obstruction and contains no forbidden combination.
2. **Source.** Section 7: "every obstruction is hit" does not imply "a repair keeps what is protected". The condition under which both are possible is open.
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-005 (B empty), ANM-008 (convex goals), `hitting_set_not_admissible_repair` and `hitting_unprotected_obstructions_gives_no_protected_repair` (countermodels).
5. **Closest in Aleph.** `obstruction_does_not_imply_repair` is a finite witness of the same gap.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** Hall's theorem in `Combinatorics.Hall`. No two-colouring of hypergraphs and no 2-satisfiability procedure found.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** A certificate and a sufficient condition for hitting and avoiding at once.
10. **Why the present results do not settle it.** The existing theorems treat each side alone, and convexity describes the solution set without deciding if it is empty.
11. **A proof would unlock.** Protected repair with a checkable reason when it is refused.
12. **A counterexample would end.** Any plan to repair first and check protection afterwards.
13. **Uncertainty about novelty.** Two-element clauses are classical. Target 4 has no known source here. PHASE3 item P08 covers the shape of the solution family, not its emptiness.

</details>

### 032 — Termination when repair changes its own measure

**Output:** `032_termination_under_revision.lean`  
**Programme:** Iterated revision  
**Priority:** Critical, difficult  
**Reasoning:** Fugu Max V2 Extra High

```text
Decide when a process ends if each step may change the rules that
measured its progress.

SUPPLIED
A type C of configurations and finitely many step relations
R₁, ..., R_n on C. Each R_i is well founded in the direction of
progress, with its own measure. There is no common measure. A run
takes any step at any time.

PROBLEM
Give exact, usable conditions under which every run is finite, and
bounds on run length in terms of the separate measures.

TARGETS
1. The union is well founded exactly when its transitive closure is
   covered by finitely many well founded relations. Prove it, and say
   what the proof needs of classical logic.
2. A constructive version for relations given by a notion of eventual
   repetition of your choice, stated without choice if possible.
3. If the transitive closure is covered by n relations, each decreasing
   a measure into {0, ..., m}, bound the length of every run by an explicit
   function of n and m. Give a family that shows the growth is needed,
   or improve the bound.
4. Two-level revision: configurations are pairs (menu, state). For each
   fixed menu the state steps end. Menu changes alone end. Find a
   condition on their interaction that is necessary and sufficient for
   all runs to end.

CONVERSES
From termination of all runs, recover a finite cover. For finitely
branching steps, recover a single measure into ℕ, and say when this
fails.

COUNTERMODELS REQUIRED
Two well founded relations with an infinite run of their union. A menu
system where every menu and the menu changes terminate and the whole
does not. A cover of the union, not of its closure, that proves nothing.

DEGENERATE CASES
n = 0. An empty type. A step that changes the menu and nothing else.

GENERALIZATION
Allow countably many relations and find what must be added.

COMPUTATION
For finite C, decide termination and return either a rank function or a
cycle, with both outcomes proved correct.

SHORTCUTS NOT ACCEPTED
Do not assume a lexicographic order or any global measure. Do not
assume the closure is covered by relations that you define from
termination itself, except in the converse.

Return Lean only.
```

**Value:** Every termination argument now in the project fixes the menu, the facts and the demand. A system that revises itself has none of these fixed.

<details><summary>Missing-result certificate</summary>

1. **Question.** Decide when a process ends if each step may change the rules that measured its progress.
2. **Source.** Section 7 table, row "Keep going": ANM-023 fixes the facts to be learned in advance (investigation 9.5).
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-023, ANM-024, `no_infinite_violated_repair_chain`: fixed finite facts, one measure.
5. **Closest in Aleph.** `contraction_terminates_of_measure`, `termination_hypothesis_needed`: one supplied measure.
6. **Closest in Apeiron.** O5 and O1 ask about new letters and demands, not about termination.
7. **Mathlib v4.35.0.** `WellFounded`, `Prod.Lex`, `WellFounded.transGen`. No theorem on finite covers of a transitive closure was found.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** From separate measures to an end of every mixed run.
10. **Why the present results do not settle it.** A lexicographic order needs one component never to rise when another falls, which revision breaks.
11. **A proof would unlock.** A termination certificate for loops that add operations.
12. **A counterexample would end.** The assumption that finite progress at each stage bounds the whole.
13. **Uncertainty about novelty.** Target 1 is known in program verification. A Lean proof was not found here. Target 4 may be new.

</details>

### 033 — How many pieces must agree before all do

**Output:** `033_consistency_order_of_a_hypergraph.lean`  
**Programme:** Higher-order compatibility  
**Priority:** Critical, very difficult  
**Reasoning:** Fugu Max V2 Extra High, then Fugu Ultra V2

```text
Measure how far a system of overlapping pieces is from being decided
by small groups of pieces.

SUPPLIED
A finite hypergraph H: a finite vertex set and a finite list of edges,
each a set of vertices. A family assigns to each edge e a nonempty
finite relation R_e, a set of functions on e with values in a finite
domain. A group of edges is consistent when one relation on the union
of its edges projects onto R_e for every e in the group. A family is
k-consistent when every group of at most k edges is consistent.

The order κ(H) is the least k such that for every domain, every
k-consistent family is consistent as a whole.

PROBLEM
Compute κ(H) from the combinatorics of H.

TARGETS
1. κ(H) exists and is at most the number of edges.
2. κ(H) ≤ 2 exactly when H is acyclic, for a definition of acyclic that
   you state by ear removal.
3. κ of a cycle with n edges, and κ of the hypergraph of all
   (n - 1)-element subsets of n points.
4. How κ behaves when vertices are deleted, when an edge inside
   another is removed, and when two hypergraphs are glued along a
   common edge.
5. A formula or matching upper and lower bounds for κ of every H.

CONVERSES
If κ(H) = k, is there a family over a two-element domain that is
(k - 1)-consistent and not consistent? If not, which domain size is needed?

COUNTERMODELS REQUIRED
For each n ≥ 3 a family in which every n - 1 pieces are consistent and
all n are not. A pair of hypergraphs with the same edge intersection
graph and different κ, or a proof that there is none.

DEGENERATE CASES
No edges. An empty edge. Repeated edges. Disconnected H. Empty relations,
if you choose to allow them: say how the statement changes.

GENERALIZATION
Replace "projects onto R_e" by "contains an extension of each row", and
compare the two orders.

COMPUTATION
A verified procedure that, given H of small size, returns the bounds of
target 5 with a witness family for the lower bound.

SHORTCUTS NOT ACCEPTED
Do not assume running intersection. Do not restrict to graphs. Pairwise
consistency of a single example says nothing about κ.

Return Lean only.
```

**Value:** Pairwise checking is right for acyclic systems only. This asks for the exact price of every other shape.

<details><summary>Missing-result certificate</summary>

1. **Question.** Measure how far a system of overlapping pieces is from being decided by small groups of pieces.
2. **Source.** ANM-037, ANM-046 and ANM-093 treat acyclic covers. Section 6 says agreement fails on cycles and gives no measure (investigation 9.6).
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-037, ANM-046 (acyclic), ANM-051 (a family for each n on one shared question), `cm29_three_cycle_h1_obstruction`.
5. **Closest in Aleph.** `frustratedSquare` in `Math/Reasoning/ContextualInconsistency.lean`: three of four agree and all four do not.
6. **Closest in Apeiron.** H4-b cites failure of a global section.
7. **Mathlib v4.35.0.** No acyclic hypergraphs and no relational consistency found.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** A formula for the number of pieces that must be checked together.
10. **Why the present results do not settle it.** The acyclic theorem says when 2 is enough and nothing about the value otherwise.
11. **A proof would unlock.** A choice of test size from the shape of a system.
12. **A counterexample would end.** Any fixed bound on the size of integration tests.
13. **Uncertainty about novelty.** The case κ ≤ 2 is a classical database theorem. PHASE3 item P31 concerns simplicial skeleta, a different question. A general formula was not found.

</details>

### 034 — When an algebraic obstruction sees every failure to glue

**Output:** `034_algebraic_obstruction_completeness.lean`  
**Programme:** Higher-order compatibility  
**Priority:** Critical, very difficult  
**Reasoning:** Fugu Max V2 Extra High

```text
Decide when replacing local solutions by formal sums loses no failure.

SUPPLIED
A finite set V of variables, a finite domain D and a finite list of
contexts C₁, ..., C_n, subsets of V that cover V. For each C_i a nonempty
set S_i of functions C_i → D. Assume that S_i and S_j have the same
restrictions to C_i ∩ C_j. A global solution is g : V → D whose
restriction to each C_i is in S_i.

Fix a commutative ring K. A formal solution through s ∈ S₁ gives each
C_i an element r_i of the free K-module on S_i, with r₁ = s, such that r_i
and r_j have the same image in the free module on the restrictions to
C_i ∩ C_j. A failure at s is detected by K when no formal solution
through s exists.

PROBLEM
Find the systems for which every failure is detected.

TARGETS
1. A global solution through s gives a formal one. Prove it for every K.
2. If D is a module over a finite ring and every S_i is a coset of a
   submodule, decide whether some K detects every failure. State which K.
3. A failure that no commutative ring detects, with the smallest
   example you can find, or a proof that some ring always works.
4. A condition on the contexts alone under which every failure is
   detected for all choices of S_i.
5. A condition on the S_i, weaker than the coset condition of target 2,
   that still suffices.

CONVERSES
Is the condition of target 4 necessary? If K detects a failure, does the
field of p elements for some prime p?

COUNTERMODELS REQUIRED
A system with a formal solution through every local solution and with
no global solution. State the ring.

DEGENERATE CASES
One context. Disjoint contexts. The zero ring. D with one element.

GENERALIZATION
Bound the coefficients: formal solutions with nonnegative coefficients
over an ordered field. Compare this with solutions in the usual sense.

COMPUTATION
For K the field of two elements, a verified procedure by elimination that
returns a formal solution or a linear functional excluding one.

SHORTCUTS NOT ACCEPTED
Do not call the obstruction complete because it detects one cycle. Do not
assume that a formal solution has a single term. A definition through an
abstract cohomology group must be connected to the statement above.

Return Lean only.
```

**Value:** Algebraic obstructions are cheap to compute. This says when a zero result means that nothing is wrong.

<details><summary>Missing-result certificate</summary>

1. **Question.** Decide when replacing local solutions by formal sums loses no failure.
2. **Source.** GAP-06: "general cohomological obstruction detection" is open.
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** `cm29_three_cycle_h1_obstruction`, ANM-092 to ANM-097: single cycles and running intersection.
5. **Closest in Aleph.** `residual_of_cocycle`, `cycle_globally_unsatisfiable`: fixed small systems.
6. **Closest in Apeiron.** H4-b, cited from Abramsky and Brandenburger.
7. **Mathlib v4.35.0.** Group cohomology and Čech nerves exist in general form. No statement about set-valued solutions was found.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** From "no algebraic obstruction" to "a global solution exists".
10. **Why the present results do not settle it.** Existing results compute an obstruction on named cycles and say nothing about systems where it vanishes.
11. **A proof would unlock.** A fast filter that is allowed to answer yes.
12. **A counterexample would end.** Use of a vanishing obstruction as a certificate of consistency.
13. **Uncertainty about novelty.** False negatives over the integers are reported in the literature on contextuality. A classification was not found.

</details>

### 035 — Contracts that assume each other

**Output:** `035_circular_contracts.lean`  
**Programme:** Compositional verification  
**Priority:** High  
**Reasoning:** Fugu Max V2 Max

```text
Decide when components that each assume the promises of the others may
be combined.

SUPPLIED
An alphabet Σ. A trace is a function ℕ → Σ. A property is a set of traces.
For a property P and n, P holds up to n on w when some trace in P agrees
with w below n. A component i has an assumption A_i and a promise G_i. It
is a set M_i of traces such that for each w ∈ M_i and n: if A_i holds up to
n on w then G_i holds up to n + 1 on w. There are finitely many components.

PROBLEM
Find exact conditions on A and G under which every trace in all M_i
satisfies every G_i when the promises of the others imply each A_i.

TARGETS
1. A circular rule: the conclusion holds for a class of properties that
   you define by a condition on prefixes. Prove it.
2. Show that the class is as large as possible: for a property G outside
   it, build assumptions and components that satisfy the premises and
   violate the conclusion.
3. Completeness: if the intersection of given sets M_i lies in a goal
   property, decide whether contracts exist that prove it by the rule.
4. The same question when each contract may mention only the variables
   its component shares with others, for Σ a product of finite sets.
5. Replace the delay of one step by a well founded order on events, and
   find what the order must satisfy.

CONVERSES
If the circular rule is sound for G₁, ..., G_k together, is it sound for
each alone?

COUNTERMODELS REQUIRED
Two components, each honest, whose combination breaks a promise about
eventual behaviour. A failure of the rule when the delay is removed. A
failure of completeness in target 4, or a proof.

DEGENERATE CASES
No components. A_i empty. G_i all traces. Σ with one letter. M_i empty.

GENERALIZATION
Let the promise hold with a numeric loss at each step, and bound the
total loss of the combination.

COMPUTATION
For properties given by finite automata that read prefixes, decide the
premises of the rule and return a trace when they fail.

SHORTCUTS NOT ACCEPTED
Do not assume that the components are ordered or that dependence is
acyclic. Do not assume the conclusion at step n + 1.

Return Lean only.
```

**Value:** Agents and services usually depend on each other in loops. The project has no rule for that case.

<details><summary>Missing-result certificate</summary>

1. **Question.** Decide when components that each assume the promises of the others may be combined.
2. **Source.** Investigation 9.7: ANM-022, ANM-065 and ANM-067 compose repairs in an order. Parts that rely on each other at once are not treated.
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-022 (interface summaries), ANM-065 (independent repairs), ANM-067 (acyclic invalidation).
5. **Closest in Aleph.** `contractB_to_contractA`: a fixed chain of contracts.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** No assume-guarantee rule found. `Stream'` and prefix topology are available.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** From mutual assumptions to a joint promise.
10. **Why the present results do not settle it.** The composition theorems need an order in which each part relies only on earlier ones.
11. **A proof would unlock.** Verification of loops of agents, one agent at a time.
12. **A counterexample would end.** Reuse of a component contract in a loop without a delay.
13. **Uncertainty about novelty.** Circular rules for safety properties are known. Targets 2 to 4 in this form were not found.

</details>

### 036 — Number of interface modes a composite needs

**Output:** `036_interface_modes_of_a_composite.lean`  
**Programme:** Safe reuse of operations with several inputs  
**Priority:** High  
**Reasoning:** Fugu Max V2 Max

```text
Measure what is lost when the precondition of an operation must be
stated one input at a time.

SUPPLIED
Finite types. An operation f : X × Y → Z and a demand Q ⊆ Z. Let
W = {(x, y) | f(x, y) ∈ Q}. A mode is a pair (P, P') with P × P' ⊆ W. The
mode number of W is the least number of modes whose products cover W.
Define the same for any number of inputs. A tree of operations gives a
composite with the leaves as inputs.

PROBLEM
Relate the mode number of a composite to those of its parts.

TARGETS
1. One mode is the weakest among all modes exactly when W has a stated
   simple shape. Find the shape and prove both directions.
2. Maximal modes are the closed pairs of the relation W. Every cover can
   be replaced by one of maximal modes, no larger.
3. A lower bound: a set of points of W no two of which fit in one mode.
   Prove the bound and show a gap between it and the mode number.
4. For a composite g(f(x, y), b) with demand Q: an upper bound from covers
   of g and of the preimages of f. Decide when it is exact.
5. For trees of operations each with mode number at most m, the best
   bound on the mode number of the whole in m and the size of the tree.
   Give a family showing the growth.

CONVERSES
If the composite needs one mode, must each part need one?

COUNTERMODELS REQUIRED
An operation on n-bit inputs whose mode number is 2ⁿ. A composite with
fewer modes than one of its parts.

DEGENERATE CASES
W empty. W everything. An input with one value. An empty type.

GENERALIZATION
Require the modes to be disjoint and compare the two numbers. Then allow
partial operations, with undefinedness counted as failure.

COMPUTATION
A verified search for a least cover on small finite types, with a lower
bound certificate when it stops.

SHORTCUTS NOT ACCEPTED
A joint condition on (x, y) is not a mode. Do not assume that the output of
f can be observed.

Return Lean only.
```

**Value:** Stored solution shapes carry one condition for each slot. This is the exact cost of storing them that way.

<details><summary>Missing-result certificate</summary>

1. **Question.** Measure what is lost when the precondition of an operation must be stated one input at a time.
2. **Source.** ANM-027 and ANM-117: a weakest precondition exists, but a contract with one condition for each input is stronger. The cost of that form is not measured.
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-001 with AUD-001 (closed pairs), ANM-027, ANM-117 (weakest single condition), `minCoverSize` in OnlineMemory for unary machines.
5. **Closest in Aleph.** `qCover_refutes_contractA`, a fixed instance.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** `Order.Concept` for closed pairs. No rectangle covering numbers.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** A composition law for covers by products.
10. **Why the present results do not settle it.** Weakest preconditions compose for one input. With two inputs the weakest condition is joint and leaves the interface language.
11. **A proof would unlock.** A size estimate before a library of composable steps is built.
12. **A counterexample would end.** The habit of storing one precondition for each slot.
13. **Uncertainty about novelty.** Covers by rectangles are studied in communication complexity. The composition questions 4 and 5 were not found. PHASE3 item P11 covers congruences, not covers.

</details>

### 037 — Control of the false discovery share at any stopping time

**Output:** `037_anytime_false_discovery_control.lean`  
**Programme:** Evidence and gates  
**Priority:** High, difficult  
**Reasoning:** Fugu Max V2 Extra High

```text
Find what a sequential acceptance rule can promise about its share of
false acceptances when it may be stopped at any time.

SUPPLIED
A finite probability tree of depth N with rational weights. At step t one
hypothesis arrives. It is null or not, and this is fixed in advance. The rule
sees a value p_t in [0, 1] and accepts when p_t ≤ a_t, where a_t depends on the
past. For each null t and each past, the conditional probability of
p_t ≤ u is at most u for every u. R is the number of acceptances, V the
number of null ones. A stopping time depends on the past only.

PROBLEM
Determine exactly which spending conditions on (a_t) give
E[V / max(R, 1)] ≤ q at every stopping time.

TARGETS
1. A budget condition on a_t in terms of past acceptances that gives
   E[V] ≤ q · E[max(R, 1)] at every stopping time. Prove it.
2. Decide whether the same condition gives E[V / max(R, 1)] ≤ q at every
   stopping time. If not, give a tree with exact rational values.
3. The least constant c(q, N) such that the condition of target 1 gives
   E[V / max(R, 1)] ≤ c(q, N), or upper and lower bounds that match in q or
   in N.
4. An added condition, on the joint law of the values or on the rule, that
   restores the bound q. Show that it cannot be dropped.

CONVERSES
If a rule keeps the expected share below q for every tree and every
stopping time, must it satisfy a budget condition? Which one?

COUNTERMODELS REQUIRED
A rule that controls the share at the fixed time N and not at a stopping
time. A gate that is safe while active and not after it closes.

DEGENERATE CASES
All hypotheses null. None null. q = 0. q = 1. N = 0. Stopping at once.

GENERALIZATION
Replace p-values by nonnegative values with conditional mean at most 1.

COMPUTATION
For a given finite tree and rule, compute the largest expected share over
stopping times by backward recursion in exact rationals, and prove that
the result is the maximum.

SHORTCUTS NOT ACCEPTED
Do not condition on the gate being active. Do not assume independence
without saying so. Do not use floating point.

Return Lean only.
```

**Value:** The current statement holds on average over the runs that never closed. A gate is needed for the others.

<details><summary>Missing-result certificate</summary>

1. **Question.** Find what a sequential acceptance rule can promise about its share of false acceptances when it may be stopped at any time.
2. **Source.** GAP-04 and AUD-018: the proved mean is conditional on the gate staying active.
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-045: `finite_active_fdr`, `finite_stopped_overshoot_fdr`, `finite_eprocess_markov_bound`.
5. **Closest in Aleph.** `TRegime` and `fdRefusals` are state machines without probabilities.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** Martingales, `Submartingale`, optional stopping. No false discovery rate.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** A bound on the unconditional expected share under stopping.
10. **Why the present results do not settle it.** The active-run bound averages over a selected event, and the first-support example shows it does not extend as it stands.
11. **A proof would unlock.** A gate whose report can be read at any moment.
12. **A counterexample would end.** Reading the present gate value as an error rate.
13. **Uncertainty about novelty.** Online false discovery control is an active field. Which of targets 3 and 4 are settled there was not checked.

</details>

### 038 — Success with probability one when the state is hidden

**Output:** `038_almost_sure_success_unseen_state.lean`  
**Programme:** Repair under partial observation  
**Priority:** High, difficult  
**Reasoning:** Fugu Max V2 Extra High

```text
Separate three meanings of success for a player who cannot see the
state, and find which of them depend on probabilities.

SUPPLIED
Finite sets of states, actions and observations. An observation for each
state. For each state and action a rational probability distribution on
next states. An initial state and a set T of target states that are never
left. A strategy maps finite histories of actions and observations to
actions. Success is sure when every positive-probability play reaches T,
almost sure when T is reached with probability one, and limit sure when
strategies reach T with probability at least 1 - ε for each ε > 0.

PROBLEM
Characterize almost sure success by a finite object and compare the
three notions.

TARGETS
1. Whether almost sure success from an initial state depends only on
   which probabilities are zero. Prove or refute.
2. A finite system on sets of possible states, with a fixed point on it,
   that decides almost sure success. Prove both directions.
3. From a positive answer, a strategy whose choice depends only on the
   current set of possible states. If this is false, give the least
   memory that is enough.
4. An exponential lower bound on that memory, by a family.
5. Almost sure and limit sure success differ. Give the smallest example
   you can and prove both halves with exact probabilities.

CONVERSES
Does limit sure success depend only on which probabilities are zero?

COUNTERMODELS REQUIRED
Almost sure and not sure. Limit sure and not almost sure. A state set from
which each single state can succeed and no common strategy does.

DEGENERATE CASES
The initial state in T. T empty. One observation for all states. A different
observation for each state. An action with one outcome.

GENERALIZATION
Require that a set of forbidden states is avoided surely while T is
reached almost surely.

COMPUTATION
An executable decision procedure for almost sure success on finite data,
with the strategy as output, proved correct.

SHORTCUTS NOT ACCEPTED
Do not let the strategy read the state. Do not assume that the set of possible
states is always a singleton. Define the probability of a play set by finite
sums and a limit, or by a measure that you construct.

Return Lean only.
```

**Value:** Retrying is the most common repair in practice, and it succeeds almost surely, not surely. The project cannot express that yet.

<details><summary>Missing-result certificate</summary>

1. **Question.** Separate three meanings of success for a player who cannot see the state, and find which of them depend on probabilities.
2. **Source.** GAP-03: "probabilistic winning criteria remain open".
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-015, ANM-044 with AUD-008: sure success, no probabilities.
5. **Closest in Aleph.** `probability_normalized`, `probability_at_most_one`: finite distributions only.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** `PMF`, Markov kernels, Ionescu-Tulcea. No partially observed games.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** From a fixed point on belief sets to probability one, and back.
10. **Why the present results do not settle it.** The present theorem quantifies over all plays, and a fair coin that never lands breaks it.
11. **A proof would unlock.** Verified retry plans.
12. **A counterexample would end.** Planning by sets of states if target 1 fails.
13. **Uncertainty about novelty.** Decidability of almost sure reaching under partial observation is known. A Lean proof was not found.

</details>

### 039 — Learning the weakest sound law from refutations

**Output:** `039_learning_laws_from_refutations.lean`  
**Programme:** Learning without a supplied law  
**Priority:** Critical, difficult  
**Reasoning:** Fugu Max V2 Extra High, then Fugu Ultra V2

```text
Decide when the best sound law can be found from counterexamples alone.

SUPPLIED
A countable type X of cases. A list φ₀, φ₁, ... of decidable predicates on X,
the laws that can be written. An unknown target T ⊆ X. A law φ is sound for T
when every case satisfying φ is in T. The learner is given a sequence that
lists exactly the cases outside T, in any order, with pauses allowed. After
each entry it names an index. It succeeds on T when, for each such sequence,
its index is eventually constant and names a sound law that every sound law
implies.

PROBLEM
Characterize the pairs (laws, class of targets) for which one learner
succeeds on every target in the class.

TARGETS
1. Necessary: every target in the class has a weakest sound law in the
   list. Show by example that this is not sufficient.
2. A necessary and sufficient condition in terms of finite sets of
   refuting cases, for learners that are arbitrary functions.
3. A version for computable learners, with the extra condition named.
4. If every class of laws refuted by no case in a given finite set is
   finite, a learner exists. Bound the number of changes of mind in terms
   of the order of the laws.
5. What changes when the learner may also ask "is this case in T?".

CONVERSES
If a learner succeeds that keeps its index until it is refuted, what does
this say about the order of the laws by implication?

COUNTERMODELS REQUIRED
A list where every target has a weakest sound law and no learner
succeeds. A class learnable with questions and not from refutations.

DEGENERATE CASES
T = X. T empty. A list with one law. Two indices for one law. X finite.

GENERALIZATION
Let the learner output any sound law whose loss, for a given bounded cost,
is within ε of the best.

COMPUTATION
For X finite and a finite list, an executable learner with a proved bound
on changes of mind, and a matching lower bound for one family.

SHORTCUTS NOT ACCEPTED
Do not give the learner the verdict "sound". Do not let it see cases in T
unless a target says so. Do not assume that the list is closed under
disjunction.

Return Lean only.
```

**Value:** ANM-119 shows that no finite set of passes gives soundness. This asks what failures alone can give in the long run.

<details><summary>Missing-result certificate</summary>

1. **Question.** Decide when the best sound law can be found from counterexamples alone.
2. **Source.** ANM-112, open: "learning the law from failures, without being given it".
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-117 to ANM-120: the weakest law, given a verdict for each law.
5. **Closest in Aleph.** `learned_rule_conservative`: a supplied rule.
6. **Closest in Apeiron.** H1-e uses membership and equivalence queries for automata. O6 concerns ties.
7. **Mathlib v4.35.0.** No identification in the limit.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** From a stream of failures to the weakest sound law.
10. **Why the present results do not settle it.** Every present result is given the verdict "sound" for each law, which no failure can supply.
11. **A proof would unlock.** A precise form of the question that the project is named for.
12. **A counterexample would end.** Any claim that a list of failures picks out a law.
13. **Uncertainty about novelty.** Learning from positive data is classical and is close to a mirror image. The weakest-law criterion was not found.

</details>

### 040 — The one missing equation

**Output:** `040_missing_equation.lean`  
**Programme:** Where a law comes from  
**Priority:** High  
**Reasoning:** Fugu Max V2 Max

```text
Given an equation that does not follow, find every single equation that
would make it follow.

SUPPLIED
A signature with finitely many function symbols of given arities. Ground
terms. A finite set E of ground equations and a ground goal s = t that does
not follow from E by equality and congruence. A ground equation e is a
repair when the goal follows from E with e added. A repair e is at least as
weak as e' when e follows from E with e' added.

PROBLEM
Describe all repairs up to equivalence over E.

TARGETS
1. Decide whether every repair is at least as strong as a repair whose two
   sides are subterms of E, s or t. Prove it or give a counterexample and
   the least correction.
2. A finite list of repairs such that each repair is at least as strong as
   one on the list. Prove completeness of the list.
3. When a weakest repair other than the goal's own class exists, and when
   the goal itself is the only weakest one.
4. A bound on the number of incomparable repairs in the size of the input,
   with a family close to it.
5. For equations with variables, show how the statement of target 1 fails.

CONVERSES
Which finite sets of equations arise as the complete list for some E and
goal?

COUNTERMODELS REQUIRED
Two incomparable repairs, both strictly stronger than the goal. A goal
where the subterm at which leftmost rewriting stops is on no side of any
listed repair.

DEGENERATE CASES
E empty. s = t already provable. Constants only. Symbols of arity zero.
s a subterm of t.

GENERALIZATION
Two missing equations in place of one.

COMPUTATION
Congruence closure on finite sets of ground terms, proved sound and
complete, and a procedure for the list of target 2 that uses it.

SHORTCUTS NOT ACCEPTED
Returning s = t alone does not answer target 2 without a proof that the list
is complete. Do not assume E is confluent. Do not bound term depth silently.

Return Lean only.
```

**Value:** It replaces a heuristic about stuck rewrites by a complete list, or shows that no such list exists.

<details><summary>Missing-result certificate</summary>

1. **Question.** Given an equation that does not follow, find every single equation that would make it follow.
2. **Source.** ANM-115, draft: the subterm at which a rewrite got stuck yields a short list of candidate laws.
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-106 to ANM-111, ANM-115 (draft), ANM-116 (open).
5. **Closest in Aleph.** `normal_form_unique_of_terminating`, congruences on words. No ground congruence closure.
6. **Closest in Apeiron.** R2: which operation breaks an agreeing pair.
7. **Mathlib v4.35.0.** `FirstOrder.Language.Term`, `Con`. The `grind` and `cc` tactics are not verified procedures on data.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** A complete finite set of candidate equations.
10. **Why the present results do not settle it.** The draft looks at one subterm of one failed rewrite. Nothing shows that other repairs do not exist.
11. **A proof would unlock.** A verified proposal step for law discovery on ground data.
12. **A counterexample would end.** The stuck-subterm heuristic, if target 1 fails.
13. **Uncertainty about novelty.** Abduction for ground equality has been studied. Completeness over subterms was not found in the sources here.

</details>

### 041 — When greedy acquisition is best under prerequisites

**Output:** `041_greedy_acquisition_with_prerequisites.lean`  
**Programme:** Optimal acquisition  
**Priority:** High  
**Reasoning:** Fugu Max V2 Max

```text
Find exactly when the cheapest next step leads to the cheapest whole.

SUPPLIED
A finite type U of capabilities. A family L of finite subsets of U, the states
that can be built, containing ∅. L is accessible when each nonempty member
has an element whose removal stays in L. A complete state is a maximal member
of L. A weight is a function w : U → ℚ. The greedy rule starts at ∅ and adds an
element of least weight among those that keep the state in L, until none can
be added. Ties are broken in any way.

PROBLEM
Characterize the families L for which, for every weight, every run of the
greedy rule ends in a complete state of least total weight.

TARGETS
1. For L closed under subsets, the exact exchange condition. Prove both
   directions.
2. For accessible L that need not be closed under subsets, an exact
   condition stated on L without mention of weights or runs.
3. The same for weights that are nonnegative, and for the largest single
   weight in place of the sum. Compare the classes.
4. Given an upward closed goal by its minimal obstructions, a condition on
   the obstructions for greedy removal to be best for every weight.

CONVERSES
If greedy is best for all weights with values 0 and 1, is it best for all?

COUNTERMODELS REQUIRED
An accessible family where every complete state has the same size and greedy
fails. A prerequisite order on U where greedy fails. A family where greedy is
best for the largest weight and not for the sum.

DEGENERATE CASES
L = {∅}. U empty. Equal weights. Complete states of different sizes. L not
accessible.

GENERALIZATION
Bound the ratio between the greedy result and the best one by a number that
measures how far L is from the condition.

COMPUTATION
A procedure that decides the condition of target 2 for a listed L and returns
a weight on which greedy fails when it does not hold.

SHORTCUTS NOT ACCEPTED
Do not assume that L is closed under subsets after target 1. Do not assume
distinct weights. Do not define the condition by greedy runs.

Return Lean only.
```

**Value:** Greedy repair is what an engine does by default. This is the test for when the default is right.

<details><summary>Missing-result certificate</summary>

1. **Question.** Find exactly when the cheapest next step leads to the cheapest whole.
2. **Source.** ANM-060 and `cm19_5_greedy_set_cover_suboptimal`: greedy removal gives a minimal set, not a cheapest one (investigation 9.3).
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-007 (exhaustive optimum), ANM-060 (a minimal set), ANM-067 (order of repairs).
5. **Closest in Aleph.** `MatroidProphet/GreedyOptimal.lean` proves greedy is best for matroids. The converse and prerequisites are absent.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** `Matroid` with its exchange axioms. No greedy theorem and no greedoids.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** A necessary and sufficient condition on families with prerequisites.
10. **Why the present results do not settle it.** The matroid theorem needs closure under subsets, which prerequisites break.
11. **A proof would unlock.** Permission to act step by step without a global search.
12. **A counterexample would end.** Greedy repair on any menu that fails the test.
13. **Uncertainty about novelty.** The literature on greedoids has an exact characterization. It was not found in Lean.

</details>

### 042 — The gap between separate obstructions and real cost

**Output:** `042_and_or_cost_gap.lean`  
**Programme:** Quantitative obstruction duality  
**Priority:** High  
**Reasoning:** Fugu Max V2 Max

```text
Measure how far disjoint obstructions can fall short of the cost of a
derivation when steps need several inputs.

SUPPLIED
A finite type of facts, a start set and a target fact. Finitely many rules,
each with a finite set of premises, one conclusion and a cost in ℕ. A set of
rules is enough when the target is derivable from the start set with it. Its
cost is the sum of its members, each counted once. A cut is a set of rules
that meets every set that is enough. A packing gives each cut a weight in ℕ
such that for each rule the weights of the cuts containing it sum to at
most its cost.

PROBLEM
Compare the least cost of a set that is enough with the largest total weight
of a packing.

TARGETS
1. The packing total never exceeds the cost.
2. If every rule has at most one premise, equality, with a procedure that
   returns both sides.
3. A family with premises of size two in which the ratio is unbounded, with
   the growth rate in the number of rules. Give an upper bound of the
   same form if you can.
4. The same comparison for packings with rational weights.
5. A class of rule systems that contains those of target 2, allows several
   premises and still has equality. Describe it by structure.

CONVERSES
If equality holds for every cost function on a fixed system, what does this
say about the system?

COUNTERMODELS REQUIRED
Equality for costs all equal to 1 and a gap for other costs. A rational
packing strictly better than every packing in ℕ.

DEGENERATE CASES
The target in the start set. The target not derivable. Rules without
premises. Zero costs. A rule with its conclusion among its premises.

GENERALIZATION
Charge a rule each time it is used in a derivation tree, and decide whether
equality returns.

COMPUTATION
For small systems, exact least cost with a derivation, and the best packing
found together with a proof of the gap.

SHORTCUTS NOT ACCEPTED
Do not state strong duality for all systems. Do not count a shared rule twice
in target 1. Do not use a set of cuts chosen after the optimum is known as a
hypothesis.

Return Lean only.
```

**Value:** Disjoint obstructions are the usual lower bound for repair cost. This says how misleading the bound can be.

<details><summary>Missing-result certificate</summary>

1. **Question.** Measure how far disjoint obstructions can fall short of the cost of a derivation when steps need several inputs.
2. **Source.** ANM-065: `packing_strictly_below_transversal` shows a gap, with no measure and no class without it.
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** DirectedQuantitativeDuality (015) for graphs, ANM-065 (one gap), ANM-016 (existence, no cost).
5. **Closest in Aleph.** `qCover` witnesses. No cost duality for rules with several premises.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** Linear programming duality is absent in this version. Farkas-type lemmas exist for cones.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** The size of the gap, and a class beyond graphs without one.
10. **Why the present results do not settle it.** The graph theorem uses distance layers, and rules with two premises have no distance.
11. **A proof would unlock.** Honest lower bounds on repair cost.
12. **A counterexample would end.** Cost estimates that add up separate obstructions.
13. **Uncertainty about novelty.** Hardness results for minimum derivations suggest large gaps. The exact form asked for in target 5 was not found.

</details>

### 043 — Distance from a table to a common account

**Output:** `043_distance_to_a_common_account.lean`  
**Programme:** Quantitative globalization  
**Priority:** Medium, difficult  
**Reasoning:** Fugu Max V2 Max

```text
Compute how far a table of pairwise behaviours is from any single joint
account.

SUPPLIED
A finite graph with vertices as two-valued variables with values in {-1, 1}.
A table gives each edge {i, j} a rational probability distribution P_ij on the
values of i and j. It is consistent when P_ij and P_ik have the same
distribution for i. An account is a probability distribution on all
assignments, and its table is the family of its edge marginals. The distance
between two tables is the largest total variation distance over the edges. A
table is balanced when each variable takes each value with probability 1/2.

PROBLEM
Compute the least distance from a consistent table to the table of an account.

TARGETS
1. For a cycle with n ≥ 3 edges and balanced tables: an exact formula, with a
   nearest account given explicitly.
2. For a cycle and consistent tables that need not be balanced: an exact
   formula, or matching bounds.
3. For every graph, the distance is zero whenever it is zero on each cycle,
   or a counterexample with the fewest vertices.
4. A class of graphs, larger than cycles and trees, on which the distance is
   the largest of the distances on its cycles. Decide whether this holds for
   graphs without a minor that you name.

CONVERSES
Do the distances on all cycles determine the table up to change of sign of
variables?

COUNTERMODELS REQUIRED
A table that is not consistent, satisfies every cycle condition and lies at
positive distance. A balanced table on a complete graph for which all cycles
have distance zero and the distance is positive, or a proof that none exists.

DEGENERATE CASES
A graph with no edges. A tree. Deterministic tables. Distance exactly zero on
the boundary of a cycle condition.

GENERALIZATION
Variables with m values, for the cycle only.

COMPUTATION
For a cycle, an executable function that returns the distance, a nearest
account and a linear functional that certifies the lower bound.

SHORTCUTS NOT ACCEPTED
Do not prove only the case n = 4. Do not define the distance over tables of
one sign pattern. A lower bound without an account that attains it is not an
exact value.

Return Lean only.
```

**Value:** It turns the one sharp number in section 6 into a function of the shape of the system.

<details><summary>Missing-result certificate</summary>

1. **Question.** Compute how far a table of pairwise behaviours is from any single joint account.
2. **Source.** ANM-124: exact distance for one balanced two-by-two table.
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-124 (n = 4, balanced), ANM-099, ANM-100.
5. **Closest in Aleph.** `c10_k4_three_color_closed_walk_no_global`: a logical case, no distance.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** No correlation or cut polytopes. The external `cslib` copy has the cut polytope for extension complexity.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** The exact distance for longer cycles, unbalanced tables and general graphs.
10. **Why the present results do not settle it.** The proof of ANM-124 enumerates the 16 assignments of one cycle and one sign pattern.
11. **A proof would unlock.** A numeric measure of how inconsistent a set of pairwise reports is.
12. **A counterexample would end.** The use of cycle checks alone on dense graphs.
13. **Uncertainty about novelty.** The polytopes are well studied. Exact distances in this norm were not found. PHASE3 item P17 is one table on the cycle of length four.

</details>

## 4. Recommended order

| Order | Target | Reason |
|---:|---|---|
| 1 | [039](#039--learning-the-weakest-sound-law-from-refutations) Learning the weakest sound law from refutations | The open question of section 8 |
| 2 | [031](#031--repairs-that-must-hit-some-sets-and-avoid-others) Repairs that must hit some sets and avoid others | The condition left open in section 7 |
| 3 | [029](#029--invariants-drawn-from-a-fixed-language) Invariants drawn from a fixed language | What a missing certificate means |
| 4 | [032](#032--termination-when-repair-changes-its-own-measure) Termination when repair changes its own measure | The first result about self-changing systems |
| 5 | [033](#033--how-many-pieces-must-agree-before-all-do) How many pieces must agree before all do | Fixes the size of joint checks |
| 6 | [030](#030--alternation-depth-of-goals-and-layered-obstructions) Alternation depth of goals and layered obstructions | Extends the finished obstruction theory |
| 7 | [040](#040--the-one-missing-equation) The one missing equation | Can refute a draft claim early |
| 8 | [036](#036--number-of-interface-modes-a-composite-needs) Number of interface modes a composite needs | Sets the format for stored operations |
| 9 | [035](#035--contracts-that-assume-each-other) Contracts that assume each other | Covers loops of components |
| 10 | [038](#038--success-with-probability-one-when-the-state-is-hidden) Success with probability one when the state is hidden | Covers retry |
| 11 | [034](#034--when-an-algebraic-obstruction-sees-every-failure-to-glue) When an algebraic obstruction sees every failure to glue | Depends on taste in algebra; high risk |
| 12 | [041](#041--when-greedy-acquisition-is-best-under-prerequisites) When greedy acquisition is best under prerequisites | A converse and an extension of a finished theorem |
| 13 | [037](#037--control-of-the-false-discovery-share-at-any-stopping-time) Control of the false discovery share at any stopping time | Self-contained probability |
| 14 | [042](#042--the-gap-between-separate-obstructions-and-real-cost) The gap between separate obstructions and real cost | Self-contained combinatorics |
| 15 | [043](#043--distance-from-a-table-to-a-common-account) Distance from a table to a common account | Extends one sharp number |

The order is one of value. No target waits for another.

## 5. Expected files

- `029_invariant_language_completeness.lean`
- `030_alternation_depth_of_goals.lean`
- `031_two_sided_repair_certificates.lean`
- `032_termination_under_revision.lean`
- `033_consistency_order_of_a_hypergraph.lean`
- `034_algebraic_obstruction_completeness.lean`
- `035_circular_contracts.lean`
- `036_interface_modes_of_a_composite.lean`
- `037_anytime_false_discovery_control.lean`
- `038_almost_sure_success_unseen_state.lean`
- `039_learning_laws_from_refutations.lean`
- `040_missing_equation.lean`
- `041_greedy_acquisition_with_prerequisites.lean`
- `042_and_or_cost_gap.lean`
- `043_distance_to_a_common_account.lean`

A returned file is evidence only after it is compiled here, its `#print axioms` output is read, and each
theorem type is compared with the target. Run `StatementCensus.lean` on it, then add it to a Lake target.

## 6. How the targets were chosen

**Searched.** The 4,143 declarations of Anomalon by type, the ledgers and Lean of Apeiron, the Lean text of
`fm/lean`, and Mathlib v4.35.0. AlephIR exported 6,992 Anomalon, 16,151 Aleph and 78 Apeiron records. It has no query by
goal, so its records were searched by declared name, and by statement shape for pairs that already exist.
A search that finds nothing does not show that a result is new. Item 13 of each certificate says what is left open.

**Set aside.**

| Candidate | Reason |
|---|---|
| Undecidability of word rewriting (from AUD-007) | Aleph already has it for one fixed rule set: `GenesisComputation.Universal.reach_irreducible_not_computable` |
| Monotone acquisition, search by counterexample, repair cuts, games, gluing on trees, quotients, compact separation, order of repairs, directed duality | Finished targets 001 to 017 and 019 |
| Tag counts and chromatic numbers, stability radius, infinite constraint families | Finished; now ANM-121 to ANM-123 |
| Weakest precondition from given verdicts | Finished target 028, ANM-117 to ANM-120 |
| Skeleton determination, adaptive questions, approximate decoding, support after withdrawal | Items P31, P05, P12 and P03 of [PHASE3](https://github.com/dbccpage/omega_codex/blob/a8b16d1340/atlas/000-ANOMALON/foundations/recovered_mathematics/PHASE3.md) |
| Changing a demand, discovery of new letters, a cost for comprehension | Apeiron questions O1, O3 and O5 |
| What reports about k elements at a time can express | Kept in reserve: large, and less tied to a claim of the paper |
| Bridges for the four remaining pairs of repeated files | Work, not a question. Listed in the audit |
