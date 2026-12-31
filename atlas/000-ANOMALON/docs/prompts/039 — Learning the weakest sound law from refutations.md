# 039 — Learning the weakest sound law from refutations

## SYSTEM PROMPT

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

## USER PROMPT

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
