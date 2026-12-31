# 040 — The one missing equation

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
