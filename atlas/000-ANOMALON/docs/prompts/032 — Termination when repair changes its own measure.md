# 032 — Termination when repair changes its own measure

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
