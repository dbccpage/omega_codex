# 031 — Repairs that must hit some sets and avoid others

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
