---
documentation_contract: education-documentation/v1
title: "CODA Level 06: Local-to-Global Obstruction (OR)"
kind: mathematical-reference
level: 6
status: active
maturity: research
claim_status: verified
authority_effect: "None"
source_paths:
  - atlas/ANA-100-CODA/paper.md
  - atlas/ANA-100-CODA/paper_claim_ledger.md
---

# CODA Level 06: Local-to-Global Obstruction (OR)

**AuthorityEffect:** None.  
**Level:** Level 06 (Gluing)  
**CODA Reference:** §5.2  
**Claim ID:** CODA-08

**What is proved here:** CODA-08, the solution counts and the cycle criterion have Lean proofs. The list of consequences is prose, and section 3 gives analogies.

---

## 1. Schematic & Conceptual Architecture

![Level 06: Local-to-Global Obstruction (OR)](../../ANA-100-CODA/images/coda_06_or_gluing_obstruction.svg)

The diagram is a schematic. It is not evidence for any claim on this page. Its label "4 local" counts the 4 assignments to all three vertices that satisfy one edge equation, not 4 solutions on the edge.

OR (Omniversal Re-Presentation) is illustrated here by one finite system in which **each edge equation can be solved and the three together cannot**.

---

## 2. Mathematical Presentation

1. **CODA-08 (Explicit Gluing Obstruction):**
   - Three vertices carry values $s_0, s_1, s_2 \in \mathbb{F}_2$. Impose:
     $$s_0 + s_1 = 0, \quad s_1 + s_2 = 0, \quad s_2 + s_0 = 1$$
   - **Theorem:** Each edge equation has solutions, but the three equations have no common solution.
   - **Proof:** $s_0 = s_1 = s_2$ from the first two, contradicting the third. Equivalently, summing in $\mathbb{F}_2$ gives $0 = 1$.
   - **Counts:** each edge equation has 2 solutions on its own two vertices, 4 among the 8 assignments to all three vertices; the three equations have 0 common solutions. The count of 4 is proved for the edge $s_0, s_1$; the other two follow by renaming the vertices.
   - **Status:** Lean theorems [`triangle_each_edge_satisfiable`](../lean4/LevelClaims.lean#L119), [`triangle_no_global_section`](../lean4/LevelClaims.lean#L116), [`edge_satisfiable`](../lean4/LevelClaims.lean#L124), [`solutions_on_the_edge`](../lean4/LevelClaims.lean#L130), [`solutions_on_three_vertices`](../lean4/LevelClaims.lean#L136). No axioms. The Lean files linked on this page are part of the default builds in [lean4](../lean4/README.md), Lean 4.35.0.

2. **Cycles of any length:** for equations $s_i + s_{i+1} = b_i$ ($i < n$) around a cycle with $s_n = s_0$, a solution exists exactly when $\sum_i b_i = 0$ in $\mathbb{F}_2$.
   - **Status:** Lean theorem [`cycle_solvable_iff`](../lean4/LevelClaims.lean#L158) (`propext`).

3. **Consequences:**
   - Averaging the three edge verdicts does not change the system, which stays contradictory.
   - To obtain a solution one must change a constraint or change the representation; otherwise the obstruction is kept.
   - Each such change alters the stated problem and belongs in the loss records.

---

## 3. Connection to Genesis & S(n)

Analogies only.

- [Genesis Level 23](../../ANA-000-ALEPH/levels/gen/23_observer_descent_gluing.md) is a two-chart gluing example: records that agree on the shared locus glue uniquely, and unequal overlap values prohibit a glued triple. CODA-08 is different: no family of edge solutions that agrees on shared vertices exists at all.
- The [epoch table](../../../omega_engine_operads/skills/governance-pfp/references/sn_mssn_level_decomposition_and_epochs.md) places sheaf descent in its Epoch I. Nothing about it is proved here.

---

## 4. What This Level Supports

- An explicit finite counterexample to "locally solvable implies globally solvable".
- For a single cycle of equations over $\mathbb{F}_2$: no solution exactly when the right-hand sides have odd sum. This says nothing about other constraint systems.

## 5. What This Level Does Not Support

- Construction of a sheaf gluing axiom (this is a counterexample to naive assembly, not a sheaf theory).
- Repair of the contradiction by averaging or interpolation.

## 6. Narrowest Defensible Claim

On a cycle of equations $s_i + s_{i+1} = b_i$ over $\mathbb{F}_2$, an odd sum of the $b_i$ rules out a common solution, although (for cycles of length at least 2) each equation alone has one.

## 7. Next Test Needed

Test whether finite samples can determine continuum integrals (Level 07).
