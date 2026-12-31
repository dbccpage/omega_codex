---
documentation_contract: education-documentation/v1
title: "CODA Level 03: Finite Obstruction Calculus (FOC)"
kind: mathematical-reference
level: 3
status: active
maturity: research
claim_status: verified
authority_effect: "None"
source_paths:
  - atlas/ANA-100-CODA/paper.md
  - atlas/ANA-100-CODA/paper_claim_ledger.md
---

# CODA Level 03: Finite Obstruction Calculus (FOC)

**AuthorityEffect:** None.  
**Level:** Level 03 (FOC)  
**CODA Reference:** §4.1  
**Claim ID:** CODA-05

**What is proved here:** CODA-05 has a Lean proof over the reals. The grade names and their readings are declared labels. Section 3 is an analogy, not a proof.

---

## 1. Schematic & Conceptual Architecture

![Level 03: Finite Obstruction Calculus (FOC)](../../ANA-100-CODA/images/coda_03_foc_cochain_trichotomy.svg)

The diagram is a schematic. It is not evidence for any claim on this page.

FOC is an algebraic extension in CODA: it adds finite-dimensional real vector spaces and linear maps forming a cochain complex, so that what remains after a repair has a size.

---

## 2. Mathematical Presentation

1. **Cochain Complex** (real, finitely many coordinates):
   $$C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2, \quad U^2 \xrightarrow{a_2} C^2, \quad d_1 d_0 = 0$$
   With strictly positive weights $w_i$ defining $\|v\|_{1,w} = \sum_i w_i |v_i|$.

2. **Quotient Diagnostics:**
   $$\Phi_1([x]) = \min_f \|x + d_0 f\|_{1,w_1}, \qquad \Gamma_2([d_1 x]) = \min_u \|d_1 x + a_2 u\|_{1,w_2}$$

3. **CODA-05 (Trichotomy Theorem):**
   Exactly one of three grades holds:

   | Grade | Condition | Meaning within this packet |
   |---|---|---|
   | `ExactRepair` | $\Phi_1 = 0$ | A declared stage-one repair removes the vector. |
   | `CoherentResidual` | $\Phi_1 > 0, \Gamma_2 = 0$ | The first class remains; the next defect is stage-two repairable. |
   | `NonclosedDefect` | $\Phi_1 > 0, \Gamma_2 > 0$ | Both quotients detect a remaining class. |

   The fourth sign pattern, $\Phi_1 = 0$ with $\Gamma_2 > 0$, cannot occur: $\Phi_1 = 0$ and positive weights give $x = -d_0 f$ for some $f$, so $d_1 x = -d_1 d_0 f = 0$.

   - **Terms:** finitely many coordinates, strictly positive weights, linear repair subspaces (which are closed), $d_1 d_0 = 0$.
   - **Status:** Lean theorem [`trichotomy`](../lean4/LevelClaimsMathlib.lean#L126); attainment [`qval_attained`](../lean4/LevelClaimsMathlib.lean#L75); zero exactly on the repair subspace [`qval_eq_zero_iff`](../lean4/LevelClaimsMathlib.lean#L85); dependence on the class only [`values_class_invariant`](../lean4/LevelClaimsMathlib.lean#L145). The Lean files linked on this page are part of the default builds in [lean4](../lean4/README.md), Lean 4.35.0.
   - **Not proved:** that a minimum for rational data is attained at a rational point, and any algorithm that computes the minima. The companion code implements one explicit packet.

---

## 3. Connection to Genesis & S(n)

An analogy only; nothing here is derived from CODA-05.

- The [S(n) level table](../../../omega_engine_operads/skills/governance-pfp/references/sn_mssn_level_decomposition_and_epochs.md) lists a "Discrete Hodge Decomposition" at its Level 18, over $\mathbb{Q}$. That is an inner-product ($\ell^2$) statement, not the $\ell^1$ quotient values above.

---

## 4. What This Level Supports

- A three-way diagnostic over finite-dimensional real vector spaces.
- Attained minima over the affine repair sets $x + \operatorname{im} d_0$ and $d_1 x + \operatorname{im} a_2$.
- Grades that exclude one another and cover every case.

## 5. What This Level Does Not Support

- General optimizers or infinite-dimensional settings.
- Nonlinear, incompletely enumerated, or nonclosed repair sets.
- Authority from low defect values.

## 6. Narrowest Defensible Claim

For finitely many real coordinates, strictly positive weights, linear repair subspaces and $d_1 d_0 = 0$, the three FOC grades are disjoint and exhaustive, with minima attained.

## 7. Next Test Needed

Verify optimality via independent primal-dual certificate checking (Level 04).
