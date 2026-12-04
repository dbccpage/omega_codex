---
doc: 017_retraction_obstruction_calculus.md
status: published_living_document
authority_effect: None
document_class: CHAPTER_STEM_PAPER
paper_id: "PO-017"
series: "004_projection_obstruction / 017_retraction_obstruction_calculus"
series_position: "PO-017"
date: "2026-08-09"
version: "v1.0.0"
---

# Paper 017 (PO-017): Retraction Obstruction Calculus

**Series:** `004_projection_obstruction` / `PO-017`  
**Author:** Jeremy H. Carroll  
**Date:** 2026-08-09  
**Version:** v1.0.0  
**AuthorityEffect:** `None`  

---

> **Scope Fence & Claim Discipline.** This manuscript formalizes the mathematical hierarchy of retraction maps and proves that retraction failure corresponds to an endomorphism cohomology class $[\epsilon] \in H^0(\operatorname{End}(C^\bullet))$. All statements are demonstrated strictly within declared finite cochain models. `AuthorityEffect: None` holds unconditionally.

---

## Abstract

Several distinct algebraic structures are frequently conflated under the informal umbrella of "retraction." We establish a strict mathematical hierarchy distinguishing projections, sections, idempotents, chain retractions, deformation retracts, and normalized contractions.

We prove that for chain maps $i \colon D^\bullet \to C^\bullet$ and $r \colon C^\bullet \to D^\bullet$ satisfying $r \circ i = 1_D$, the defect operator $\epsilon = 1_C - i \circ r$ is a degree-zero cocycle in the endomorphism complex $\operatorname{End}(C^\bullet)$. The existence of a chain homotopy $h$ making $(i, r, h)$ a deformation retract is precisely the condition that the cohomology class $[\epsilon]$ vanishes in $H^0(\operatorname{End}(C^\bullet))$. The quantitative retraction defect functional is $\Phi_{\mathrm{ret}}(\epsilon) = \inf_h |\epsilon - (dh + hd)|$. Furthermore, we demonstrate that $(ir)^2 = ir$ follows algebraically from $ri = 1_D$, establishing that separate idempotence checks are implementation checksums rather than independent mathematical obligations.

---

## 1. Hierarchy of Retraction Structures

We freeze the formal hierarchy of map data, governing laws, and operational roles:

| Datum | Governing Law | Operational Role |
| :--- | :--- | :--- |
| **Projection** ($p \colon X \to Y$) | Typing only | Reduced representation |
| **Section** ($i \colon Y \to X$) | $p \circ i = 1_Y$ | Selected choice of representative |
| **Idempotent** ($e = i \circ p$) | $e^2 = e$ | Subspace/image projection |
| **Chain Retraction** ($r, i$) | $r \circ i = 1_D$, $r, i$ chain maps | $D^\bullet$ is a chain-level retract of $C^\bullet$ |
| **Deformation Retract** | $1_C - i \circ r = dh + hd$ | $C^\bullet$ and $D^\bullet$ have equivalent cohomology |
| **Normalized Contraction** | additionally $h \circ i = 0$, $r \circ h = 0$, $h^2 = 0$ | Stable composition & perturbation transfer |

---

## 2. Endomorphism Cohomology of Retraction Failure

Let $C^\bullet$ be a cochain complex with differential $d$, and let $D^\bullet$ be a smaller complex. Let $i \colon D^\bullet \to C^\bullet$ and $r \colon C^\bullet \to D^\bullet$ be chain maps ($d_C \circ i = i \circ d_D$ and $d_D \circ r = r \circ d_C$) satisfying $r \circ i = 1_D$.

Define the defect endomorphism:
\[
\epsilon = 1_C - i \circ r \in \operatorname{End}^0(C^\bullet).
\]

### Theorem 2.1 (Retraction Failure as Endomorphism Cocycle)
1. The defect operator $\epsilon$ is a degree-zero cocycle in the endomorphism complex $\operatorname{End}(C^\bullet)$, meaning $d_{\operatorname{End}}(\epsilon) = [d_C, \epsilon] = d_C \epsilon - \epsilon d_C = 0$.
2. A chain homotopy $h \in \operatorname{End}^{-1}(C^\bullet)$ exists satisfying $1_C - i \circ r = d_C h + h d_C$ if and only if the cohomology class of $\epsilon$ vanishes:
\[
[\epsilon] = 0 \in H^0(\operatorname{End}(C^\bullet)).
\]

*Proof.*
For (1): $d_C \epsilon = d_C (1_C - i r) = d_C - d_C i r = d_C - i d_D r = d_C - i r d_C = (1_C - i r) d_C = \epsilon d_C$. Hence $[d_C, \epsilon] = 0$.
For (2): By definition of coboundary in the endomorphism complex, $d_{\operatorname{End}}(h) = d_C h + h d_C$. Thus $1_C - i r = d_C h + h d_C \iff \epsilon = d_{\operatorname{End}}(h) \iff [\epsilon] = 0 \in H^0(\operatorname{End}(C^\bullet))$. $\blacksquare$

### Definition 2.2 (Quantitative Retraction Defect Functional)
Given an observer norm $|\cdot|$ on $\operatorname{End}(C^\bullet)$, the quantitative retraction failure functional is:
\[
\Phi_{\mathrm{ret}}(\epsilon) = \inf_{h \in \operatorname{End}^{-1}(C^\bullet)} |\epsilon - (d_C h + h d_C)|.
\]
Thus the retraction solver is another instance of quotient-minimization in an endomorphism complex, analogous to $\Phi_1$.

---

## 3. Detailed Algebraic Proofs & Conventions

### Lemma 3.1 (Idempotence Redundancy)
If $r \circ i = 1_D$, then $e = i \circ r$ is automatically idempotent ($e^2 = e$).

*Proof.*
\[
e^2 = (i \circ r) \circ (i \circ r) = i \circ (r \circ i) \circ r = i \circ (1_D) \circ r = i \circ r = e. \quad \blacksquare
\]
*Note:* The separate idempotence check is valuable as a numerical/implementation checksum, but it is algebraically redundant given $r \circ i = 1_D$.

### Convention 3.2 (Normalized / Special Contraction)
When a system claims a *normalized contraction* (or *special deformation retract*), it must explicitly satisfy:
\[
r \circ i = 1_D, \qquad 1_C - i \circ r = d_C h + h d_C, \qquad h \circ i = 0, \qquad r \circ h = 0, \qquad h^2 = 0.
\]

---

## 4. Refusal Box / Anti-Kernel

$$\boxed{\begin{aligned}
&\text{Refuses: Continuous manifold fundamentalism, arbitrary metric assumptions, automatic RH/quantum proofs,} \\
&\text{un-bounded Hilbert space reductions, identification of toy Hamiltonians with continuum quantum gravity, or universal authority.}
\end{aligned}}$$

---

## 5. Artifact Summary & Claim Hygiene

1. **What it supports:** Shows that for chain maps $r \circ i = 1_D$, $\epsilon = 1_C - ir$ is a degree-0 cocycle in $\operatorname{End}(C^\bullet)$, that homotopy existence is equivalent to $[\epsilon] = 0 \in H^0(\operatorname{End}(C^\bullet))$, and that $(ir)^2 = ir$ is an algebraic identity.
2. **What it does not support:** Does not show that every chain map pair $(i, r)$ admits a null-homotopy $h$.
3. **Narrowest defensible claim:** Retraction failure is quantified by $\Phi_{\mathrm{ret}}(\epsilon) = \inf_h |\epsilon - (dh+hd)|$ in finite cochain endomorphism complexes.
4. **Next test needed:** Python/Matrix endomorphism script evaluating $\Phi_{\mathrm{ret}}$ for toy chain complexes.
