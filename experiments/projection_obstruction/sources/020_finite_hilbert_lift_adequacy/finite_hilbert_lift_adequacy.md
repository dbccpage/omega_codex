---
doc: 020_finite_hilbert_lift_adequacy.md
status: published_living_document
authority_effect: None
document_class: CHAPTER_STEM_PAPER
paper_id: "PO-020"
series: "004_projection_obstruction / 020_finite_hilbert_lift_adequacy"
series_position: "PO-020"
date: "2026-08-09"
version: "v1.0.0"
---

# Paper 020 (PO-020): Finite Hilbert-Lift Adequacy and Truncation Leakage

**Series:** `004_projection_obstruction` / `PO-020`  
**Author:** Jeremy H. Carroll  
**Date:** 2026-08-09  
**Version:** v1.0.0  
**AuthorityEffect:** `None`  
**Cross-Reference:** `omega_research/programs/003_quantum_foundations/qm_020_born_normalization_and_conditional_hilbert_lift`

---

> **Scope Fence & Claim Discipline.** This manuscript formalizes finite Hilbert-complex obstruction cohomology, proves the finite-subspace truncation leakage identity $L_P = P A^\dagger (1-P) A P$, and establishes adequacy bounds for subspace reductions. All statements are demonstrated strictly within declared finite Hilbert space models. `AuthorityEffect: None` holds unconditionally; no un-bounded continuum quantum gravity or mystical wave-function collapse is claimed.

---

## Abstract

We distinguish Gromov–Witten quantum cohomology from **Hilbert-complex obstruction cohomology** (BRST-style constraint cohomology / quantum-represented cochain OEARS).

Given a finite Hilbert complex $Q^2 = 0$ with inner product $\langle \cdot, \cdot \rangle$, we construct the combinatorial Laplacian $\Delta_Q = Q Q^\dagger + Q^\dagger Q$, whose kernel represents cohomology classes via finite harmonic modes. For a system of constraint operators $\{A_a\}$, we specify the non-cancelling spectral operator $H_\Omega = \sum_a A_a^\dagger W_a A_a$ ($W_a \succ 0$). We prove the **Finite-Subspace Projection-Obstruction Identity**: for an orthogonal projector $P$ onto an active subspace $\mathcal{H}_P$, $P A^\dagger A P = (PAP)^\dagger(PAP) + P A^\dagger (1-P) A P$. The non-negative term $L_P = P A^\dagger (1-P) A P \succeq 0$ is the exact **truncation leakage obstruction** measuring what the finite Hilbert subspace discarded. This establishes precise criteria for when finite Ritz/Hilbert truncations are trustworthy.

---

## 1. Terminology & Naming Discipline

To prevent confusion with Gromov–Witten quantum cohomology (which deforms the classical cup product via genus-zero curves), we explicitly state our terminology:

1. **Hilbert-Complex Obstruction Cohomology:** Cochain complexes represented on inner-product spaces with adjoint differential $Q^\dagger$.
2. **BRST Constraint Cohomology:** Obstruction spaces defined by nilpotent gauge charge operators $Q^2 = 0$.
3. **Quantum-Represented Cochain OEARS:** Obstruction-minimization solvers executing in finite-dimensional complex vector spaces equipped with positive-definite metric weights.

---

## 2. Finite Hilbert Complexes & Non-Cancelling Spectral Operators

Let $\mathcal{H}$ be a finite-dimensional Hilbert space, and let $Q \colon \mathcal{H}^k \to \mathcal{H}^{k+1}$ satisfy $Q^2 = 0$. With adjoint $Q^\dagger$, the self-adjoint combinatorial Laplacian is:
\[
\Delta_Q = Q Q^\dagger + Q^\dagger Q \succeq 0.
\]
By Hodge theory on finite complexes, $\ker \Delta_Q \cong H_Q^k = \ker Q / \operatorname{im} Q$.

When dealing with a collection of residual/constraint operators $\{A_a\}$, a scalar potential $\sum_a A_a$ can suffer from sign cancellation. The safe, non-cancelling spectral operator is:
\[
H_\Omega = \sum_a A_a^\dagger W_a A_a, \qquad W_a \succ 0.
\]

### Lemma 2.1 (Residual Positivity)
$H_\Omega |\psi\rangle = 0 \iff A_a |\psi\rangle = 0$ for all $a$.

*Proof.* $\langle \psi | H_\Omega | \psi \rangle = \sum_a \langle A_a \psi | W_a | A_a \psi \rangle$. Since $W_a \succ 0$, each term is non-negative. The sum vanishes if and only if each term vanishes, which requires $A_a |\psi\rangle = 0$ for all $a$. $\blacksquare$

---

## 3. Subspace Truncation Leakage Identity

When working with large or infinite Hilbert spaces, calculations are performed on a small active subspace $\mathcal{H}_P = P \mathcal{H}$, where $P = P^\dagger = P^2$ is the orthogonal projection onto $\mathcal{H}_P$.

### Theorem 3.1 (Finite-Subspace Projection-Obstruction Identity)
For any linear constraint operator $A$ on $\mathcal{H}$ and orthogonal projection $P$, the active-subspace residual matrix factors as:
\[
P A^\dagger A P = (P A P)^\dagger (P A P) + P A^\dagger (1 - P) A P.
\]

*Proof.* Insert $1 = P + (1-P)$ between $A^\dagger$ and $A$:
\[
P A^\dagger A P = P A^\dagger (P + (1-P)) A P = P A^\dagger P A P + P A^\dagger (1-P) A P.
\]
Since $P = P^\dagger$, $P A^\dagger P = (P A P)^\dagger$. Substituting yields the result. $\blacksquare$

### Definition 3.2 (Truncation Leakage Obstruction)
The second term:
\[
L_P = P A^\dagger (1 - P) A P \succeq 0
\]
is the **truncation leakage operator**. It measures the exact residual energy leaked into the discarded subspace $(1-P)\mathcal{H}$.

```mermaid
flowchart TD
    FULL["Full Constraint Energy: P A† A P"] --> ACT["Active Subspace Term: (PAP)† (PAP)"]
    FULL --> LEAK["Truncation Leakage: L_P = P A† (1-P) A P"]
    LEAK -->|L_P = 0| OK["Subspace Sufficient"]
    LEAK -->|L_P > 0| FAKE["Warning: Reduced Zero May Be Fake"]
```

### Operational Criteria
1. **$L_P = 0$:** The selected subspace $\mathcal{H}_P$ is strictly sufficient for constraint $A$.
2. **$L_P$ bounded:** Truncation error is controlled, and Ritz eigenvalues approximate true residual spectra within declared error bounds.
3. **$L_P$ large/unknown:** A zero of the reduced operator $P A P$ is a *fake zero*, masking un-represented leakage into $(1-P)\mathcal{H}$.
4. **Resolution:** The correct system response is not wave-function collapse, but lifting the subspace window $P$, changing presentation, or recording $L_P$ in the loss ledger $\Lambda$.

---

## 4. Connection to Born Normalization & Conditional Hilbert Lift

This paper directly grounds the physical lift in `qm_020_born_normalization_and_conditional_hilbert_lift`:
- Conditional Hilbert lifts assign inner-product spaces to discrete cochain networks.
- Born normalization $P_i = |\langle \psi_i | \psi \rangle|^2$ represents conditional observer weights on finite Hilbert projections.
- Truncation leakage $L_P$ establishes the precise boundary where conditional Hilbert lifts remain mathematically sound.

---

## 5. Refusal Box / Anti-Kernel

$$\boxed{\begin{aligned}
&\text{Refuses: Continuous manifold fundamentalism, arbitrary metric assumptions, automatic RH/quantum proofs,} \\
&\text{un-bounded Hilbert space reductions, identification of toy Hamiltonians with continuum quantum gravity, or universal authority.}
\end{aligned}}$$

---

## 6. Artifact Summary & Claim Hygiene

1. **What it supports:** Proves the finite-subspace truncation identity $P A^\dagger A P = (PAP)^\dagger(PAP) + L_P$ with $L_P = P A^\dagger(1-P)AP \succeq 0$, proving that zero energy in $PAP$ is sufficient only when $L_P = 0$.
2. **What it does not support:** Does not show that arbitrary continuum quantum gravity constraints can be projected onto finite Hilbert spaces without leakage.
3. **Narrowest defensible claim:** $L_P = P A^\dagger(1-P)A P$ quantifies operator leakage across orthogonal subspace projections in finite Hilbert spaces.
4. **Next test needed:** Python script computing $L_P$ eigenvalues for truncated matrix Hamiltonians.
