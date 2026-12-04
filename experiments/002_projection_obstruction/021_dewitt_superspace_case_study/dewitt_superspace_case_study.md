---
doc: 021_dewitt_superspace_case_study.md
status: published_living_document
authority_effect: None
document_class: CHAPTER_STEM_PAPER
paper_id: "PO-021"
series: "004_projection_obstruction / 021_dewitt_superspace_case_study"
series_position: "PO-021"
date: "2026-08-09"
version: "v1.0.0"
---

# Paper 021 (PO-021): DeWitt Superspace Case Study

**Series:** `004_projection_obstruction` / `PO-021`  
**Author:** Jeremy H. Carroll  
**Date:** 2026-08-09  
**Version:** v1.0.0  
**AuthorityEffect:** `None`  

---

> **Scope Fence & Claim Discipline.** This manuscript presents a frontier case study applying primitive projection-obstruction principles to gravitational superspace $\mathcal{S}(\Sigma) = \operatorname{Riem}(\Sigma)/\operatorname{Diff}(\Sigma)$. All mathematical mappings are executed within typed discrete toy models and formal cochain analogies. `AuthorityEffect: None` holds unconditionally; no solution to continuum quantum gravity or Wheeler–DeWitt boundary conditions is claimed.

---

## Abstract

Bryce DeWitt (September 8, 1923 – September 23, 2004) formulated canonical quantum gravity over gravitational superspace $\mathcal{S}(\Sigma) = \operatorname{Riem}(\Sigma)/\operatorname{Diff}(\Sigma)$, the space of 3-geometries modulo 3-diffeomorphisms.

We analyze DeWitt's superspace construction as a frontier case study for primitive projection obstruction. The central mathematical difficulty in superspace is that the DeWitt supermetric is indefinite (having signature $(- + + + + +)$ per spatial point). Consequently, tangent directions cannot be split cleanly into orthogonal physical (horizontal) and gauge (vertical) directions; horizontal and vertical subspaces intersect, causing the orthogonal projection to fail. This demonstrates the core projection-obstruction principle: **quotient existence does not imply section or retraction existence** ($\text{quotient exists} \not\implies \text{canonical section or retraction exists}$). We translate DeWitt's gravitational constraints into Omega projection-obstruction terms, showing that the Wheeler–DeWitt equation is downstream problem mathematics rather than root ontology.

---

## 1. Historical Chronology & Context

Bryce Seligman DeWitt died on September 23, 2004, at age 81 ([Physics Today Obituary](https://physicstoday.aip.org/obituaries/bryce-seligman-dewitt)). When his fundamental 1967 papers on canonical quantum gravity (*Quantum Theory of Gravity. I. The Canonical Theory*, Phys. Rev. 160, 1113) were encountered in the early 1990s, both DeWitt and John Archibald Wheeler were active.

DeWitt's primary goal was to characterize the domain of the gravitational state functional $\Psi[g_{ij}]$, which must be invariant under 3-diffeomorphisms $\operatorname{Diff}(\Sigma)$.

---

## 2. Superspace & The Indefinite Supermetric

Let $\Sigma$ be a compact 3-manifold. The domain of spatial metrics is $\operatorname{Riem}(\Sigma)$, and gravitational superspace is the quotient space:
\[
\mathcal{S}(\Sigma) = \operatorname{Riem}(\Sigma) / \operatorname{Diff}(\Sigma).
\]

The Wheeler–DeWitt state functional $\Psi$ lives on this quotient. To construct a metric on $\operatorname{Riem}(\Sigma)$, DeWitt introduced the ultralocal supermetric:
\[
G^{ijkl}(g) = \frac{1}{2} g^{1/2} \left( g^{ik} g^{jl} + g^{il} g^{jk} - 2 g^{ij} g^{kl} \right).
\]

### The Horizontal/Vertical Projection Failure
In gauge theories (such as Yang–Mills), the gauge group action partitions the field space into gauge orbits (vertical directions). An inner product allows one to define physical (horizontal) directions as orthogonal complements to gauge orbits.

In general relativity, however:
1. The DeWitt supermetric $G^{ijkl}$ is **indefinite**: the trace direction ($\delta g_{ij} \propto g_{ij}$) has negative norm, while trace-free directions have positive norm.
2. Because of this indefiniteness, horizontal (diffeomorphism-orthogonal) and vertical (diffeomorphism-tangent) directions can intersect null vectors (Giulini, *The Structure of Superspace*, arXiv:0902.3923).
3. Therefore, a canonical orthogonal projection $P \colon T\operatorname{Riem}(\Sigma) \to T\operatorname{Diff}(\Sigma)^\perp$ fails to exist globally.

---

## 3. Translation to Omega Projection-Obstruction Language

This failure is a frontier realization of the root projection-obstruction theorem:
\[
\text{Quotient exists} \quad \not\implies \quad \text{Canonical representative, section, or retraction exists.}
\]
Crucially, for a diffeomorphism-invariant wave functional $\Psi[g]$, primitive descent obstruction vanishes ($\mathcal{O}_{p,\Psi} = \varnothing$). However, indefiniteness of the supermetric causes the proposed $G$-orthogonal section/splitting mechanism to fail ($V \cap V_G^\perp \neq \{0\}$), proving that:
\[
\boxed{\text{quotient descent} \neq \text{choice of representative} \neq \text{orthogonal splitting}.}
\]

```mermaid
flowchart TD
    RIEM["Metric Space: Riem(Σ)"] -->|Surjective Projection p| SS["Superspace: S(Σ) = Riem(Σ) / Diff(Σ)"]
    GO["Gauge Orbits (Diff(Σ))"] -->|Vertical directions V| INDEF["Indefinite Supermetric G^ijkl"]
    INDEF -->|Intersection V ∩ V_G^⊥ ≠ {0}| FAIL["Splitting Obstruction: Orthogonal Gauge Split Fails"]
    FAIL --> OMEGA["Section/Splitting Defect: Canonical Section Fails"]
```

Mapping DeWitt superspace to Omega concepts:

| DeWitt Superspace Concept | Omega Projection-Obstruction Term | Status in Architecture |
| :--- | :--- | :--- |
| Diffeomorphism quotient $\mathcal{S}(\Sigma)$ | Proposed presentation $Y = X/{\sim}$ | Reduced representation |
| Diffeomorphism orbits | Projection fibers $p^{-1}(y)$ | Fiber equivalence classes |
| Horizontal slice / gauge fixing | Proposed section $i \colon Y \to X$ | Choice of representative |
| Supermetric split failure | Section / orthogonal-splitting obstruction | Non-canonical section / splitting defect |
| Wave functional $\Psi[g_{ij}]$ | Physical target observable $F \colon X \to Z$ ($\mathcal{O}_{p,\Psi}=\varnothing$) | Descent functional $F = \bar{F} \circ p$ |
| Wheeler–DeWitt constraint | Downstream solver mathematics | Problem-level obstruction |

---

## 4. Operational Conclusion

DeWitt's superspace demonstrates that physics does not begin with a smooth continuum or a predefined Hilbert space of geometries. Rather:
- The diffeomorphism quotient is a proposed representation.
- The failure of horizontal splitting is a **section/splitting obstruction** ($V \cap V_G^\perp \neq \{0\}$), distinct from primitive descent obstruction $\mathcal{O}_{p,F}$.
- State functionals are well-defined physically *if and only if* they descend through the quotient ($p(g) = p(g') \implies \Psi[g] = \Psi[g']$, so $\mathcal{O}_{p,\Psi} = \varnothing$).
- A quotient may be perfectly adequate for an observable even though a preferred canonical reconstruction or orthogonal gauge-fixing mechanism fails.
- The Wheeler–DeWitt equation is a problem-level constraint check, not root ontology.

---

## 5. Refusal Box / Anti-Kernel

$$\boxed{\begin{aligned}
&\text{Refuses: Continuous manifold fundamentalism, arbitrary metric assumptions, automatic RH/quantum proofs,} \\
&\text{un-bounded Hilbert space reductions, identification of toy Hamiltonians with continuum quantum gravity, or universal authority.}
\end{aligned}}$$

---

## 6. Artifact Summary & Claim Hygiene

1. **What it supports:** Demonstrates that DeWitt superspace $\mathcal{S}(\Sigma) = \operatorname{Riem}(\Sigma)/\operatorname{Diff}(\Sigma)$ and supermetric indefiniteness provide a frontier example that quotient existence does not imply section or retraction existence.
2. **What it does not support:** Does not claim to solve Wheeler-DeWitt quantum gravity or continuous 3-geometry quantum state functionals.
3. **Narrowest defensible claim:** Indefiniteness of the DeWitt metric illustrates failure of orthogonal projection splitting in gauge quotients.
4. **Next test (landed, finite toy):** Discrete 2-simplex / 3-simplex Regge gauge-quotient matrix projection test — see `code/regge_gauge_quotient.py` and claim **C6**. Continuum superspace remains refused.
