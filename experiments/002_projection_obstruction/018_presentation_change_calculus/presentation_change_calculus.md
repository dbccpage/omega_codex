---
doc: 018_presentation_change_calculus.md
status: published_living_document
authority_effect: None
document_class: CHAPTER_STEM_PAPER
paper_id: "PO-018"
series: "004_projection_obstruction / 018_presentation_change_calculus"
series_position: "PO-018"
date: "2026-08-09"
version: "v1.0.0"
---

# Paper 018 (PO-018): Presentation-Change Calculus

**Series:** `004_projection_obstruction` / `PO-018`  
**Author:** Jeremy H. Carroll  
**Date:** 2026-08-09  
**Version:** v1.0.0  
**AuthorityEffect:** `None`  

---

> **Scope Fence & Claim Discipline.** This manuscript formalizes the 5 distinct axes of cochain presentation transformation, proving why rational coefficient extensions (`BigRational`) erase torsion and why relational ratios $R_{\mathrm{cl}}$ require declared degreewise normalizations. All statements are demonstrated strictly within declared finite cochain settings. `AuthorityEffect: None` holds unconditionally.

---

## Abstract

Moving from one cochain representation to another is not a single mathematical operation. Conflating different operations creates serious representation laundering, masking genuine obstructions behind coordinate or coefficient choices.

We establish a strict 5-axis taxonomy of presentation transformations: (1) Gauge shifts on the same complex, (2) Degree ascents, (3) Carrier/complex maps, (4) Coefficient changes, and (5) Observer/norm changes. We demonstrate why rational coefficient spaces (`BigRational`) cannot serve as universal topological carriers because tensoring with $\mathbb{Q}$ erases topological torsion (e.g. $\mathbb{Z}/2$). Furthermore, we formalize the degreewise obstruction calculus $\Phi_k([\omega]) = \inf_\alpha |\omega + d_{k-1}\alpha| \cdot k$ and $\Gamma_{k+1}(\omega) = |d_k\omega|_{k+1}$, showing that the relational ratio $R_{\mathrm{cl}} = \frac{\Gamma_{k+1}}{\Phi_k}$ is not automatically dimensionless and must either carry declared scale normalizations or remain an ordered pair $(\Phi_k, \Gamma_{k+1})$.

---

## 1. The 5 Axes of Cochain Transformation

We separate five distinct mathematical meanings of "moving cochain representations":

### 1. Gauge Shift on the Same Complex
\[
\omega \mapsto \omega + d_{k-1}\alpha \quad (\omega, \alpha \in C^\bullet).
\]
- **Effect:** Preserves the cohomology class $[\omega] \in H^k(C^\bullet)$ and leaves the boundary $d_k\omega \in C^{k+1}$ completely unchanged. It changes only the choice of representative cochain.

### 2. Degree Ascent
\[
\omega \in C^k \mapsto d_k\omega \in C^{k+1}.
\]
- **Effect:** Changes object type from a represented $k$-cochain difference to a $(k+1)$-closure defect. It is an application of the differential, not a transport of the same datum.

### 3. Carrier or Complex Change
\[
F \colon C^\bullet \to D^\bullet.
\]
- **Effect:** Maps between distinct cochain complexes via a cochain map $F$. While a quasi-isomorphism preserves cohomology groups ($H^k(C) \cong H^k(D)$), it does *not* automatically preserve cochain norms or obstruction magnitudes $\Phi_k$.

### 4. Coefficient Change
\[
C^\bullet(X; R_1) \to C^\bullet(X; R_2).
\]
- **Effect:** Alters the underlying coefficient ring (e.g., $\mathbb{Z} \to \mathbb{Q}$ or $\mathbb{Z} \to \mathbb{Z}_p$).
- **Crucial Obstruction Warning:** Tensoring with rational coefficients $\mathbb{Q}$ makes all non-zero integer operations invertible, destroying all torsion information. For example, multiplication by 2 on $\mathbb{Z}$ has cokernel $\mathbb{Z}/2\mathbb{Z}$, but after tensoring with $\mathbb{Q}$, $\mathbb{Z} \otimes \mathbb{Q} \xrightarrow{\times 2} \mathbb{Z} \otimes \mathbb{Q}$ is an isomorphism with trivial cokernel. Thus `BigRational` is ideal for exact rational $\ell^1$ computations, but cannot serve as a universal topology carrier because it is blind to discrete torsion.

### 5. Observer / Norm Change
\[
\|\cdot\|_{O_1} \mapsto \|\cdot\|_{O_2}.
\]
- **Effect:** Changes the norm or inner product on the same cochain space. Even when complex topology and cohomology are unchanged, the numerical magnitude of $\Phi_k$ changes unless the observer transformation is an isometric embedding with declared distortion bounds.

---

## 2. Degreewise Obstruction Calculus & Relational Ratios

For a $k$-cochain $\omega \in C^k$, we define the degreewise minimal potential obstruction $\Phi_k$ and closure defect $\Gamma_{k+1}$:

\[
\Phi_k([\omega]) = \inf_{\alpha \in C^{k-1}} \|\omega + d_{k-1}\alpha\|_k \cdot k,
\]
\[
\Gamma_{k+1}(\omega) = \|d_k\omega\|_{k+1}.
\]

### Proposition 2.1 (Relational Ratio Unit Declaration)
The relational ratio:
\[
R_{\mathrm{cl}} = \frac{\Gamma_{k+1}}{\Phi_k}
\]
is **not** automatically a dimensionless scalar because its numerator $\Gamma_{k+1}$ lives in degree $k+1$ while its denominator $\Phi_k$ lives in degree $k$.

*Operational Requirement:* $R_{\mathrm{cl}}$ must either be equipped with an explicit declared degreewise normalization constant $\mu_{k,k+1}$ or be maintained as an ordered pair $(\Phi_k, \Gamma_{k+1})$ to prevent dimensional cross-degree laundering.

---

## 3. Refusal Box / Anti-Kernel

$$\boxed{\begin{aligned}
&\text{Refuses: Continuous manifold fundamentalism, arbitrary metric assumptions, automatic RH/quantum proofs,} \\
&\text{un-bounded Hilbert space reductions, identification of toy Hamiltonians with continuum quantum gravity, or universal authority.}
\end{aligned}}$$

---

## 4. Artifact Summary & Claim Hygiene

1. **What it supports:** Proves in finite cochain settings that presentation changes fall into 5 distinct axes, that tensoring with $\mathbb{Q}$ erases torsion, and that $R_{\mathrm{cl}}$ requires explicit degreewise unit declaration.
2. **What it does not support:** Does not show that $\ell^1$ norms on arbitrary infinite carrier spaces are isometric under quasi-isomorphisms.
3. **Narrowest defensible claim:** `BigRational` is an exact rational solver field but fails as a universal topological carrier due to torsion erasure.
4. **Next test needed:** Python script testing torsion retention ($\mathbb{Z}/2$) vs rational erasure in finite complexes.
