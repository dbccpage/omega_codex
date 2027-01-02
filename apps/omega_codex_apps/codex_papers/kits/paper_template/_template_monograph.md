<div align="center"># {{PAPER_TITLE}}</div>
<div align="center">{{PAPER_SUBTITLE}}</div>
<div align="center">Jeremy H. Carroll</div>
<div align="center">{{PUBLICATION_DATE}}</div>
<div align="center">Version 1.0.0</div>

## Abstract

{{PAPER_ABSTRACT}}

**Why this matters.** {{PAPER_IMPACT}}

## CODA Architecture & Operational Layers

CODA stands for the Calculus of Obstruction, Descent, and Authorization. It is an exact, finite mathematical apparatus that enforces strict claim discipline by separating linear repairs, transport certificates, and finite descent from ungrounded authority claims. The system comprises eight operational layers governed by a single overarching authority architecture (GTLA).

| Layer | Abbreviation | Layer / Component Name & Scope |
| :---: | :--- | :--- |
| 1 | **GTLA** | Layered Authority Architecture for CODA |
| 2 | **FOC** | Finite Obstruction Calculus |
| 3 | **FDA** | Finite Descent Authority (presentation descent to evaluation/authorization) |
| 4 | **MUR** | Meta & Universal Re-Presentation (what presentations exist) |
| 5 | **OR** | Omniversal Re-Presentation (what presentations can transport) |
| 6 | **CS** | Continuum Shadow (continuum presentations descending to finite calculus) |
| 7 | **CS_Q** | Continuum Shadow to Continuum Bridge (how continuum presentations descend) |
| 8 | **Q** | Continuum (continuum presentations via completion and enclosure) |
| 9 | **A** | Anomalon (global residuals retained as typed registers) |

> **[REFUSAL BOX / ANTI-KERNEL]**  
> $$\boxed{\text{No automatic upgrade to ungrounded authority claims.}}$$

---

## 1. Introduction & Related Work

This monograph introduces the formal mechanisms governing finite obstruction and deterministic descent. In computational mathematics and representation theory, local consistency does not imply global realizability. The present framework establishes exact computable certificates that bound obstruction mass without promoting speculative claims into theorems.

---

## 2. Mathematical Foundation & Primitive Differences

We operate over discrete cell complexes and exact rational cochains $\mathbb{Q}$. Let $C_0 \xrightarrow{d_0} C_1 \xrightarrow{d_1} C_2$ form a finite cochain complex satisfying $d_1 \circ d_0 = 0$.

The primary defect functionals are defined pointwise:
\\[
\Phi_1([x]) = \inf_{\alpha \in C_0} \|x - d_0 \alpha\|_{1, w}, \quad \Gamma_2(x) = \|d_1 x\|_{1, w'}
\\]
where $w, w'$ are positive rational weight vectors.

---

## 3. Core Theorems & Structural Results

### Theorem 1 (Monotonic Obstruction Descent)
Let $x \in C_1$ be an observed cochain. For any affine repair candidate $x' = x - d_0 \alpha^*$, the boundary obstruction satisfies:
\\[
\Gamma_2(x') = \Gamma_2(x)
\\]
and the coboundary defect satisfies $\Phi_1([x']) \le \Phi_1([x])$.

*Proof.* By linearity of the differential operator $d_1$, $d_1(x') = d_1(x) - d_1(d_0 \alpha^*) = d_1(x)$ since $d_1 \circ d_0 = 0$. Hence $\Gamma_2(x') = \Gamma_2(x)$. The inequality for $\Phi_1$ follows directly from the infimum definition over cochain translates. $\blacksquare$

---

## 4. Worked Example & Falsifiability

Consider a 3-element cyclic graph with oriented edges $e_1, e_2, e_3$ and vertices $v_1, v_2, v_3$. Let an input 1-cochain be declared with values $x = (1, 1, 1)$. The boundary evaluation yields a non-zero obstruction mass, demonstrating that the cochain does not represent an exact gradient on the finite graph.

---

## 5. Code / Lean 4 Mechanization & Verification

The core definitions and structural theorems are mechanized in Lean 4 (`lean4/Core.lean`) and validated through property-based tests in Python (`code/tests/`). The Lean kernel relies only on standard foundational axioms:
\\[
\{\text{propext}, \text{Quot.sound}, \text{Classical.choice}\}
\\]
with zero unproven `sorry` placeholders.

---

## 6. Discussion & Non-Claims

This monograph establishes finite obstruction bounds for the declared discrete complex. It does not establish universal convergence for continuous Riemannian manifolds, nor does it support unconstrained field theory extrapolation. All algorithmic claims remain bounded by the declared rational arithmetic assumptions.

---

## References

[1] J. H. Carroll, *Calculus of Obstruction, Descent, and Authorization (CODA)*, Zenodo, 2026. DOI: 10.5281/zenodo.1000000.
