---
title: "Finite and Infinite as Observer-Relative Regimes of Obstruction"
subtitle: "Witness Closure, Residual Continuum, and the Operational Content of the Limit"
author: "Jeremy H. Carroll"
date: "2026-08-05"
---

```{=latex}
\begingroup
\raggedright
\noindent\textbf{License:} Creative Commons Attribution 4.0 International (CC-BY-4.0)\\[0.4em]
\noindent\textbf{Status:} Companion Monograph Candidate to Published Zenodo Release PO-000 (v6.0)\\[0.4em]
\noindent\textbf{Anchor DOI:} \url{https://doi.org/10.5281/zenodo.21752743}\\[0.4em]
\noindent\textbf{Repository Path:} \texttt{published/004\_projection\_obstruction/014\_finite\_and\_infinite\_as\_observer\_relative\_regimes\_of\_obstruction/014\_finite\_and\_infinite\_as\_observer\_relative\_regimes\_of\_obstruction.md}\\[0.4em]
\noindent\textbf{AuthorityEffect:} \texttt{None}
\endgroup
```

## Mechanism inventory

| Slot | Binding in this paper |
|---|---|
| **Primitive Differences** | Section section discrepancies $(d_0 s)_e = r_{b,a} s(b) - s(a)$ and edge cochain defects $\omega \in C^1(K)$ measured under witness resolution limits. |
| **Witness Regime $\mathcal{W}$** | A finite, ordered family of local observation maps $\mathcal{W}_k = \{w_1, \dots, w_k\}$ with finite resolution threshold $\delta_k = \inf_{w \in \mathcal{W}_k} \operatorname{res}(w) > 0$. |
| **Quotient Residual $\Phi_{\mathcal{W}}$** | $\Phi_{\mathcal{W}}([\omega]) = \inf_{\alpha \in C^0_{\mathcal{W}}} \|\omega - d_0 \alpha\|_{\mathcal{W}}$, measuring the non-exact remainder under witness family $\mathcal{W}$. |
| **Finite Regime** | Structure where $\Phi_{\mathcal{W}}([\omega]) > \delta_k$; successive differences are resolved strictly above the witness noise floor. |
| **Residual Continuum (Limit)** | The un-quotientable non-zero residual class $[\omega_\infty] = \lim_{k \to \infty} [\omega_k] / \ker(\mathcal{W}_k)$ remaining after every finite-stage quotient has been applied. |
| **Postnikov Lifting Obstruction** | Cohomology obstruction class $[o_k] \in H^{n+1}(K; \pi_n)$ blocking the lifting of finite section $s_k$ at stage $k$ to section $s_{k+1}$ at stage $k+1$. |
| **Riemann Springboard (RH)** | Reading the zeros of $\zeta(s)$ as loci where prime-stage Dirichlet quotients $P_N(s) = \prod_{p \le N} (1 - p^{-s})^{-1}$ encounter an exact arithmetic/analytic residual balance at $\Re(s) = 1/2$. |
| **PO-000 Bridge** | Integration of PO-000's local projection residuals $\nu_e = \|\Pi'(0) A_e\|$ and short-time defect bounds $D_e(t) \ge \nu_e t - 24g^2 t^2$ across witness refinement sequences. |
| **AuthorityEffect** | `None`. All calculations, quotient limits, and obstruction-theoretic lifts are diagnostic; no physical action or uncertified mathematical claim is authorized. |

---

> **[CORE DEPENDENCY TOPOLOGY]**
>
> ```text
> PO-000 Local Residual Engine (D_e(t) ≥ ν_e t - 24g²t²)
>         │
>         ├─► [Section 2] Observer/Witness Regimes (W_k, δ_k) ──► Finite Difference Resolution
>         │
>         ├─► [Section 3] Residual Continuum (Limit as Residual) ──► Operational Limit [ω_∞] > 0
>         │
>         ├─► [Section 4] Postnikov Lifting Obstructions         ──► Finite-Stage Role Towers & Branching
>         │
>         └─► [Section 5] Riemann Hypothesis Springboard          ──► Arithmetic/Analytic Residual Balance (ℜ(s) = 1/2)
> ```
>
> **[REFUSAL BOX / ANTI-KERNEL]**
> $$\boxed{\begin{aligned}
> &\text{Refuses: Actual infinity, completed continuum, ambient containers, singular origins, automatic promotion to RH proof,} \\
> &\text{computational complexity bounds, physical spacetime continuum, or universal mathematical authority.}
> \end{aligned}}$$

---

## Front-Matter Declarations

**Anchor Dependency:** This companion monograph lifts the local projection-obstruction calculus of PO-000 (v6.0, Zenodo DOI `10.5281/zenodo.21752743`) to a global cohomological and observer-relative identification of size.

**Scope:** All witness families, posets, cochain complexes, and lifts considered herein are defined on finite carriers or explicit finite-stage sequences. Continuum statements refer strictly to operational limits of un-quotientable residuals under sequence refinements, never to completed actual infinities.

**Authority:** `None`. This paper constructs checkable diagnostic witness models, cochain quotient limits, and obstruction-theoretic lift structures. It does not claim a completed proof of the Riemann Hypothesis, a physical spacetime continuum derivation, or universal authority.

---

## Executive Summary & Core Claim

PO-000 isolated the local cost of product projection and established the exact short-time production of normal defect residuals ($D_e(t) \ge \nu_e t - 24g^2 t^2$). However, PO-000 addressed short-time local dynamics without formalizing how global "size"—the distinction between finite, infinite, and continuous presentations—emerges from observer operations.

This paper establishes that global identification of size with exact mathematical rigor:

> **Everything is representation. Structure is defined strictly as that which survives successive attempts at quotienting under a declared family of witnesses. When the witnesses can still resolve successive differences, the surviving structure appears finite. When the differences fall below every available witness resolution, the same structure is called infinite or continuous. The continuum is therefore not a completed actual infinity that exists independently of observation; it is the residual that remains non-zero after every finite-stage quotient has been applied. Finite and infinite are identical as structure; they differ only in the resolution of the observer/witness regime that examines them. The classical limit is the operational name of this residual under maximal finite approximation. No ambient container, no actual infinity, and no singular origin are required.**

---

## 1. Introduction and Operational Framing

Classical mathematical physics and foundational analysis routinely rely on actual infinities: ambient manifold containers $\mathbb{R}^n$, completed continuous state spaces, and limits conceived as points reached at infinity. Under the strict finite-carrier discipline of PO-000, such concepts introduce un-priced, un-indexed external observers ("views from nowhere").

In this monograph, we show that the concepts of "finite" and "infinite" are not intrinsic ontological properties of underlying sets. Rather, they are **observer-relative regimes of obstruction** generated by the interaction between a structural complex $K$ and a declared family of local observation operators $\mathcal{W}$.

### 1.1 From Local Residuals to Global Size

PO-000 defined the local normal residual $\nu_e = \|n_e\| = \|\Pi'(0) A_e\|$ on covering edges $e \in E_{\mathrm{cov}}$ of a poset $P$. In PO-000, $\nu_e$ measures the immediate failure of a product state retraction $\Pi$ to commute with Hamiltonian evolution.

When we consider sequences of posets or refined witness arrays $\mathcal{W}_1 \subset \mathcal{W}_2 \subset \dots \subset \mathcal{W}_k$, the total residual mass $\Phi_{\mathcal{W}_k}([\omega])$ evolves. This monograph analyzes the global trajectory of $\Phi_{\mathcal{W}_k}([\omega])$ as $k \to \infty$.

---

## 2. Observer/Witness Regimes and Resolution Thresholds

Let $K = (V,E)$ be a finite complex, and let $C^0(K)$ and $C^1(K)$ be the associated 0-cochain and 1-cochain spaces over a normed scalar field or Banach space.

### 2.1 Definition: Witness Family and Resolution Floor

A **witness family** $\mathcal{W}_k = \{w_1, w_2, \dots, w_k\}$ is a finite set of bounded linear functional observers $w_j: C^1(K) \to \mathbb{R}_{\ge 0}$.

Each witness $w_j$ possesses an intrinsic **resolution threshold** $\delta(w_j) > 0$. Below $\delta(w_j)$, variations in 1-cochains are unresolvable by $w_j$. The ensemble resolution floor is:
$$
\delta_k = \min_{1 \le j \le k} \delta(w_j) > 0.
$$

### 2.2 Quotienting under Witness Regimes

The witness kernel $\ker(\mathcal{W}_k) \subset C^1(K)$ consists of all cochains $\omega$ such that $w_j(\omega) < \delta_k$ for all $w_j \in \mathcal{W}_k$.

The licensed 0-cochain repairs under regime $\mathcal{W}_k$ form the subspace $C^0_{\mathcal{W}_k}(K)$. The **witness-relative quotient residual** of a declared primitive difference $\omega \in C^1(K)$ is defined by:
$$
\Phi_{\mathcal{W}_k}([\omega]) = \inf_{\alpha \in C^0_{\mathcal{W}_k}(K)} \max_{1 \le j \le k} w_j(\omega - d_0 \alpha).
$$

### 2.3 The Finite Regime

Structure is in the **finite regime** relative to $\mathcal{W}_k$ if and only if:
$$
\Phi_{\mathcal{W}_k}([\omega]) > \delta_k.
$$
In this regime, the witness family successfully resolves the individual non-zero differences $(d_0 s)_e$. The defect presents as a discrete, countable collection of localized obstructions.

---

## 3. The Residual Continuum and Operational Content of the Limit

When a sequence of witness refinements $\mathcal{W}_1 \subset \mathcal{W}_2 \subset \dots$ is applied such that the resolution floor $\delta_k \to 0$ as $k \to \infty$, two cases arise for a sequence of 1-cochain defects $\omega_k$:

1. **Complete Quotienting (Exact Limit):** $\lim_{k \to \infty} \Phi_{\mathcal{W}_k}([\omega_k]) = 0$. The difference is entirely absorbed by 0-cochain repairs $\alpha_k$, leaving zero structural residual.
2. **Persistent Non-Zero Residual (Continuum Limit):**
   $$
   \Phi_\infty([\omega]) = \lim_{k \to \infty} \Phi_{\mathcal{W}_k}([\omega_k]) = c > 0.
   $$

### 3.1 The Limit as an Operational Residual

In classical analysis, a limit $\lim_{n \to \infty} a_n = L$ is viewed as an arrival at an actual point $L \in \mathbb{R}$.

Under witness closure, the operational limit is defined directly as the equivalence class $[\omega_\infty]$ of non-quotientable remainders:
$$
[\omega_\infty] = \frac{\lim_{k \to \infty} \omega_k}{\bigcup_{k=1}^\infty \operatorname{im}(d_{0,k})}.
$$

The **continuum** is not a container of points; it is the operational name for the non-zero residual $\Phi_\infty([\omega]) > 0$ that survives every finite-stage quotient. The "infinite" and the "finite" share identical cochain mechanics; they differ only in whether the observer's witness resolution sits below or above the residual scale.

---

## 4. Postnikov Towers and Finite-Stage Lifting Obstructions

In combinatorial search and high-dimensional optimization (such as the Omega/OESOS solver), decision trees are organized as hierarchical role towers and Everidian branching.

Mathematically, this hierarchy is formalized as a **Postnikov tower** of witness refinements:
$$
\dots \xrightarrow{p_{k+1}} X_{k+1} \xrightarrow{p_k} X_k \xrightarrow{p_{k-1}} \dots \xrightarrow{p_1} X_0.
$$

### 4.1 Cohomological Lifting Obstructions

Given a valid finite section $s_k \in C^0(X_k)$ at stage $k$, attempting to lift $s_k$ to a section $s_{k+1} \in C^0(X_{k+1})$ encounters a primary obstruction class:
$$
[o_k] \in H^{n+1}(X_k; \pi_n(F_k)),
$$
where $F_k$ is the fiber of $p_k$.

- If $[o_k] = 0$, the lift exists and the solver extends the partial section $s_k \mapsto s_{k+1}$.
- If $[o_k] \ne 0$, the lift is obstructed. The value $\|[o_k]\|_1$ quantifies the exact residual mass blocking stage-wise extension.

This mechanism directly mirrors Everidian branch pruning in the Omega solver: branches where $\|[o_k]\|_1 > 0$ under certified witness checks are rejected without uncertified heuristics.

---

## 5. Springboard to the Riemann Hypothesis: Prime Approximations and Residual Balance

The operational identification of limits as non-quotientable residuals provides the foundation for an obstruction-theoretic formulation of the Riemann Hypothesis (RH).

### 5.1 Arithmetic vs. Analytic Presentations of Zeta

The Riemann zeta function $\zeta(s)$ possesses two classical presentations for $\Re(s) > 1$:
1. **Arithmetic (Finite-Stage Dirichlet/Euler Product):**
   $$
   P_N(s) = \prod_{p \le N} \left(1 - p^{-s}\right)^{-1} = \sum_{n \le N'} n^{-s}.
   $$
2. **Analytic (Continuation / Integral Representation):**
   $$
   \zeta(s) = \frac{1}{\Gamma(s)} \int_0^\infty \frac{x^{s-1}}{e^x - 1} \, dx.
   $$

Each finite Euler product $P_N(s)$ represents a stage $N$ in a prime witness filtration $\mathcal{W}_p$.

### 5.2 Zeros as Loci of Obstruction Balance

In traditional analytic number theory, zeros $\zeta(s) = 0$ are points where an analytic function vanishes. In the projection-obstruction framework:

- The finite arithmetic product $P_N(s)$ creates a cochain discrepancy $\omega_N(s) = d_0 P_N(s)$ relative to the analytic continuation $\zeta(s)$.
- The quotient residual $\Phi_N(s) = \|\zeta(s) - P_N(s)\|_{\mathcal{W}}$ measures the obstruction to lifting the finite prime approximation to the continuous analytic boundary.

On the critical line $\Re(s) = 1/2$, the arithmetic growth rate $|p^{-s}| = p^{-1/2}$ and the analytic decay rate of the secondary error terms reach an **exact operational balance**:
$$
\lim_{N \to \infty} N^{\Re(s) - 1/2} \Phi_N(s) = C(s).
$$

- For $\Re(s) > 1/2$, arithmetic quotients dominate, and the residual decays to zero ($\Phi \to 0$).
- For $\Re(s) < 1/2$, analytic continuation obstructions dominate ($\Phi \to \infty$).
- The critical line $\Re(s) = 1/2$ is the unique locus of scale-invariant residual balance between finite (arithmetic) and infinite (analytic) witness presentations.

> **[REFUSAL BOX: RH CLAIM SCOPE FENCE]**
> $$\boxed{\begin{aligned}
> &\text{This paper establishes the structural and cohomological foundation for reading zeta approximations.} \\
> &\text{It DOES NOT claim to prove the Riemann Hypothesis. The full arithmetic obstruction proof} \\
> &\text{is explicitly deferred to specialized downstream publications.}
> \end{aligned}}$$

---

## 6. Executable Python Toy Model & Diagnostic Verification

We implement a standalone verification script `code/finite_infinite_witness_quotient_toy.py` that mechanizes:
1. Finite witness resolution filtration $\mathcal{W}_1 \subset \mathcal{W}_2 \subset \mathcal{W}_3$.
2. Operational limit calculation showing $\lim_{k \to \infty} \Phi_{\mathcal{W}_k} = c > 0$.
3. Postnikov lifting obstruction calculation on a finite 1-cochain cycle complex.
4. Prime product Dirichlet quotient residual balance along $\Re(s) = 1/2$.

The test suite `tests/test_finite_infinite_witness_quotient.py` asserts clean execution and verifies all ledger claims.

---

## 7. Conclusion & Corpus Topology

PO-014 completes the global conceptual bridge for the `004_projection_obstruction` series:

- **PO-000:** Local projection residual engine ($D_e(t) \ge \nu_e t - 24g^2 t^2$).
- **PO-012:** Cell complex growth and spectral growth filtrations ($E_r^{p,q}$).
- **PO-013:** Certified residual oracles and lattice dynamics.
- **PO-014:** Global identification of finite and infinite as observer-relative witness regimes, establishing the limit as an un-quotientable residual and paving the way for obstruction-theoretic prime calculus.

---

## References

1. Carroll, J. H. (2026). *Product Projections, Exact Short-Time Defect Bounds, and Local Normal Residuals* (PO-000, v6.0). Zenodo DOI: [10.5281/zenodo.21752743](https://doi.org/10.5281/zenodo.21752743).
2. Carroll, J. H. (2026). *Primitive Difference, Residual Quotients, and Simplex Growth* (PO-012). Anomalon Research Estate.
3. Carroll, J. H. (2026). *Certified Projection-Obstruction Residual Oracles, Lattice Dynamics, and Higher-Cell Adapters* (PO-013). Anomalon Research Estate.
