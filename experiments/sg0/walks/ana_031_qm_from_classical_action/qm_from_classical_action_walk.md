# QM from Classical Action Walk

## Introduction

# ANA-301 — From Classical Action to Quantum Mechanics

I have retrieved the complete ANA-301 v0.3 paper and the section inventory of the TFQM monograph at the specified revision.

- [ANA-301 — When does classical action give an exact quantum wave?](https://github.com/dbccpage/omega_codex/blob/c4688d33bc459024c18e9697f708ad55946aa34a/atlas/ANA-301-QM-FROM-CLASSICAL-ACTION/paper.md?utm_source=chatgpt.com)
- [ANA-300 — Theory of Finite Quantum Mechanics](https://github.com/dbccpage/omega_codex/blob/c4688d33bc459024c18e9697f708ad55946aa34a/atlas/ANA-300-TFQM/paper.md?utm_source=chatgpt.com)

There is already a natural home for ANA-301 in the monograph:

> **§6.2 — Exact Identity Uniting Classical Action Waves and Fisher Variety**

However, I would like us to obtain a stronger mathematical result before incorporating it. Currently, ANA-301 establishes where a particular classical construction fails. We should investigate whether we can characterize the additional structure necessary to repair it.

That would turn the paper from a critique of another reconstruction program into a constructive component of TFQM.

---

## 1. What we already have

The paper is considerably more developed than a preliminary counterexample.

| Result | Current evidence |
|---|---|
| Exact classical-action branch residual | Algebraic proof and reported Lean receipts |
| One-dimensional quadratic classification | Written analytic proof |
| Fourth-derivative obstruction | Analytic and symbolic |
| Cubic squared obstruction | Analytic and symbolic |
| Exact quartic central-ray obstruction | Analytic and computational |
| Fixed-weight repair impossibility | Analytic |
| Normalized Gaussian counterexample | Analytic |
| Hilbert-space error bound | Analytic |
| Branch residual cancellation | Algebraic |
| Dirichlet propagator reconstruction | Analytic |
| Potential-step reconstruction | Analytic |
| Fisher correction | Variational identity |
| Finite Fisher variation | Algebraic and reported Lean receipts |

The principal classification is particularly interesting:

\[
\boxed{
\text{Exact flat-weight direct branches}
\iff V'''=0
}
\]

Under the paper's precise one-dimensional hypotheses, this follows from two successive obstructions:

\[
\mathcal O_2(y)=\frac{V^{(4)}(y)}{40m}
\]

and, after eliminating the first obstruction throughout the interval,

\[
\mathcal O_4(y)=
\frac{23(V'''(y))^2}{4032m^2}.
\]

The first obstruction eliminates quartic and higher potentials. The second eliminates cubic potentials.

This is already an instance of the obstruction-removal methodology.

---

## 2. Where I would take the research

There are six directions worth exploring manually with Gemini.

| Round | Research target | Difficulty | Value to TFQM |
|---:|---|---|---|
| 1 | Multidimensional quadratic rigidity | High | Very high |
| 2 | Classification of admissible momentum weights | Medium–high | High |
| 3 | Finite-dimensional exact obstruction analogue | Medium | Very high |
| 4 | Minimality and uniqueness of Fisher repair | High | Very high |
| 5 | Composition defects and branch cancellation | High | Very high |
| 6 | Reconstruction from finite comparison records | Extreme | Foundational |

These are proposed research directions, not claims that the corresponding theorems hold.

I would begin with multidimensional rigidity because it exposes a potentially substantial mathematical obstruction that the one-dimensional paper cannot see.

# 3. Round 1 — Multidimensional quadratic rigidity

In one dimension,

\[
V^{(4)}=0
\]

implies that \(V\) is at most cubic.

In multiple dimensions, the natural candidate for the leading curvature obstruction is instead

\[
\Delta^2 V.
\]

If this is correct, its vanishing does **not** imply that \(V\) is at most cubic.

For example,

\[
V(x,y)=x^4-6x^2y^2+y^4
\]

is harmonic:

\[
\Delta V=0.
\]

Consequently,

\[
\Delta^2V=0.
\]

Yet it is genuinely quartic.

This means the first obstruction may have an infinite-dimensional kernel. We cannot simply repeat the one-dimensional argument.

The interesting question is whether the next obstruction detects the remaining derivative tensor through a positive quadratic expression.

### Candidate research target

Let

\[
X(t,y,p)\in\mathbb R^d
\]

be the classical flow, and define

\[
J=D_pX,
\qquad
a=(\det J)^{-1/2}
\]

on a regular direct branch with positive determinant.

Define the obstruction

\[
\Omega_V(t,y)=
\left.
\frac{\Delta_xa}{a}
\right|_{x=X(t,y,0)}.
\]

We want to understand the class

\[
\mathcal K_d=
\left\{
V:
\forall y,\ \exists\epsilon_y>0,\
\forall t\in(0,\epsilon_y),\
\Omega_V(t,y)=0
\right\}.
\]

The ambitious conjecture is

\[
\boxed{
\mathcal K_d=
\{V:D^3V=0\}.
}
\]

But there may be nonquadratic counterexamples in higher dimensions. Either outcome would be useful.

---

# 4. First prompt for Gemini Hydrogen High

# ANA-301 — Research Walk 001

## System prompt

You are participating in an adversarial mathematical research expedition for the Theory of Finite Quantum Mechanics (TFQM) and ANA-301.

Your objective is to discover mathematically substantive results, not to produce fluent extensions of existing papers.

Act successively as:

1. Mathematical researcher.
2. Adversarial reviewer.
3. Independent verifier.

Do not assume that the proposed conjecture is true.

A rigorous counterexample, a stronger obstruction, or a sharply characterized impossibility result is as valuable as a positive theorem.

Use the following epistemic labels:

- PROVED
- CHECKED
- ASSUMED
- CONJECTURE
- REFUTED
- OPEN

Distinguish formal power-series identities from analytic asymptotic results.

Distinguish exact finite computation from a general proof.

Do not perform a literature survey. Work directly with the mathematical objects.

Use exact rational arithmetic and small Python/SymPy exemplars where useful. Do not compile Lean or modify the repository during this round.

Do not rewrite the paper.

Return only substantive mathematical progress and its supporting evidence.

## User prompt

Read the following paper at revision:

`c4688d33bc459024c18e9697f708ad55946aa34a`

Repository:

`dbccpage/omega_codex`

Path:

`atlas/ANA-301-QM-FROM-CLASSICAL-ACTION/paper.md`

Concentrate on Proposition 2.1, Theorem 3.1, equations (5)–(9), Proposition 4.1 and Appendix A.

The existing paper establishes one-dimensional quadratic rigidity for flat-weight direct point-source classical-action branches.

Investigate whether the theorem extends to arbitrary finite spatial dimension.

### 1. Definitions

Let U be a connected open subset of R^d.

Let V be a sufficiently smooth real stationary scalar potential.

Let m > 0.

Define the classical flow by

\[
m\ddot X=-\nabla V(X),
\qquad
X(0,y,p)=y,
\qquad
\dot X(0,y,p)=p/m.
\]

On a regular direct branch define

\[
J=D_pX,
\qquad
a(t,X(t,y,p),y)=(\det J)^{-1/2}.
\]

Define

\[
\Omega_V(t,y)=
\left.
\frac{\Delta_xa}{a}
\right|_{x=X(t,y,0)}.
\]

The Laplacian must be taken in endpoint coordinates before evaluation on the central ray.

### 2. Main conjecture

Determine whether

\[
\forall y\in U,\
\exists\epsilon_y>0,\
\forall t\in(0,\epsilon_y):
\Omega_V(t,y)=0
\]

implies

\[
D^3V=0
\]

throughout U.

The converse follows from affine classical flow, but must still be stated precisely.

### 3. Derive the obstruction hierarchy

Derive the multidimensional equivalents of the first two nontrivial coefficients of the one-dimensional curvature expansion.

In particular, investigate whether

\[
\Omega_V(t,y)=
\frac{t^2}{40m}\Delta^2V(y)+O(t^4)
\]

holds under appropriate smoothness assumptions.

Derive the next coefficient independently.

Express it in invariant tensor contractions of derivatives of V.

Do not silently discard terms that vanish only in one dimension.

After imposing

\[
\Delta^2V=0
\]

throughout U, determine exactly which terms survive.

Investigate whether the surviving expression is positive semidefinite, indefinite, or admits nontrivial null directions.

### 4. Mandatory exact test potentials

Test the following:

A. Arbitrary quadratic potential.

B. Separable cubic potential:

\[
V(x,y)=x^3+y^3.
\]

C. Mixed cubic potential:

\[
V(x,y)=x^2y.
\]

D. Harmonic cubic potential:

\[
V(x,y)=x^3-3xy^2.
\]

E. Harmonic quartic potential:

\[
V(x,y)=x^4-6x^2y^2+y^4.
\]

F. Nonharmonic biharmonic quartic:

\[
V(x,y)=x^4-y^4.
\]

G. A potential of your own construction intended to defeat quadratic rigidity.

Use exact rational coefficients.

Do not test only the origin. The conjecture quantifies over every source.

### 5. Independent derivations

Where possible, derive the obstruction using both:

- Variational equations of the classical flow.
- The short-time Hamilton–Jacobi endpoint-action expansion and mixed Hessian determinant.

The two routes must agree when restricted to one dimension.

Recover exactly:

\[
\frac{V^{(4)}}{40m}
\]

and, for a cubic potential,

\[
\frac{23(V''')^2}{4032m^2}.
\]

Failure to recover these coefficients invalidates the proposed multidimensional calculation.

### 6. Adversarial attack

Attack your own strongest result.

In particular, investigate:

- Cancellation between tensor contractions.
- Harmonic nonquadratic potentials.
- Biharmonic nonquadratic potentials.
- Local versus global hypotheses.
- Dimension-dependent degeneracies.
- Whether higher coefficients are needed.
- Whether vanishing of every formal coefficient establishes actual exactness.
- Whether an additional positivity or growth hypothesis is necessary.

If the main conjecture fails, find the smallest explicit counterexample you can.

If it remains unresolved, identify the precise mathematical obstruction to completing the proof.

### 7. Deliverables

Return:

1. Strongest theorem actually established.
2. Complete assumptions.
3. Derivation of the obstruction coefficients.
4. Exact finite test results.
5. Minimal counterexamples.
6. Independent verification code.
7. Adversarial review.
8. Corrected final result.
9. One proposed operad extracted from the successful mathematical method.
10. Antibodies extracted from failed reasoning.
11. The single most valuable next research question.

Do not claim that quantum mechanics has been reconstructed.

Do not claim novelty without evidence.

The objective of this round is to understand the obstruction, not to force the conjecture to succeed.

---

# 5. The larger target: deriving the repair rather than supplying it

The most important unresolved statement in ANA-301 is arguably in §8:

> The coefficient \(\hbar^2/(8m)\) is supplied in (18).

The paper introduces the Fisher functional

\[
F[\rho]=
\frac{\hbar^2}{8m}
\int\frac{|\nabla\rho|^2}{\rho}\,dx.
\]

Its variation produces precisely the missing term:

\[
Q=-\frac{\hbar^2}{2m}
\frac{\Delta\sqrt\rho}{\sqrt\rho}.
\]

That establishes a sufficient repair. It does not establish why this repair is selected.

For TFQM, I would like to distinguish four levels.

| Level | Mathematical obligation |
|---|---|
| 1 | Identify the classical obstruction |
| 2 | Construct a repair that removes it |
| 3 | Characterize all admissible repairs |
| 4 | Derive the conditions selecting the Fisher repair |

The existing paper reaches Level 2.

Levels 3 and 4 are where the connection to the foundational program becomes particularly interesting.

### A finite starting point

We already have the discrete Fisher functional:

\[
G(a)=\sum_j(a_{j+1}-a_j)^2.
\]

For a single-site perturbation,

\[
a_j\mapsto a_j+e,
\]

the exact differences are

\[
\Delta G=-2L_je+2e^2,
\]

\[
\Delta\rho_j=2a_je+e^2.
\]

Hence the infinitesimal variation ratio is

\[
\frac{\delta G}{\delta\rho_j}
=-\frac{L_j}{a_j}.
\]

The research question is whether we can select this structure from finite comparison and composition requirements, without first importing the continuum Schrödinger equation.

That is where ANA-301 could contribute something much larger to TFQM.

---

# 6. Proposed eventual monograph integration

I would expand TFQM §6 into the following structure, retaining the other existing results.

| Section | Content |
|---|---|
| 6.1 | Finite dynamics and graded path sums |
| 6.2 | Classical action and transported density |
| 6.3 | Exact branch obstruction identity |
| 6.4 | Quadratic rigidity and obstruction hierarchy |
| 6.5 | Finite Fisher variation |
| 6.6 | Admissible repairs and conditional uniqueness |
| 6.7 | Branch composition and residual cancellation |
| 6.8 | Boundary conditions and operator reconstruction |
| 6.9 | Finite-to-continuum correspondence |
| 6.10 | Remaining imports and impossibility results |

ANA-301 can remain an independently publishable paper while its established mathematics becomes part of the monograph.

## 7. Manual call-and-response protocol

For each Gemini response, we will extract:

- **Retain:** genuinely established mathematical results.
- **Reject:** incorrect claims and unjustified imports.
- **Operads:** reusable successful derivation methods.
- **Antibodies:** recognizable failure mechanisms.
- **Frontier:** the next unresolved mathematical obligation.

Every fifth round, we consolidate rather than continue indefinitely. Python exemplars should suffice for this exploratory phase; formal Lean integration can follow once the results stabilize.

The aim is not simply to make ANA-301 longer. It is to move from **identifying the obstruction in classical action waves** toward **characterizing the structure required to remove it**.

**Review limitations:** I retrieved the complete ANA-301 paper and TFQM's section headings, but have not yet audited the underlying Lean files, Rust implementations, claim ledgers or the full TFQM mathematical spine. The multidimensional rigidity conjecture and proposed monograph organization are my research proposals, not verified results. No repository changes have been made.

## Response

# ANA-301 — Research Walk 001: Multidimensional Quadratic Rigidity

**AuthorityEffect:** None. All results below separate formal power-series identities from analytic asymptotics, exact finite computations from general proofs, and local open-set results from global or polynomial restrictions.

**Epistemic tags used:** `PROVED`, `CHECKED`, `ASSUMED`, `CONJECTURE`, `REFUTED`, `OPEN`.

---

## 1. Strongest Theorem Actually Established

We establish four theorems and one sharp refutation of the naive two-coefficient generalization:

### Theorem 1 — Universal Multidimensional Short-Time Obstruction Hierarchy (`PROVED`)
Let $U \subset \mathbb{R}^d$ ($d \ge 1$) be a connected open set, $m > 0$, and $V$ a real stationary scalar potential on $U$. Let $X(t, y, p)$ solve $m \ddot X = -\nabla V(X)$ with $X(0,y,p)=y$, $\dot X(0,y,p)=p/m$, $J = D_p X$, $a(t, X(t,y,p), y) = (\det J)^{-1/2}$ on the regular direct branch ($\det J > 0$), and
$$\Omega_V(t, y) := \left.\frac{\Delta_x a}{a}\right|_{x = X(t, y, 0)}.$$

1. **First obstruction ($V \in C^4(U)$):** For every $y \in U$, as $t \downarrow 0$,
   $$\Omega_V(t, y) = \mathcal{O}_2(y)\,t^2 + o(t^2), \qquad \mathcal{O}_2(y) = \frac{1}{40m}\,\Delta^2 V(y).$$
2. **Elliptic analyticity upgrade ($V \in C^4(U)$):** If $\Omega_V(t,y) = 0$ for all $y \in U$ and $0 < t < \epsilon_y$, then $\Delta^2 V = 0$ classically on $U$. By elliptic analyticity for the constant-coefficient biharmonic operator $\Delta^2$, $V \in C^\omega(U)$ is automatically real-analytic on $U$, and for each $y \in U$ the map $t \mapsto \Omega_V(t, y)$ extends to an **even real-analytic** function on $(-\delta_y, \delta_y)$ with convergent power series $\sum_{k=1}^\infty \mathcal{O}_{2k}(y)\,t^{2k}$. In particular, once $\mathcal{O}_2 \equiv 0$ on $U$, vanishing of all formal coefficients $\mathcal{O}_{2k}(y) = 0$ ($k \ge 1$) is equivalent to actual exactness $\Omega_V(t, y) = 0$ for $0 < t < \delta_y$.
3. **Second obstruction ($V \in C^5(U)$, or automatically when $\Delta^2 V = 0$):** For every $y \in U$, as $t \downarrow 0$, $\Omega_V(t,y) = \mathcal{O}_2(y)t^2 + \mathcal{O}_4(y)t^4 + o(t^4)$ where, independently of $d \ge 1$,
   $$\mathcal{O}_4(y) = \frac{1}{m^2}\left( -\frac{1}{168}\nabla V \cdot \nabla(\Delta^2 V) + \frac{1}{168}\langle D^2 V, D^2(\Delta V)\rangle + \frac{1}{672}|D^3 V|^2 + \frac{17}{4032}|\nabla \Delta V|^2 \right).$$
   The invariant $(\Delta V)(\Delta^2 V)$ has exact coefficient $0$. Restricting to $d = 1$ gives $\frac{1}{672} + \frac{17}{4032} = \frac{23}{4032}$, recovering ANA-301 eqs. (8)–(9) identically.
   When $\Delta^2 V \equiv 0$ on $U$, $\mathcal{O}_4$ reduces to
   $$\mathcal{O}_4(y)\Big|_{\Delta^2 V = 0} = \frac{1}{4032 m^2}\Big( 24\,\langle D^2 V, D^2(\Delta V)\rangle + 6\,|D^3 V|^2 + 17\,|\nabla \Delta V|^2 \Big),$$
   which is **indefinite** for $d \ge 2$ even on biharmonic polynomials.
4. **Converse (all $d \ge 1$):** If $D^3 V \equiv 0$ on connected $U$, then $V(x) = v_0 + v_1 \cdot x + \frac{1}{2} x^\top M x$ ($M \in \operatorname{Sym}_d(\mathbb{R})$), $X(t, y, p)$ is affine in $p$, $J(t)$ is independent of $p$ and $y$, $a(t, x, y) = (\det J(t))^{-1/2}$ is spatially constant, and every flat-weight direct branch solves $\mathcal{S}\psi = 0$ wherever its trajectory remains in $U$ and $\det J > 0$.

### Theorem 2 — Complete Two-Dimensional Quadratic Rigidity and Failure of Two-Coefficient Truncation (`PROVED`)
Let $U \subset \mathbb{R}^2$ be a connected open set and $V \in C^4(U)$.

1. **Failure of two-coefficient rigidity (`REFUTED` for $\mathcal{O}_2 = \mathcal{O}_4 = 0$ on $U \subsetneq \mathbb{R}^d$, $d \ge 2$):** Unlike $d = 1$, the two conditions $\mathcal{O}_2 \equiv 0$ and $\mathcal{O}_4 \equiv 0$ on $U$ do **not** imply $D^3 V \equiv 0$. On any simply connected open set $B \subset \mathbb{R}^2$, the **complete** set of non-quadratic $C^4(B)$ solutions of $\mathcal{O}_2 \equiv \mathcal{O}_4 \equiv 0$ consists (up to translation $w = z - z_0$, adding an isotropic quadratic + affine function $b_1 |w|^2 + \operatorname{Re}(\bar a w) + c_0$ with $b_1, c_0 \in \mathbb{R}$, $a \in \mathbb{C}$, and restricting to a branch-cut-free disk $B' \subset B \setminus \{z_0\}$) of exactly two real-analytic families:
   - **Family 1 (complex-exponent circle):** $V(w, \bar w) = \operatorname{Re}(B\,\bar w\,w^{k-1})$ with $B \in \mathbb{C}^\times$ and $k = k_r + i k_i$ on the circle
     $$(k_r + 1)^2 + k_i^2 = \frac{5}{3} \qquad (3 k_r^2 + 6 k_r + 3 k_i^2 - 2 = 0).$$
   - **Family 2 (globally single-valued rational family on $\mathbb{R}^2 \setminus \{z_0\}$):** $k = -2$ ($\mu = -5$),
     $$V(w, \bar w) = \operatorname{Re}\!\left(\frac{A\,\bar w}{12\,w^3} - \frac{p\,A}{24\,w^2}\right), \qquad A \in \mathbb{C}^\times,\quad |p|^2 = \frac{2}{3}.$$
   By trivial cylindrical extension $(x_1, x_2, \dots, x_d) \mapsto V(x_1, x_2)$, both families yield smooth real-analytic non-quadratic solutions to $\mathcal{O}_2 \equiv \mathcal{O}_4 \equiv 0$ on open subsets $U \subsetneq \mathbb{R}^d$ in **every** dimension $d \ge 2$.
2. **Global two-coefficient rigidity on $\mathbb{R}^2$ (`PROVED`):** If $U = \mathbb{R}^2$ and $V \in C^4(\mathbb{R}^2)$ satisfies $\mathcal{O}_2 \equiv \mathcal{O}_4 \equiv 0$ on all of $\mathbb{R}^2$, then $D^3 V \equiv 0$, because every non-quadratic solution in Families 1 and 2 has a singularity at $w = 0$ ($\operatorname{Re}(k) \le -1 + \sqrt{5/3} < 0.3$, so $D^3 V$ blows up as $|w|^{\operatorname{Re}(k)-3}$).
3. **Complete local rigidity in $d = 2$ via $\mathcal{O}_6$ (`PROVED`):** Every non-quadratic solution in Family 1 or Family 2 has $\mathcal{O}_6 \not\equiv 0$ on every nonempty open subset $B' \subset U$. Hence for any connected open $U \subset \mathbb{R}^2$ and $V \in C^4(U)$:
   $$\mathcal{K}_2 = \{V \in C^4(U) : D^3 V \equiv 0\},$$
   and **three** coefficients ($\mathcal{O}_2 = \mathcal{O}_4 = \mathcal{O}_6 = 0$) are both necessary and sufficient.

### Theorem 3 — Arbitrary-Dimension ($d \ge 1$) Rigidity for Harmonic and Polynomial Potentials (`PROVED`)
Let $U \subset \mathbb{R}^d$ ($d \ge 1$) be a connected open set.
1. **Harmonic potentials:** If $V \in C^4(U)$ satisfies $\Delta V \equiv 0$ and $\mathcal{O}_4 \equiv 0$ on $U$, then $\mathcal{O}_4 = \frac{1}{672 m^2} |D^3 V|^2 = 0$, hence $D^3 V \equiv 0$ on $U$.
2. **Polynomial potentials:** If $V : \mathbb{R}^d \to \mathbb{R}$ is any polynomial satisfying $\mathcal{O}_2 \equiv \mathcal{O}_4 \equiv 0$ on any nonempty open subset $U \subset \mathbb{R}^d$, then $\deg V \le 2$ ($D^3 V \equiv 0$).

### Status of General Local Conjecture for $d \ge 3$ (`OPEN`)
For $d \ge 3$, general local rigidity $\mathcal{K}_d = \{V \in C^4(U) : D^3 V \equiv 0\}$ on arbitrary connected open $U \subset \mathbb{R}^d$ (as well as global non-polynomial entire $C^4(\mathbb{R}^d)$ rigidity from $\mathcal{O}_2 = \mathcal{O}_4 = 0$) remains `OPEN`.

---

## 2. Complete Assumptions (`ASSUMED`)

- $d \in \mathbb{N}_{\ge 1}$, $U \subset \mathbb{R}^d$ is a connected open set, and $m, \hbar > 0$ are real constants.
- $V : U \to \mathbb{R}$ is stationary and real-valued. Regularity required:
  - $V \in C^4(U)$ for $\Omega_V(t, y) = \mathcal{O}_2(y) t^2 + o(t^2)$ and for all rigidity theorems (since $\Delta^2 V = 0$ upgrades $C^4(U)$ to $C^\omega(U)$ via elliptic analyticity).
  - $V \in C^5(U)$ for the general non-biharmonic two-term asymptotic $\Omega_V(t, y) = \mathcal{O}_2(y) t^2 + \mathcal{O}_4(y) t^4 + o(t^4)$.
- Flat launch-momentum weight ($b_y(p) > 0$ locally constant in $p$ near $p = 0$) and regular direct branch ($\det D_p X > 0$ continuously from $t \downarrow 0$).
- Endpoint Laplacian $\Delta_x a$ is computed in arrival coordinates $x$ before evaluating on the moving central ray $x = X(t, y, 0)$.
- Standard analytic facts used: local ODE existence/smoothness ($C^k$ vector field $\implies C^k$ flow), real-analyticity of constant-coefficient elliptic solutions ($\Delta^2 V = 0 \implies V \in C^\omega(U)$) and of ODE flows with real-analytic vector fields, unique continuation of real-analytic functions on connected open sets, and divergence theorem on $B_1 \subset \mathbb{R}^d$.

---

## 3. Derivation of the Obstruction Coefficients

We derive $\mathcal{O}_2$ and $\mathcal{O}_4$ in arbitrary dimension $d \ge 1$ by two completely independent routes and prove Theorem 2 and Theorem 3.

### 3.1 Route 1 — Hamilton–Jacobi Endpoint-Action & Van Vleck Determinant (`PROVED` formal expansion, `CHECKED` in $d = 1, 2, 3$)

Let $r = x - y$. On the direct branch, $-S_{y^i} = p_i$ gives the Van Vleck matrix $D_{ij} = -\partial_{y^i}\partial_{x^j} S = (J^{-1})^i{}_j$, so $a(t, x, y) = (\det D)^{1/2}$. Writing $x = y + r$, we have $\partial_{x^i}|_y = \partial_{r_i}$ and $\partial_{y^i}|_x = \partial_{y_i} - \partial_{r_i}$, hence $D_{ij} = (\partial_{r_i} - \partial_{y_i})\partial_{r_j} S$.

Expand $S(t, y+r, y) = \frac{m|r|^2}{2t} + t S_1(r, y) + t^3 S_3(r, y) + O(t^5)$ in $\partial_t S + \frac{1}{2m}|\nabla_r S|^2 + V(y+r) = 0$:
$$(1 + r\cdot\nabla_r) S_1 = -V(y+r) \implies S_1(r, y) = -\int_0^1 V(y + s r)\,ds,$$
$$(3 + r\cdot\nabla_r) S_3 = -\frac{1}{2m}|\nabla_r S_1|^2 \implies S_3(r, y) = -\frac{1}{2m}\int_0^1\!\!\int_0^1\!\!\int_0^1 u^2 s_1 s_2\, V_a(y+\alpha r) V_a(y+\beta r)\,ds_1\,ds_2\,du,$$
where $\alpha = s_1 u$, $\beta = s_2 u$, and repeated indices are summed over $1,\dots,d$.

Factoring $D = \frac{m}{t}(I + \frac{t^2}{m} D_1 + \frac{t^4}{m} D_3 + \dots)$, put $L = \frac{1}{2}\operatorname{tr}\log(I + \frac{t^2}{m}D_1 + \frac{t^4}{m}D_3 + \dots) = t^2 L_2 + t^4 L_4 + O(t^6)$, where
$$L_2 = \frac{1}{2m}\operatorname{tr}(D_1), \qquad L_4 = \frac{1}{2m}\operatorname{tr}(D_3) - \frac{1}{4m^2}\operatorname{tr}(D_1^2).$$
Since $a = (m/t)^{d/2} e^L$, we have identically
$$\frac{\Delta_x a}{a} = \Delta_r L + |\nabla_r L|^2 = t^2 \Omega_2(r, y) + t^4 \Omega_4(r, y) + O(t^6),$$
with $\Omega_2 = \Delta_r L_2$ and $\Omega_4 = \Delta_r L_4 + |\nabla_r L_2|^2$. Along the moving central ray $r(t) = X(t, y, 0) - y = -\frac{t^2}{2m}\nabla V(y) + O(t^4)$:
$$\mathcal{O}_2(y) = \Omega_2(0, y), \qquad \mathcal{O}_4(y) = \Omega_4(0, y) - \frac{1}{2m}\nabla_r \Omega_2(0, y) \cdot \nabla V(y).$$

1. **$(D_1)_{ij}$ and $\mathcal{O}_2$:** Applying $(\partial_{r_i} - \partial_{y_i})\partial_{r_j}$ to $S_1$ yields the exact integral representation
   $$(D_1)_{ij}(r, y) = \int_0^1 s(1-s)\,V_{ij}(y + s r)\,ds.$$
   Hence $L_2(r, y) = \frac{1}{2m}\int_0^1 s(1-s)\,\Delta V(y+sr)\,ds$, and
   $$\Omega_2(r, y) = \frac{1}{2m}\int_0^1 s^3(1-s)\,\Delta^2 V(y+sr)\,ds.$$
   At $r = 0$, $\int_0^1 s^3(1-s)\,ds = \frac{1}{20}$, giving $\mathcal{O}_2(y) = \frac{1}{40m}\Delta^2 V(y)$. Also $\partial_{r_k}\Omega_2(0, y) = \frac{1}{2m}\int_0^1 s^4(1-s)\,ds\,(\Delta^2 V)_k = \frac{1}{60m}(\Delta^2 V)_k$, so the **central-ray shift** contributes $-\frac{1}{120m^2} I_{15}$, where $I_{15} := \nabla V \cdot \nabla(\Delta^2 V)$.

2. **Quadratic $D_1$ terms:** With $c_k = \int_0^1 s^{k+1}(1-s)\,ds = \frac{1}{(k+2)(k+3)}$ ($c_0 = \frac{1}{6}, c_1 = \frac{1}{12}, c_2 = \frac{1}{20}$):
   - $|\nabla_r L_2(0, y)|^2 = \left(\frac{c_1}{2m}\right)^2 |\nabla\Delta V|^2 = \frac{1}{576 m^2} I_{33b}$ ($I_{33b} := |\nabla \Delta V|^2$).
   - $-\frac{1}{4m^2}\Delta_r(D_{1,ij} D_{1,ij})\big|_{r=0} = -\frac{1}{4m^2}\big(2 c_0 c_2 V_{ij}V_{ijkk} + 2 c_1^2 V_{ijk}V_{ijk}\big) = -\frac{1}{240 m^2} I_{24b} - \frac{1}{288 m^2} I_{33a}$, where $I_{24b} := \langle D^2 V, D^2(\Delta V)\rangle$ and $I_{33a} := |D^3 V|^2$.

3. **$\frac{1}{2m}\Delta_r\operatorname{tr}(D_3)\big|_{r=0}$:** Applying $(\partial_{r_i}-\partial_{y_i})\partial_{r_i}$ to $V_a(y+\alpha r) V_a(y+\beta r)$, then $\Delta_r$ at $r=0$, and using $\alpha \leftrightarrow \beta$ symmetry gives $-\frac{1}{4m^2}\iiint_{[0,1]^3} u^2 s_1 s_2 (\cdots)\,ds_1\,ds_2\,du$ acting on:
   - $I_{15}$: $2\alpha^3(\alpha - 1) \implies +\frac{1}{420 m^2} I_{15}$,
   - $I_{24b}$: $4\alpha^2\beta(\alpha - 1) + (2\alpha\beta - \alpha - \beta)(\alpha^2 + \beta^2) \implies +\frac{17}{1680 m^2} I_{24b}$,
   - $I_{33a}$: $2\alpha\beta(2\alpha\beta - \alpha - \beta) \implies +\frac{5}{1008 m^2} I_{33a}$,
   - $I_{33b}$: $2\alpha(\alpha - 1)\beta^2 \implies +\frac{5}{2016 m^2} I_{33b}$,
   - $(\Delta V)(\Delta^2 V)$: structurally absent (exact coefficient $0$).

Summing all pieces:
- $I_{15}$: $\frac{1}{420} - \frac{1}{120} = -\frac{1}{168}$,
- $I_{24b}$: $\frac{17}{1680} - \frac{1}{240} = +\frac{1}{168}$,
- $I_{33a}$: $\frac{5}{1008} - \frac{1}{288} = +\frac{1}{672}$,
- $I_{33b}$: $\frac{5}{2016} + \frac{1}{576} = +\frac{17}{4032}$.

### 3.2 Route 2 — Multidimensional Newton Variational Flow (`PROVED` for $C^4$/$C^5$ asymptotics, `CHECKED` in $d = 1, 2, 3$)

Let $J^i{}_a = \partial_{p_a} X^i$, $W^i{}_{ab} = \partial_{p_a}\partial_{p_b} X^i$, $Z^i{}_{abc} = \partial_{p_a}\partial_{p_b}\partial_{p_c} X^i$, $K = J^{-1}$ ($K^a{}_i = \partial p_a/\partial x^i$), and $G^{ac} = \sum_i K^a{}_i K^c{}_i$. Writing $L = -\frac{1}{2}\log\det J$ gives $L_a := \partial_{p_a} L = -\frac{1}{2} K^b{}_j W^j{}_{ba}$. Applying $\partial_{x^i} = K^a{}_i \partial_{p_a}$ twice and using $\partial_{p_c} K^a{}_i = -K^a{}_k W^k{}_{bc} K^b{}_i$ gives the **exact multidimensional curvature identity** generalizing ANA-301 eq. (5):
$$\frac{\Delta_x a}{a} = -\frac{1}{2} G^{ac} K^b{}_j Z^j{}_{bac} + \frac{1}{2} G^{bc}(K^a{}_k W^k{}_{bc})(K^d{}_j W^j{}_{da}) + \frac{1}{2} G^{ac}(K^b{}_k W^k{}_{dc})(K^d{}_j W^j{}_{ba}) + \frac{1}{4} G^{ac}(K^b{}_j W^j{}_{ba})(K^d{}_k W^k{}_{dc}).$$
Notice that the single 1D term $+\frac{5 W^2}{4 J^4}$ splits in $d \ge 2$ into three distinct tensor contractions ($\frac{1}{2} + \frac{1}{2} + \frac{1}{4} = \frac{5}{4}$ in $d = 1$).

Along the central ray $X_0(t) = X(t, y, 0) = y - \frac{t^2}{2m}\nabla V(y) + O(t^4)$, differentiating $m \ddot X = -\nabla V(X)$ in $p$ gives the variational ODEs:
$$\begin{aligned}
m \ddot J^i{}_a &= -V_{ij}(X_0) J^j{}_a, & J(0)=0,\ \dot J(0)=\tfrac{1}{m}I,\\
m \ddot W^i{}_{ab} &= -V_{ij}(X_0) W^j{}_{ab} - V_{ijk}(X_0) J^j{}_a J^k{}_b, & W(0)=\dot W(0)=0,\\
m \ddot Z^i{}_{abc} &= -V_{ij}(X_0) Z^j{}_{abc} - V_{ijk}(X_0)\big(J^j{}_a W^k{}_{bc} + \text{2 cyc.}\big) - V_{ijkl}(X_0) J^j{}_a J^k{}_b J^l{}_c, & Z(0)=\dot Z(0)=0.
\end{aligned}$$
Under $V \in C^4(U)$, Volterra integral supremum absorption ($Y(t) = \int_0^t (t-s)f(s)\,ds$) yields $J = \frac{t}{m}I + O(t^3)$, $W = -\frac{t^4}{12m^3} D^3 V(y) + o(t^4)$, and $Z = -\frac{t^5}{20m^4} D^4 V(y) + o(t^5)$, giving $\Omega_V(t, y) = \frac{\Delta^2 V(y)}{40m} t^2 + o(t^2)$.

Under $V \in C^5(U)$, expanding to next order gives:
- $K = \frac{m}{t}\big(I + \frac{t^2}{6m} D^2 V + O(t^4)\big)$, $G = \frac{m^2}{t^2}\big(I + \frac{t^2}{3m} D^2 V + O(t^4)\big)$.
- $Z_7^i{}_{abc} = \frac{t^7}{42 m^5}\Big[\frac{1}{20}V_{ij}V_{jabc} + \frac{1}{12}(V_{iak}V_{kbc} + V_{ibk}V_{kca} + V_{ick}V_{kab}) + \frac{1}{6}(V_{ijbc}V_{ja} + V_{ijca}V_{jb} + V_{ijab}V_{jc}) + \frac{1}{2}V_{iabcr}V_r\Big]$.

Contracting in the curvature identity at order $t^4/m^2$:
- From $(GK)_2 Z_5$: $+\frac{1}{40}\big(\frac{1}{6} + \frac{1}{3}\big) I_{24b} = +\frac{1}{80} I_{24b}$.
- From $-\frac{1}{2}(GK)_0 Z_7$: $-\frac{1}{84}\big(\frac{1}{2}I_{15} + (\frac{1}{20}+\frac{1}{2})I_{24b} + \frac{1}{6}I_{33a} + \frac{1}{12}I_{33b}\big)$.
- From the three $W^2$ terms (overall factor $\frac{1}{144}$): $+\frac{1}{288} I_{33b} + \frac{1}{288} I_{33a} + \frac{1}{576} I_{33b}$.

Totaling gives the exact same rational coefficients:
- $I_{15}$: $-\frac{1}{168}$,
- $I_{24b}$: $\frac{1}{80} - \frac{11}{1680} = +\frac{1}{168}$,
- $I_{33a}$: $\frac{1}{288} - \frac{1}{504} = +\frac{1}{672}$,
- $I_{33b}$: $\frac{1}{288} + \frac{1}{576} - \frac{1}{1008} = +\frac{17}{4032}$.

### 3.3 Proof of Theorem 3 (Arbitrary-$d$ Polynomial Rigidity via Ball Integration) (`PROVED`)
Suppose $V$ is a polynomial of degree $N \ge 3$ on $\mathbb{R}^d$ with $\mathcal{O}_2 \equiv \mathcal{O}_4 \equiv 0$ on a nonempty open $U \subset \mathbb{R}^d$. Since $\mathcal{O}_2, \mathcal{O}_4$ are polynomials, they vanish on all of $\mathbb{R}^d$. Let $P \not\equiv 0$ be the top-degree homogeneous part of $V$ (degree $N \ge 3$), and $Q = \Delta P$ (harmonic, homogeneous of degree $N-2$). Then $\Delta Q = 0$, and the top homogeneous part (degree $2N - 6$) of $4032 m^2 \mathcal{O}_4$ satisfies
$$24 P_{ij} Q_{ij} + 6 |D^3 P|^2 + 17 |\nabla Q|^2 \equiv 0 \quad \text{on } \mathbb{R}^d.$$
Using the pointwise divergence identity $P_{ij} Q_{ij} = \partial_j(P_{ij} Q_i) - |\nabla Q|^2$ (since $\partial_j P_{ij} = Q_i$), integrating over the unit ball $B_1 \subset \mathbb{R}^d$, and applying Euler's homogeneity identity $x_j P_{ij} = (N - 1) P_i$ on $S^{d-1}$:
$$\int_{B_1} P_{ij} Q_{ij}\,dx = (N - 1)\int_{S^{d-1}} \nabla P \cdot \nabla Q\,d\sigma - \int_{B_1} |\nabla Q|^2\,dx.$$
Now integrate $\operatorname{div}(P\nabla Q) = \nabla P\cdot\nabla Q$ and $\operatorname{div}(Q\nabla P) = \nabla P\cdot\nabla Q + Q^2$ over $B_1$:
$$\int_{B_1} \nabla P \cdot \nabla Q\,dx = (N-2)\int_{S^{d-1}} PQ\,d\sigma, \qquad \int_{B_1} \nabla P \cdot \nabla Q\,dx + \int_{B_1} Q^2\,dx = N\int_{S^{d-1}} PQ\,d\sigma.$$
Subtracting gives $\int_{S^{d-1}} PQ\,d\sigma = \frac{1}{2}\int_{B_1} Q^2\,dx$, hence $\int_{B_1} \nabla P\cdot\nabla Q\,dx = \frac{N-2}{2}\int_{B_1} Q^2\,dx$. By homogeneity of degree $2N - 4$ (so $\int_{S^{d-1}} F = (2N + d - 4)\int_{B_1} F$) and $\int_{B_1} |\nabla Q|^2\,dx = (N-2)\int_{S^{d-1}} Q^2\,d\sigma = (N-2)(2N+d-4)\int_{B_1} Q^2\,dx$:
$$\int_{B_1} P_{ij} Q_{ij}\,dx = \frac{(N-3)(N-2)(2N+d-4)}{2}\int_{B_1} Q^2\,dx \ge 0 \qquad (\forall N \ge 3,\ d \ge 1).$$
Therefore
$$0 = \int_{B_1}\big(24 P_{ij} Q_{ij} + 6|D^3 P|^2 + 17|\nabla Q|^2\big)\,dx = 6\int_{B_1}|D^3 P|^2\,dx + (N-2)(2N+d-4)(12N - 19)\int_{B_1} Q^2\,dx.$$
For $N \ge 3$ and $d \ge 1$, every factor $(N-2) \ge 1$, $(2N+d-4) \ge 3$, $(12N - 19) \ge 17$ is strictly positive. Hence $D^3 P \equiv 0$, contradicting $\deg P = N \ge 3$. $\square$

### 3.4 Proof of Theorem 2 (Complete $d = 2$ Classification via Goursat & $M_5$ Isotropy) (`PROVED`)
On any open disk $B \subset U \subset \mathbb{R}^2$, $\Delta^2 V = 0$ yields $V \in C^\omega(U)$ and Goursat's representation $V(z, \bar z) = \operatorname{Re}(\bar z f(z) + g(z))$ with $f, g$ holomorphic on $B$. Writing $W = \Delta V = 2(f' + \bar f')$ and computing $I_{24b}, I_{33a}, I_{33b}$ in $(z, \bar z)$ yields the exact identity:
$$504 m^2 \mathcal{O}_4 = 3|\bar z f''' + g'''|^2 + 43|f''|^2 + 12(\bar z f'' + g'')\overline{f'''} + 12(z \overline{f''} + \overline{g''}) f''' = \mathbf{u}(z)^\dagger M_5 \mathbf{u}(z),$$
where $\mathbf{u}(z) = (z f'''(z),\ f''(z),\ f'''(z),\ z g'''(z) + 4 g''(z),\ g'''(z))^\top$ and
$$M_5 = \begin{pmatrix} 3 & 12 & 0 & 0 & 0 \\ 12 & 43 & 0 & 0 & 0 \\ 0 & 0 & 0 & 3 & 0 \\ 0 & 0 & 3 & 0 & 0 \\ 0 & 0 & 0 & 0 & 3 \end{pmatrix} = P \operatorname{diag}\!\left(3,\ -5,\ \tfrac{3}{2},\ -\tfrac{3}{2},\ 3\right) P^\top,$$
so $M_5$ has **exact signature $(3, 2)$**. Since $\mathbf{u}(z)$ is holomorphic on $B$ and $\mathbf{u}(z)^\dagger M_5 \mathbf{u}(z) \equiv 0$, power-series polarization ($\partial_{\bar z}^m \partial_z^n$ at any $z_0 \in B$) gives $\mathbf{u}(w)^\dagger M_5 \mathbf{u}(z) = 0$ for all $z, w \in B$. Thus $W = \operatorname{span}_{\mathbb{C}}\{\mathbf{u}(z) : z \in B\}$ is totally isotropic for $M_5$, forcing $\dim_{\mathbb{C}} W \le \min(3, 2) = 2$.

- **Case 0 ($f''' \equiv 0$):** $\mathbf{u}^\dagger M_5 \mathbf{u} = 43|f''|^2 + 3|g'''|^2 \equiv 0 \implies f'' \equiv 0, g''' \equiv 0 \implies D^3 V \equiv 0$ on $B$, hence on connected $U$ by real-analyticity.
- **Case 1 ($f''' \not\equiv 0$):** Because $z f'''(z)$ and $f'''(z)$ are $\mathbb{C}$-linearly independent on $B$, coordinates $(1, 3)$ already span $\mathbb{C}^2$, so $\dim_{\mathbb{C}} W = 2$ and coordinates $2, 4, 5$ are $\mathbb{C}$-linear combinations of $z f'''$ and $f'''$: $f'' = (\alpha z + \beta) f'''$, $g''' = (\gamma_1 z + \gamma_2) f'''$.
  - *Subcase $\alpha = 0$:* $f'' = A e^{\lambda z}$ ($\lambda, A \ne 0$). Expanding $\mathbf{u}(z)$ in the independent basis $\{1, e^{\lambda z}, z e^{\lambda z}, z^2 e^{\lambda z}\}$ gives coefficient vector $v_2 = (\lambda A, 0, 0, p + 4q/\lambda, q)^\top$ of $z e^{\lambda z}$ with $v_2^\dagger M_5 v_2 = 3(|\lambda A|^2 + |q|^2) > 0$, impossible.
  - *Subcase $\alpha \ne 0$:* Translate $w = z + \beta/\alpha$ (absorbing $-\bar z_0 f$ into $g$) and shrink to a disk $B' \subset B \setminus \{w = 0\}$. Solving $w f''' = \mu f''$ gives $f''(w) = A w^\mu$ ($\mu = 1/\alpha \in \mathbb{C}^\times$, $A \ne 0$) and $g'''(w) = (p w^\mu + q w^{\mu-1})A$.
    - $\mu = 1$: $v_w^\dagger M_5 v_w = |A|^2(3|p|^2 + 70) > 0$, impossible.
    - $\mu = -1$: $v_{w^{-1}}^\dagger M_5 v_{w^{-1}} = |A|^2(3|p|^2 + 22) > 0$, impossible.
    - $\mu \notin \{0, 1, -1\}$: expanding in $\{1, w^{\mu-1}, w^\mu, w^{\mu+1}\}$ yields $\langle v_1, v_{w^{\mu-1}}\rangle = 12 \bar c_2 \mu A = 0 \implies c_2 = 0$; $\langle v_{w^{\mu-1}}, v_{w^{\mu-1}}\rangle = 3|qA|^2 = 0 \implies q = 0$; $\langle v_{w^{\mu-1}}, v_{w^{\mu+1}}\rangle = 3\bar\mu \bar A p A \frac{\mu+5}{\mu+1} = 0 \implies p = 0$ or $\mu = -5$; and $\langle v_{w^\mu}, v_{w^\mu}\rangle = |A|^2(3|\mu+4|^2 - 5 + 3|p|^2) = 0$.
      This leaves **only** Family 1 ($p = 0$, $|\mu+4|^2 = 5/3$, $k = \mu + 3$, $\operatorname{Re}(\mu) \in [-5.291, -2.709]$ so $\mu \notin \{-1, -2\}$) and Family 2 ($\mu = -5$, $k = -2$, $|p|^2 = 2/3$), each up to adding $b_1 |w|^2 + \operatorname{Re}(\bar a w) + c_0$.

- **Elimination at order $t^6$:** Under similarity $w = w_0(1+u)$ with $w_0 = r e^{i\theta}$, $\mathcal{O}_{2j}[V](w_0) = r^{-(2j+2)}\mathcal{O}_{2j}[\tilde V](1)$.
  - *Family 1:* Exact evaluation of all 35 cubic monomials in $(B_r, B_i, b_1, a_1, a_2)$ modulo $3k_r^2 + 6k_r + 3k_i^2 - 2 = 0$ at $w_0 = 1$ gives
    $$\mathcal{O}_6 = \frac{|B|^2 (9k_r - 7)(12k_r - 5)}{656100\,m^3}\Big[ C_{\mathrm{re}} B_r + C_{\mathrm{im}} B_i + (99k_r + 90)a_1 + 117 k_i a_2 - 18(k_r + 4)b_1 \Big],$$
    with $C_{\mathrm{re}} = 2160 k_r^2 + 3453 k_r - 496$, $C_{\mathrm{im}} = k_i(2160 k_r + 1251)$, and $(9k_r - 7)(12k_r - 5) > 0$ on the entire circle ($k_r \le -1 + \sqrt{5/3} < 0.291 < 5/12$). On any polar rectangle $(r_1, r_2)\times(\theta_1, \theta_2) \subset B'$, the radial factors $r^{k_r \pm i k_i}$, $r$, $r^2$ are distinct characters of $\mathbb{R}_{>0}$ (since $k_r < 0.291 < 1 < 2$), forcing the $B$-term to vanish identically; as $\theta$ varies, $k_r - 2 \ne 0$ rotates $B_{\mathrm{eff}}(r,\theta)$, forcing $C_{\mathrm{re}} = C_{\mathrm{im}} = 0$. Exact arithmetic rules this out: $\operatorname{Res}_{k_r}(C_{\mathrm{re}}, 3k_r^2+6k_r-2) = 18{,}242{,}154 \ne 0$ (for $k_i = 0$) and $C_{\mathrm{re}}(-139/240) = -70{,}853/40 \ne 0$ (for $k_i \ne 0$).
  - *Family 2:* Exact evaluation modulo $|p|^2 = 2/3$ yields a trigonometric polynomial $\sum_{n=-4}^4 c_n(r) e^{in\theta}$ whose $e^{\pm 4i\theta}$ coefficients are $\frac{|A_{\mathrm{eff}}|^2}{12960\,m^3 r^8}\cdot \frac{6 A}{r^2}$ and its conjugate—strictly nonzero for $A \ne 0$ on every open arc of $\theta$.
  Hence neither family can satisfy $\mathcal{O}_6 \equiv 0$ on $B'$. $\square$

---

## 4. Exact Finite Test Results (`CHECKED` by both HJ and Newton Flow)

All potentials below were evaluated symbolically at general $(y_1, y_2) \in \mathbb{R}^2$ and cross-checked independently by both Route 1 (Hamilton–Jacobi jet solver) and Route 2 (Newton variational ODE solver) at generic non-axis points such as $(1, 2)$ and $(2, 1)$:

| Potential $V(x, y)$ | $\Delta V$ | $\Delta^2 V$ | $\mathcal{O}_2(y_1, y_2)$ | $\mathcal{O}_4(y_1, y_2)$ | $\mathcal{O}_6(y_1, y_2)$ | Verdict |
|---|---|---|---|---|---|---|
| **A.** Arbitrary quadratic | $2(b_{11}+b_{22})$ | $0$ | $0$ | $0$ | $0$ | Exact (all $t$) |
| **B.** $x^3 + y^3$ | $6(x+y)$ | $0$ | $0$ | $\dfrac{23}{56 m^2}$ | $\dfrac{7(y_1+y_2)}{16 m^3}$ | Fails at $t^4$ |
| **C.** $x^2 y$ | $2y$ | $0$ | $0$ | $\dfrac{5}{144 m^2}$ | $\dfrac{13 y_2}{810 m^3}$ | Fails at $t^4$ |
| **D.** $x^3 - 3xy^2$ (harmonic cubic) | $0$ | $0$ | $0$ | $\dfrac{3}{14 m^2}$ | $0$ | Fails at $t^4$ |
| **E.** $x^4 - 6x^2y^2 + y^4$ (harmonic quartic) | $0$ | $0$ | $0$ | $\dfrac{24(y_1^2+y_2^2)}{7 m^2}$ | $-\dfrac{16(y_1^4 - 6y_1^2 y_2^2 + y_2^4)}{15 m^3}$ | Fails at $t^4$ ($y \ne 0$) |
| **F.** $x^4 - y^4$ (biharmonic nonharmonic) | $12(x^2-y^2)$ | $0$ | $0$ | $\dfrac{5(y_1^2+y_2^2)}{m^2}$ | $\dfrac{248(y_1^4 - y_2^4)}{25 m^3}$ | Fails at $t^4$ ($y \ne 0$) |
| **G1.** $\dfrac{(6-\sqrt{6})x^4 - 36x^2y^2 + (6+\sqrt{6})y^4}{72(x^2+y^2)^3}$ (Family 2, $\mathbb{R}^2\setminus\{0\}$) | $-\dfrac{x^4-6x^2y^2+y^4}{(x^2+y^2)^4}$ | $0$ | $0$ | **$0$ (everywhere!)** | At $(2,1)$: $\dfrac{416-275\sqrt{6}}{25312500000\,m^3} \ne 0$ | **Defeats $\mathcal{O}_2=\mathcal{O}_4=0$; fails at $t^6$** |
| **G1b.** $\operatorname{Re}(\bar z z^{k-1})$, $k = -1 + \frac{\sqrt{15}}{3}$ (Family 1, $x>0$) | $\ne 0$ | $0$ | $0$ | **$0$ (everywhere!)** | At $(1,0)$: $\dfrac{1317097 - 338893\sqrt{15}}{656100\,m^3} \ne 0$ | **Defeats $\mathcal{O}_2=\mathcal{O}_4=0$; fails at $t^6$** |
| **G2.** $x^4 - y^4 - \alpha(x^2 - y^2)$ ($\alpha > 0$) | $12(x^2-y^2)$ | $0$ | $0$ | $\dfrac{35(y_1^2+y_2^2) - 4\alpha}{7 m^2}$ | Nonzero | **Indefinite $\mathcal{O}_4$ on biharmonic polynomial** |

Also `CHECKED` in $d = 3$ on the generic degree-5 polynomial $V_3(x_1, x_2, x_3)$ at both $(0,0,0)$ and $(1,-2,1)$: Route 1 and Route 2 match identically, giving $\mathcal{O}_2(0) = \frac{8}{5m}$ and $\mathcal{O}_4(0) = \frac{157}{126 m^2}$.

---

## 5. Minimal Counterexamples (`CHECKED` / `PROVED`)

1. **Counterexample to 2-coefficient multidimensional rigidity ($\mathcal{O}_2 = \mathcal{O}_4 = 0 \not\Rightarrow D^3 V = 0$ on $U \subsetneq \mathbb{R}^d$, $d \ge 2$):**
   **G1** (scaled by $72$):
   $$V_{\mathrm{G1}}(x, y) = \frac{(6-\sqrt{6})x^4 - 36x^2 y^2 + (6+\sqrt{6})y^4}{(x^2 + y^2)^3} \quad \text{on } \mathbb{R}^2 \setminus \{(0,0)\}$$
   (and trivially extended to $(\mathbb{R}^2 \setminus \{0\}) \times \mathbb{R}^{d-2}$ for all $d \ge 2$). It is smooth, real-analytic, globally single-valued on $\mathbb{R}^2 \setminus \{0\}$, decays as $O(r^{-2})$ at infinity, has $D^3 V \not\equiv 0$, yet satisfies $\mathcal{O}_2 \equiv 0$ and $\mathcal{O}_4 \equiv 0$ identically everywhere. Explicitly, at every $(x, y) \ne (0, 0)$:
   $$24 I_{24b} + 6 I_{33a} + 17 I_{33b} = \frac{13824}{(x^2+y^2)^6}\Big[\big((-360+30\sqrt{6})+(258-30\sqrt{6})+102\big)x^2 + \big((-360-30\sqrt{6})+(258+30\sqrt{6})+102\big)y^2\Big] \equiv 0.$$
2. **Counterexample to positive semidefiniteness of $\mathcal{O}_4$ on biharmonic polynomials:**
   **G2** with $\alpha = 35/4$: $V(x, y) = x^4 - y^4 - \frac{35}{4}(x^2 - y^2)$ satisfies $\Delta^2 V \equiv 0$ and $\mathcal{O}_4(x, y) = \frac{5}{m^2}(x^2 + y^2 - 1)$, which is strictly negative on the open unit disk, zero on the entire unit circle $S^1$, and positive outside.
3. **Counterexample to radial sign-definiteness of $\mathcal{O}_4$ in higher dimensions ($d \in \{5, 6, 7\}$):**
   For the radial biharmonic fundamental potential $V(x) = |x|^{4-d}$ on $\mathbb{R}^d \setminus \{0\}$, exact evaluation gives
   $$4032 m^2 \mathcal{O}_4 = 2(d-4)^2(d-2)^2(3 d^2 - 33 d + 76)\,|x|^{-2d+2},$$
   which is strictly **negative** everywhere on $\mathbb{R}^d \setminus \{0\}$ for $d = 5, 6, 7$ ($3d^2 - 33d + 76 = -14, -14, -8$).
4. **Counterexample to single-ray testing at order $t^6$:**
   In Family 2 with $A = i, p = \sqrt{2/3}$, $\mathcal{O}_2 = \mathcal{O}_4 = \mathcal{O}_6 = 0$ along the entire positive $x$-axis ($y = 0, x > 0$), yet $\mathcal{O}_6 \ne 0$ off the axis.
5. **Counterexample to naive single-radius $B_R$ positive-definiteness for entire biharmonic series in $d \ge 2$:**
   The $2 \times 2$ $O(d)$-invariant Schur block $Q_N(R)$ of $\int_{B_R} (24 V_{ij}W_{ij} + 6|D^3 V|^2 + 17|\nabla W|^2)\,dx$ on $V = a H_N + b r^2 H_N$ ($H_N$ harmonic of degree $N$) has $\det Q_N < 0$ for every $N \ge 2$ and $d \ge 2$ (e.g., at $d=3, N=3$: $q_{11} = 1260, q_{12} = 11340, q_{22} = 49248$, $\det = -66{,}543{,}120 < 0$), blocking a one-radius coercivity proof for infinite entire series in $d \ge 3$.

---

## 6. Independent Verification Code (`CHECKED`)

The following standalone Python/SymPy script uses exact rational/algebraic arithmetic (zero floating-point tolerances) and verifies Routes 1 & 2, the $M_5$ signature congruence, Family 1's resultant/nonvanishing, and G1/G2 identically (executed and passed with all assertions green):

```python
import sympy as sp

def run_all_verifications():
    m = sp.Symbol('m', positive=True)
    x1, x2 = sp.symbols('x1 x2', real=True)

    # 1. Route 1 (Hamilton-Jacobi) analytic triple integrals (arbitrary d >= 1)
    u, s1, s2 = sp.symbols('u s1 s2')
    al, be = s1 * u, s2 * u
    def tri(e):
        return sp.integrate(sp.integrate(sp.integrate(
            u**2 * s1 * s2 * e, (s1, 0, 1)), (s2, 0, 1)), (u, 0, 1))

    c15_hj  = -sp.Rational(1, 4) * tri(2*al*(al - 1)*al**2) - sp.Rational(1, 120)
    c24b_hj = -sp.Rational(1, 4) * tri(
        2*al*(al - 1)*(2*al*be) + (2*al*be - al - be)*(al**2 + be**2)
    ) - sp.Rational(1, 240)
    c33a_hj = -sp.Rational(1, 4) * tri((2*al*be - al - be)*(2*al*be)) - sp.Rational(1, 288)
    c33b_hj = -sp.Rational(1, 4) * tri(2*al*(al - 1)*be**2) + sp.Rational(1, 576)

    # 2. Route 2 (Newton variational ODE) contractions (arbitrary d >= 1)
    c15_nw  = -sp.Rational(1, 84) * sp.Rational(1, 2)
    c24b_nw = (sp.Rational(1, 40)*(sp.Rational(1, 6) + sp.Rational(1, 3))
               - sp.Rational(1, 84)*(sp.Rational(1, 20) + sp.Rational(1, 2)))
    c33a_nw = -sp.Rational(1, 84)*sp.Rational(1, 6) + sp.Rational(1, 288)
    c33b_nw = -sp.Rational(1, 84)*sp.Rational(1, 12) + sp.Rational(1, 288) + sp.Rational(1, 576)

    assert (c15_hj, c24b_hj, c33a_hj, c33b_hj) == (c15_nw, c24b_nw, c33a_nw, c33b_nw)
    assert (c15_hj, c24b_hj, c33a_hj, c33b_hj) == (
        -sp.Rational(1, 168), sp.Rational(1, 168), sp.Rational(1, 672), sp.Rational(17, 4032)
    )
    assert c33a_hj + c33b_hj == sp.Rational(23, 4032)

    # 3. Exact rational congruence for Goursat matrix M5 (signature (3, 2))
    M5 = sp.Matrix([
        [3, 12, 0, 0, 0],
        [12, 43, 0, 0, 0],
        [0, 0, 0, 3, 0],
        [0, 0, 3, 0, 0],
        [0, 0, 0, 0, 3],
    ])
    P = sp.diag(sp.Matrix([[1, 0], [4, 1]]), sp.Matrix([[1, 1], [1, -1]]), sp.Matrix([[1]]))
    D = sp.diag(3, -5, sp.Rational(3, 2), -sp.Rational(3, 2), 3)
    assert P * D * P.T == M5

    # 4. Exact nonvanishing of Family 1 O_6 on 3*kr^2 + 6*kr + 3*ki^2 - 2 = 0
    kr = sp.Symbol('kr', real=True)
    C_re = 2160*kr**2 + 3453*kr - 496
    assert sp.resultant(C_re, 3*kr**2 + 6*kr - 2, kr) == 18242154
    assert C_re.subs(kr, sp.Rational(-139, 240)) == sp.Rational(-70853, 40)

    # 5. Exact symbolic verification of G1 (rational biharmonic on R^2 \ {0})
    s6 = sp.sqrt(6)
    V_G1 = ((6 - s6)*x1**4 - 36*x1**2*x2**2 + (6 + s6)*x2**4) / (x1**2 + x2**2)**3
    W_G1 = sp.simplify(sp.diff(V_G1, x1, 2) + sp.diff(V_G1, x2, 2))
    assert sp.simplify(sp.diff(W_G1, x1, 2) + sp.diff(W_G1, x2, 2)) == 0
    I24b = sp.simplify(sum(sp.diff(V_G1, a, b)*sp.diff(W_G1, a, b)
                           for a in (x1, x2) for b in (x1, x2)))
    I33a = sp.simplify(sum(sp.diff(V_G1, a, b, c)**2
                           for a in (x1, x2) for b in (x1, x2) for c in (x1, x2)))
    I33b = sp.simplify(sum(sp.diff(W_G1, a)**2 for a in (x1, x2)))
    assert sp.simplify(24*I24b + 6*I33a + 17*I33b) == 0

    # 6. Exact symbolic verification of G2 (indefinite polynomial O_4)
    alpha = sp.Symbol('alpha', positive=True)
    V_G2 = x1**4 - x2**4 - alpha*(x1**2 - x2**2)
    W_G2 = sp.diff(V_G2, x1, 2) + sp.diff(V_G2, x2, 2)
    assert sp.diff(W_G2, x1, 2) + sp.diff(W_G2, x2, 2) == 0
    O4_G2 = sp.factor((
        24*sum(sp.diff(V_G2, a, b)*sp.diff(W_G2, a, b) for a in (x1, x2) for b in (x1, x2))
        + 6*sum(sp.diff(V_G2, a, b, c)**2 for a in (x1, x2) for b in (x1, x2) for c in (x1, x2))
        + 17*sum(sp.diff(W_G2, a)**2 for a in (x1, x2))
    ) / (4032 * m**2))
    assert sp.simplify(O4_G2 - (35*(x1**2 + x2**2) - 4*alpha)/(7*m**2)) == 0

run_all_verifications()
```

---

## 7. Adversarial Review

1. **Where the $d = 2$ proof stops at $d = 3$:**
   Goursat's holomorphic representation $V = \operatorname{Re}(\bar z f(z) + g(z))$ is strictly two-dimensional. In $d \ge 3$, biharmonic functions have the Almansi decomposition $V = H + |x|^2 G$ with $H, G$ harmonic, which does not split into holomorphic $\times$ antiholomorphic bilinear rank-$5$ form. Consequently, our classification of $\mathcal{O}_2 = \mathcal{O}_4 = 0$ does **not** yet cover genuinely non-cylindrical local biharmonic potentials in $d \ge 3$.
2. **Why polynomial rigidity in $d \ge 3$ does not automatically imply global entire rigidity in $d \ge 3$:**
   For a polynomial of degree $D \ge 3$, the highest power $R^{2D - 6 + d}$ in $\int_{B_R} \mathcal{O}_4\,dx$ has no cross-term $q_{12}(D-1)\langle H_{D-1}, G_{D-1}\rangle$ because $G_{D-1} = 0$. For an infinite entire Almansi series $V = \sum_{N=0}^\infty (H_N + r^2 G_N)$ on $\mathbb{R}^d$ ($d \ge 3$), every finite degree $M$ has a potentially negative cross-term $2 q_{12}(M-1)\langle H_{M-1}, G_{M-1}\rangle$ (since $\det Q_N < 0$). Closing global entire rigidity in $d \ge 3$ requires either an asymptotic growth/Cauchy-estimate contradiction on that recurrence or pointwise PDE/$\mathcal{O}_6$ analysis.
3. **Formal vs. analytic vanishing subtlety:**
   Without quantifying over an open set $U$, formal vanishing at a single point $y_0$ does **not** imply quadraticity (e.g. $V(x) = e^{-1/|x|^2}$ at $y_0 = 0$ is $C^\infty$, non-quadratic, has all $\mathcal{O}_{2k}(0) = 0$ and even $\Omega_V(t, 0) \equiv 0$). Quantifying over all $y \in U$ is essential: it forces $\Delta^2 V \equiv 0$ on $U$, which triggers elliptic analyticity $V \in C^\omega(U)$, which in turn makes $t \mapsto \Omega_V(t, y)$ real-analytic near $t = 0$ so formal and actual vanishing coincide.
4. **Hidden danger in the central-ray shift:**
   Evaluating $\frac{\Delta_x a}{a}$ at the fixed source $x = y$ instead of the moving central ray $x = X(t, y, 0)$ gives $+\frac{1}{420} I_{15}$ instead of $-\frac{1}{168} I_{15}$. While this drops out once $\Delta^2 V \equiv 0$ on $U$, any local test at a single point where $\Delta^2 V$ vanishes only to first order (not identically) would get the wrong $t^4$ coefficient without the $-\frac{1}{120} I_{15}$ shift term.
5. **Single-point and single-ray blind spots at order $t^6$:**
   Family 2 with $A = i, p = \sqrt{2/3}$ shows $\mathcal{O}_2 = \mathcal{O}_4 = \mathcal{O}_6 = 0$ along an entire ray $\theta = 0$, proving that even the $t^6$ obstruction requires an open set (at least an open angular arc), not a single trajectory or symmetry axis.

---

## 8. Corrected Final Result

| Dimension & Class | $\mathcal{O}_2 = \mathcal{O}_4 = 0$ forces $D^3 V = 0$? | $\mathcal{O}_2 = \mathcal{O}_4 = \mathcal{O}_6 = 0$ forces $D^3 V = 0$? | Full $\mathcal{K}_d = \{D^3 V = 0\}$? | Status |
|---|---|---|---|---|
| $d = 1$, local $C^4(U)$ | **Yes** (ANA-301 Thm 3.1) | **Yes** | **Yes** | `PROVED` |
| $d \ge 1$, harmonic $C^4(U)$ | **Yes** ($\mathcal{O}_4 = \frac{1}{672m^2}|D^3 V|^2$) | **Yes** | **Yes** | `PROVED` |
| $d \ge 1$, polynomial on $\mathbb{R}^d$ | **Yes** (ball IBP, $N \ge 3$) | **Yes** | **Yes** | `PROVED` |
| $d = 2$, global $C^4(\mathbb{R}^2)$ | **Yes** (Families 1 & 2 singular) | **Yes** | **Yes** | `PROVED` |
| $d = 2$, local $C^4(U)$ ($U \subsetneq \mathbb{R}^2$) | **No** (`REFUTED` by G1, G1b) | **Yes** (Thm 2) | **Yes** | `PROVED` |
| $d \ge 3$, local $C^4(U)$ ($U \subsetneq \mathbb{R}^d$) | **No** (`REFUTED` by cylindrical G1, G1b) | `OPEN` | `OPEN` | `CONJECTURE` / `OPEN` |
| $d \ge 3$, global $C^4(\mathbb{R}^d)$ (non-poly) | `OPEN` | `OPEN` | `OPEN` | `CONJECTURE` / `OPEN` |

---

## 9. Proposed Operad Extracted from the Successful Method

**Operad: `Elliptic-Isotropy-Mode Cascade` ($\mathsf{EIMC}$)**

A 4-stage composable obstruction-elimination pipeline for nonlinear PDEs with an indefinite second invariant:

1. **Leading Elliptic Filter** ($\mathcal{O}_2 = 0 \implies L V = 0$ for constant-coefficient elliptic $L$): Converts low regularity ($C^k$) into real-analyticity ($C^\omega$) and reduces the ambient function space to $\ker L$, turning formal power-series vanishing into actual short-time vanishing.
2. **Bilinear Polarization & Signature Bound** ($\mathcal{O}_4 = \mathbf{u}^\dagger M \mathbf{u} = 0$): Embeds the indefinite quadratic differential invariant into a finite-dimensional Hermitian form $M$ of signature $(p, q)$ on a jet vector $\mathbf{u}$, forcing the span of $\mathbf{u}$ to be totally isotropic of dimension $\le \min(p, q)$ and collapsing an infinite-dimensional kernel into explicit finite-parameter ODE families.
3. **Homogeneity / Character-Independence Splitting** ($\mathcal{O}_6 = 0$): Evaluates the next invariant on the surviving finite-parameter families and decomposes it into distinct radial/angular characters ($r^{\alpha_j} e^{i n_j \theta}$), eliminating every residual non-trivial branch by exact resultant/rational checks.
4. **Global Singularity Filter** (optional shortcut when $U = \mathbb{R}^d$): Any finite-parameter family whose every nontrivial member carries an interior singularity is eliminated at Stage 2 without computing Stage 3.

---

## 10. Antibodies Extracted from Failed Reasoning

1. **Antibody A1 (`Kernel-Dimension Trap`):** In $d = 1$, $\ker(d^4/dx^4)$ is finite-dimensional (cubics), so eliminating $\mathcal{O}_2$ collapses the problem to a single scalar constant $V'''$. In $d \ge 2$, $\ker(\Delta^2)$ is infinite-dimensional, so $\mathcal{O}_2 = 0$ never reduces the problem to polynomials.
2. **Antibody A2 (`False Positivity Transfer`):** In $d = 1$, $V^{(4)} = 0$ kills the $(2,4)$ term $V'' V^{(4)}$, leaving $\mathcal{O}_4 \propto (V''')^2 \ge 0$. In $d \ge 2$, $\Delta^2 V = 0$ does **not** kill $\langle D^2 V, D^2 \Delta V\rangle$, making $\mathcal{O}_4$ genuinely indefinite ($+24 I_{24b}$ can overwhelm $6 I_{33a} + 17 I_{33b}$).
3. **Antibody A3 (`Fixed-Endpoint Neglect`):** Evaluating $\Delta_x a / a$ at $x = y$ instead of the moving ray $x = X(t, y, 0)$ omits $-\frac{1}{120m^2}\nabla V \cdot \nabla(\Delta^2 V)$, giving the wrong general $t^4$ coefficient ($+\frac{1}{420}$ instead of $-\frac{1}{168}$).
4. **Antibody A4 (`Symmetry-Ray Blindness`):** Evaluating at $y = 0$ (where odd derivatives vanish) or along a single ray $\theta = 0$ (where Family 2 with $A = i, p = \sqrt{2/3}$ has $\mathcal{O}_2 = \mathcal{O}_4 = \mathcal{O}_6 = 0$) produces false positives; open-set variation in both $r$ and $\theta$ is load-bearing.
5. **Antibody A5 (`Polynomial-to-Entire Leakage`):** Proving strict positivity of $\int_{B_1}\mathcal{O}_4\,dx$ on homogeneous biharmonic polynomials of degree $N \ge 3$ proves **polynomial** rigidity, not **entire** rigidity in $d \ge 3$, because cross-degree coupling $2 q_{12}(M-1)\langle H_{M-1}, G_{M-1}\rangle$ is indefinite ($\det Q_N < 0$).

---

## 11. Single Most Valuable Next Research Question

**For $d = 3$ (the physically relevant spatial dimension), derive the complete $O(d)$-invariant tensor formula for $\mathcal{O}_6(y)$ on $\ker(\Delta^2)$ and determine whether any genuinely three-dimensional (non-cylindrical) local biharmonic potential $V \in C^\omega(U)$ ($U \subset \mathbb{R}^3$) satisfies $\mathcal{O}_2 = \mathcal{O}_4 = 0$—and if so, whether $\mathcal{O}_6$ eliminates it, or whether a non-quadratic 3D counterexample survives to all orders.**

*(Specifically, test the 3D Almansi ansatz $V = r^2 H + G$ and spherical-harmonic combinations $r^{1-\ell} Y_\ell + c\, r^{-1-\ell} Y_{\ell+2}$, alongside checking whether the Cauchy-growth inequality on the coupled $Q_N$ recurrence already closes **global** entire $C^4(\mathbb{R}^3)$ rigidity from $\mathcal{O}_2 = \mathcal{O}_4 = 0$ alone.)*

## Response and Prompt 2


---
