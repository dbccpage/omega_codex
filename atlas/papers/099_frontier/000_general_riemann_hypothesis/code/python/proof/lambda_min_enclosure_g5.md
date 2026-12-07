# Residual-budget enclosure of \(\lambda_{\min}(G_5)\) (Recipe A)

**AuthorityEffect:** None  
**Cycle:** 007  
**Status:** PARTIAL certificate (explicit \(\varepsilon\)-budget; not a fully formal proof)

## 1. Object

Recipe A Gram \(G_5\) on even cubic B-spline basis, \(N=5\), \(M=2\) (dim \(d=3\)):

\[
b^\top G_5 b = W_5(F_b),\qquad F_b=g_b*g_b,\quad
\operatorname{supp} g_b\subset\bigl[-\tfrac12\log 5,\tfrac12\log 5\bigr].
\]

Float64 reference (Cycle 5): \(\lambda_{\min}(G_5^{\mathrm{ref}})\approx 1.4703\times 10^{-4}\).

## 2. Perturbation lemma (Weyl)

If \(G_{\mathrm{true}}=G_h+E\) with \(\|E\|_2\le\varepsilon\), then

\[
\bigl|\lambda_{\min}(G_{\mathrm{true}})-\lambda_{\min}(G_h)\bigr|\le\varepsilon,
\]

hence

\[
\lambda_{\min}(G_{\mathrm{true}})\ge\lambda_{\min}(G_h)-\varepsilon.
\]

**Goal:** produce a constructive \(\varepsilon\) and \(\lambda_{\min}(G_h)\) with \(\lambda_{\min}(G_h)-\varepsilon>0\).

## 3. Error sources in \(W_5(F_b)\)

For fixed unit \(b\),

\[
W_5(F_b)=2\hat g(0)\hat g(1)-\mathrm{Arith}(g)+W_\infty(g).
\]

| Source | Symbol | Control |
|--------|--------|---------|
| Spatial trap for \(\hat g(s)\), \(F(\log n)\) | \(\varepsilon_x\) | double grid \(n_g\) vs \(2n_g\); \(C^2\) trap \(O(h^2)\) |
| Archimedean truncation \(T\) | \(\varepsilon_T\) | tail \(\frac1\pi\int_T^\infty\|\Psi\|\,\varphi\) |
| Archimedean \(t\)-trap | \(\varepsilon_t\) | double \(n_t\) |
| Float rounding | \(\varepsilon_{\mathrm{rnd}}\) | mpmath cross-check / \(d\cdot\mathbf{u}\cdot\|G\|\) |

Matrix entries of \(G\) are polarized from \(O(d^2)\) evaluations of \(W_5\); entrywise errors \(\le\delta\) imply

\[
\|E\|_2\le\|E\|_F\le d\cdot\delta.
\]

## 4. Archimedean tail bound

For \(t\ge 7\), \(\Psi(t)=\operatorname{Re}\psi(\frac14+\frac{it}{2})-\log\pi\) satisfies (standard digamma asymptotics)

\[
\bigl|\Psi(t)\bigr|\le\log t+C_0
\quad\text{with safe }C_0=2
\]

(playpen uses numerical check \(\max_{t\in[T,2T]}|\Psi|/\log t\) and takes a multiple).

For \(g\in C^2_c\), two integrations by parts give

\[
|\hat g_{\cos}(t)|\le\frac{2}{t^2}\int |g''(x)|\,dx=: \frac{B_2}{t^2},
\qquad
\varphi(t)\le\frac{B_2^2}{t^4}.
\]

Hence for \(T\ge 7\),

\[
\bigl|R_T\bigr|
=\Bigl|\frac1\pi\int_T^\infty\Psi(t)\varphi(t)\,dt\Bigr|
\le\frac{B_2^2}{\pi}\int_T^\infty\frac{\log t+C_0}{t^4}\,dt
\le\frac{B_2^2}{\pi}\cdot\frac{\log T+C_0+1/3}{3T^3}.
\]

\(B_2\) estimated by discrete second differences of \(g\) on the fine grid (upper envelope \(\times 1.1\)).

## 5. Constructive procedure (code)

`experiments/exp_c007_lambda_min_enclosure_g5.py`:

1. Assemble \(G_h\) at fine \((n_g,n_t,T)\).
2. Assemble \(G_{\mathrm{coarse}}\) at half resolution / half \(T\); set
   \(\delta_{\mathrm{grid}}=\max_{ij}|G_h-G_{\mathrm{coarse}}|_{ij}\).
3. Compute \(\delta_T=\max_{\|b\|_2=1}|R_T(b)|\) via the \(B_2\) bound on a covering of the unit sphere (vertices of polarization set suffice for an upper estimate on the quadratic form; we take \(\delta_T\) from the max of unit-basis and min-eigen directions \(\times d\) safety).
4. \(\delta=\delta_{\mathrm{grid}}+\delta_T+\delta_{\mathrm{rnd}}\), \(\varepsilon=d\delta\).
5. \(\lambda_{\min}(G_h)\) by Jacobi/eigh; report
   \([\lambda_{\min}-\varepsilon,\lambda_{\min}+\varepsilon]\).

## 6. Tight archimedean tail (used in Cycle 7 numbers)

Crude \(B_2=\int|g''|\) from second differences overestimated \(\varphi t^4\) by \(\sim 10^7\).
**Tight control:** on each polarization direction,

\[
C_\varphi:=\max_{t\in[40,T]} \varphi(t)\,t^4
\quad(\text{grid max}\times 1.25\text{ safety}),
\]

\[
|R_T|\le\frac{1.25\,C_\varphi}{\pi}\cdot\frac{\log T+C_0+\tfrac13}{3T^3}.
\]

## 7. Numerical enclosure (Cycle 7)

Fine: \(n_g=2401\), \(n_t=5000\), \(T=400\). Coarse: half resolution / \(T=200\).

| quantity | value |
|----------|-------|
| \(\lambda_{\min}(G_h)\) | \(\approx 1.4708\times 10^{-4}\) |
| \(\delta_{\mathrm{grid}}\) | \(\approx 3.89\times 10^{-7}\) |
| \(\delta_T\) (tight) | \(\approx 4.99\times 10^{-7}\) |
| \(\varepsilon=d\delta\) | \(\approx 2.66\times 10^{-6}\) |
| enclosure | \([1.444\times 10^{-4},\; 1.497\times 10^{-4}]\) |

**Verdict:** \(\lambda_{\min}(G_5)\ge 1.444\times 10^{-4}>0\) under the **entrywise residual budget** (semi-rigorous).  
Code: `experiments/exp_c007_lambda_min_enclosure_g5_result.json`.

## 8. Gap to a full formal certificate

Still missing for a publishable formal proof:

- closed-form \(C_\varphi\) for cubic B-spline combinations (no grid max);
- a priori trapezoid constants replacing fine-vs-coarse \(\delta_{\mathrm{grid}}\);
- Arb/MPFI digamma and \(\log p\) enclosures;
- sphere-wide (not polarization-vertex) tail control if required by a formal polarization lemma.

## 9. Fence

Semi-rigorous \(\lambda_{\min}(G_5)>0\) is only finite \(W_5\) positivity on a 3-dimensional Recipe A subspace — **not** RH.
