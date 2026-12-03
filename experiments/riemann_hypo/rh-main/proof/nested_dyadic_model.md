# Nested dyadic even cubic model (QA-24)

**AuthorityEffect:** None  
**Cycle:** 037  
**Status:** EXPERIMENTAL design test — verdict **`NESTED_DYADIC_FAIL`** for the
even-lobe generator flag; abstract even-subspace nesting still CLASSICAL

**Grammar change (allopoiesis, declared):** `NestedDyadicEvenBasis` is **not** Recipe A
(\(h=L/(M+4)\)). It is a separate finite model introduced to attack KR-B1a (C36).

**Fence:** Float Gram PSD ≠ numerical margin (conditional majorants) ≠ B1a-∀M ≠ RH.

---

## 1. Design (even-lobe dyadic)

On \([-L,L]\) with \(L=L_g=\tfrac12\log N\), level \(j\ge 0\):

\[
h_j
=
\frac{L}{2^{j+2}},
\qquad
c_k
=
k\,h_j
\quad(k=0,1,\ldots,K_j),
\qquad
K_j=2^{j+2}-2.
\]

Generators (same lobe law as origin Recipe A):

\[
\psi_{j,0}(x)=B_3(x/h_j),
\qquad
\psi_{j,k}(x)=B_3\bigl((|x|-c_k)/h_j\bigr)\ (k\ge 1).
\]

\[
V_j^{\mathrm{lobe}}
:=
\operatorname{span}\{\psi_{j,0},\ldots,\psi_{j,K_j}\}
\subset
\mathcal{G}_N,
\qquad
\dim V_j^{\mathrm{lobe}}=2^{j+2}-1.
\]

**Intended claim:** \(V_j^{\mathrm{lobe}}\subset V_{j+1}^{\mathrm{lobe}}\).

---

## 2. Why full cubic splines nest (classical)

Let \(S_h\) be the space of cubic splines with knots in \(h\mathbb{Z}\), compactly
supported in \((-L,L)\) (or zero-extended with \(2h\) margin). Cardinal refinement
(two-scale relation for \(B_3\))

\[
B_3(x)
=
\sum_{k=-2}^{2}
\frac{1}{8}\binom{4}{k+2}
B_3(2x-k)
\]

gives \(S_h\subset S_{h/2}\).  
Even subspace: if \(f\in S_h\) and \(f(-x)=f(x)\), then \(f\in S_{h/2}\) automatically, so

\[
S_h^{\mathrm{even}}
\subset
S_{h/2}^{\mathrm{even}}.
\]

This abstract nesting is **CLASSICAL** and is the right target for strategy A1 (C36).

---

## 3. Even-lobe flag is **not** that even subspace

**EXP-C037** (numerical least-squares inclusion on a \(4001\)-point grid):

| inclusion | \(\max_k\|\psi_{j,k}-P_{V_{j+1}}\psi_{j,k}\|/\|\psi_{j,k}\|\) | nested? |
|-----------|--------------------------------------------------------------|---------|
| \(V_0\to V_1\) | \(1.930\times 10^{-2}\) | **no** |
| \(V_1\to V_2\) | \(1.930\times 10^{-2}\) | **no** |

**Verdict:** `NESTED_DYADIC_FAIL`  
**Reason:** even-lobe model not nested (inclusion residual \(\sim 1.9\%\)).

**Interpretation.** The map \(c\mapsto B_3((|x|-c)/h)\) produces a convenient
*generating set* for Recipe A, but its span at mesh \(h\) is **not** invariant under
the cardinal two-scale operator into the same generating set at mesh \(h/2\).
In particular, centers \(\{0,h,2h,\ldots\}\) with the absolute-value lobe law do not
reproduce the full even cubic spline space, and coarse lobe generators are not
fine-lobe combinations at the \(10^{-8}\) level (residuals stable \(\sim 2\%\), not noise).

Pullback identity \(G_{\mathrm{coarse}}\approx I^\top G_{\mathrm{fine}} I\) fails at relative
errors \(\sim 7\text{–}22\%\), consistent with broken nesting.

---

## 4. Float Grams at \(N=5\) (still useful as residual-floor probe)

Exact poles+\(F\), Simpson \(W_\infty\), \(T_0=200\), \(n_t=10^5\) (float, not a priori):

| \(j\) | \(\dim\) | \(h\) | \(\lambda_{\min}\) | \(\kappa\) | float PSD? |
|------:|---------:|------:|-------------------:|-----------:|:-----------|
| 0 | 3 | \(L/4\) | \(4.85\times 10^{-7}\) | \(6.8\times 10^{4}\) | yes |
| 1 | 7 | \(L/8\) | \(1.21\times 10^{-9}\) | \(1.1\times 10^{8}\) | yes |
| 2 | 15 | \(L/16\) | \(5.64\times 10^{-12}\) | \(2.5\times 10^{10}\) | yes |

Same pathology as EXP-C036: \(\lambda_{\min}\) collapses and \(\kappa\) explodes as the
model is refined — independent of nesting success. No finite obstruction candidate
(all \(\lambda_{\min}>0\) at this budget; \(j=2\) is deep into residual-floor risk).

---

## 5. Consequences for B1a / KR-B1a

1. **Even-lobe dyadic does not repair G1 (nesting).** KR-B1a still applies to this
   design: cannot reduce B1a-∀ levels to a single fine certificate by restriction.
2. **Abstract A1 remains open:** implement \(S_h^{\mathrm{even}}\) with a true nested
   basis (e.g. full cardinal B-splines on \(\pm kh\) with even coefficient constraint,
   or quasi-interpolant projection onto even cubics), then re-run inclusion.
3. **Spectral-gap hope weakens further:** even without nesting, refinement drives
   \(\lambda_{\min}\) toward \(0\) at \(N=5\) (C36–C37). A uniform \(\eta_5>0\) lower bound
   for all refined models is **empirically implausible** at float level; any B1a-∀
   proof must tolerate \(\lambda_{\min}\to 0\) or work in a different topology / with
   continuum identification (strategy A3).

---

## 6. Claims

| ID | Claim | Status |
|----|-------|--------|
| ND-design | Even-lobe dyadic \(V_j^{\mathrm{lobe}}\) with \(h_j=L/2^{j+2}\) | DEFINED (allopoiesis) |
| ND-nest-lobe | \(V_j^{\mathrm{lobe}}\subset V_{j+1}^{\mathrm{lobe}}\) | **FALSE** (EXP-C037) |
| ND-nest-even-S | \(S_h^{\mathrm{even}}\subset S_{h/2}^{\mathrm{even}}\) | CLASSICAL (abstract) |
| ND-G5-float | Float PSD at \(j=0,1,2\) for \(N=5\) | EXPERIMENTAL |
| ND-lmin-decay | \(\lambda_{\min}\) collapses under dyadic refinement | EXPERIMENTAL |
| CLAIM-RH | RH | OPEN |

---

## 7. Next attack

**QA-25 / true even cubic spline space:** implement basis for \(S_h^{\mathrm{even}}\)
(full even restriction of cardinal cubics on \([-L,L]\)), prove nesting by construction,
re-check inclusion residual \(<10^{-10}\), assemble \(N=5\) Grams at two levels.
If nesting holds but \(\lambda_{\min}\) still \(\to 0\), pivot hard to A3 (analytic \(W_N\))
or residual-floor theory — not further generator cosmetics.
