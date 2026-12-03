# True even cardinal cubic space \(S_h^{\mathrm{even}}\) (QA-25)

**AuthorityEffect:** None  
**Cycle:** 038  
**Status:** EXPERIMENTAL + PROOF_CANDIDATE nesting — verdict **`EVEN_SPLINE_NESTED_OK`**

**Grammar change (allopoiesis, declared):** `EvenCardinalCubicBasis` replaces
absolute-value lobe generators (C37 fail) by two-lobe even cardinal combinations.

**Fence:** Nested float PSD ≠ a priori B1a-∀ ≠ RH.

---

## 1. Definition

Let \(L=L_g>0\), \(h=L/2^{j+2}\), \(K=L/h-2=2^{j+2}-2\).  
One-sided cardinal lobes \(\varphi_m(x)=B_3((x-mh)/h)\), \(m\in\mathbb{Z}\).

Even basis of the truncated window (support in \([-L,L]\)):

\[
e_0=\varphi_0,
\qquad
e_m=\varphi_m+\varphi_{-m}\quad(m=1,\ldots,K).
\]

\[
S_h^{\mathrm{even}}
:=
\operatorname{span}\{e_0,\ldots,e_K\}
\subset
\mathcal{G}_N.
\]

**Difference from C37:** Recipe A / `NestedDyadicEvenBasis` used
\(B_3((|x|-c)/h)\). For \(0<c<2h\) that is **not** \(\varphi_c+\varphi_{-c}\)
(e.g. at \(0\): two-lobe \(e_1(0)=\tfrac13\), abs-lobe \(=\tfrac16\)).

FT of \(e_m\) matches playpen `exact_poles` / two-lobe \(\cosh\) formula, so Gram
assembly reuses the existing exact poles+\(F\) path with centers \(\{0,h,\ldots,Kh\}\).

---

## 2. Nesting (PROOF_CANDIDATE / classical)

**Theorem.** \(S_h^{\mathrm{even}}\subset S_{h/2}^{\mathrm{even}}\).

*Proof.* Cardinal refinement
\(B_3(x)=\sum_{k=-2}^{2}a_k B_3(2x-k)\) with \(a_k=\binom{4}{k+2}/8\) yields
\(\varphi_m^{h}=\sum_k a_k\varphi_{2m+k}^{h/2}\).  
Even combinations:

- \(e_0^{h}=a_0 e_0^{h/2}+a_1 e_1^{h/2}+a_2 e_2^{h/2}\);
- for \(m\ge 1\):
  \(e_m^{h}=\sum_k a_k\cdot
  \bigl(2e_0^{h/2}\text{ if }2m+k=0,\text{ else }e_{|2m+k|}^{h/2}\bigr)\).

Hence every coarse generator is a fine even combination. Truncation indices
match under \(h\mapsto h/2\) with the margin \(K=L/h-2\). \(\square\)

**Abstract form:** \(S_h\subset S_{h/2}\) (classical) \(\Rightarrow\) even subspaces nest.

---

## 3. EXP-C038 numerical witness (\(N=5\))

| test | result |
|------|--------|
| Analytic inclusion \(j\to j+1\) max rel residual | \(\sim 10^{-16}\) (**nested**) |
| LS inclusion | \(\sim 10^{-15}\) |
| Pullback \(\|I^\top G_{j+1}I - G_j\|_\infty / \|G_j\|\) | \(\sim 10^{-13}\)–\(10^{-14}\) |
| C37 abs-lobe residual (compare) | \(\sim 1.9\times 10^{-2}\) |

Float Grams (\(T_0=200\), \(n_t=10^5\), not a priori):

| \(j\) | \(\dim\) | \(\lambda_{\min}\) | \(\kappa\) | PSD? |
|------:|---------:|-------------------:|----------:|:-----|
| 0 | 3 | \(4.85\times 10^{-7}\) | \(6.8\times 10^{4}\) | yes |
| 1 | 7 | \(1.21\times 10^{-9}\) | \(1.1\times 10^{8}\) | yes |
| 2 | 15 | \(5.64\times 10^{-12}\) | \(2.5\times 10^{10}\) | yes |

**Verdict:** `EVEN_SPLINE_NESTED_OK`

**Note:** \(\lambda_{\min}(j)\) matches C37 to all printed digits because C37's *assembly*
already used two-lobe FT; only the *spatial* abs-lobe nesting test failed. Nesting is
now consistent with the assembled quadratic form (pullback identity holds).

---

## 4. B1a consequences

1. **G1 (nesting) repaired** for this model family: PSD on \(S_{h/2}^{\mathrm{even}}\)
   implies PSD on \(S_h^{\mathrm{even}}\) via \(G_{\mathrm{coarse}}=I^\top G_{\mathrm{fine}} I\).
2. **Raw finite eigenvalues decrease in the historical scan:** \(\lambda_{\min}\) drops by
   \(\sim 10^{5}\) from \(j=0\) to \(j=2\). Restriction reduces B1a on the flag to
   a proof covering every level, **not** a single coarse check. Ordinary
   Gram eigenvalues do not determine an L²-normalized limiting gap.
3. **No limit theorem from three levels:** the previous assertion
   \(\lambda_{\min}\to0\) was not proved by the scan. Exact nesting alone
   transfers fine positivity to coarse levels, not the converse.
4. **Programme recommendation:** **pivot to A3** (analytic positivity of \(W_N\) on
   \(\mathcal{A}_N^{\square}\)) or residual-floor / continuum identification theory.
   This is a research preference, not a proof excluding a uniform
   normalized gap or another analytic all-level argument.

---

## 5. Claims

| ID | Claim | Status |
|----|-------|--------|
| EC-def | Even cardinal two-lobe basis \(S_h^{\mathrm{even}}\) | DEFINED |
| EC-nest | \(S_h^{\mathrm{even}}\subset S_{h/2}^{\mathrm{even}}\) | PROOF_CANDIDATE + EXPERIMENTAL OK |
| EC-G5-float | Float PSD \(j=0,1,2\) at \(N=5\) | EXPERIMENTAL |
| EC-lmin-decay | Decrease of raw finite Gram eigenvalues at the three sampled levels | EXPERIMENTAL; infinite-limit claim withdrawn |
| A3-pivot | Prefer analytic \(W_N\) over more mesh models | RECOMMENDED |
| CLAIM-RH | RH | OPEN |
