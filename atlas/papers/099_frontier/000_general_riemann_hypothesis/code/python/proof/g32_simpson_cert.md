# Simpson numerical margin (conditional majorants)ificate for Recipe A \(G_{32}\) (QA-18)

**AuthorityEffect:** None  
**Cycle:** 025  
**Status:** EXPERIMENTAL (declared \(M_4\); finite \(N=32\) only — **not RH**)

## 1. Stack

Same C23–C24 stack as \(G_{16}\):

- Exact poles (POLE-01), exact \(F\) (F-01)
- Composite Simpson \(W_\infty\) on \([0,T_0]\), \(T_0=200\ge t_\ast\), +(R8) tail
- \(M_4:=1.25\max_{\mathrm{pol}}|f^{(4)}|\) for \(f=\Psi\varphi\)
- Weyl \(c_\star=\frac{3d-1}{2}\)

Geometry: \(N=32\), \(M=3\), \(d=4\), \(h\approx 0.2476\), \(t_\ast\approx 8.08\),
\(c_\star=5.5\).

## 2. Majorant

\[
\max|f^{(4)}|_{\mathrm{samp}}\approx 1.040\times 10^{3},
\quad
M_4^{\mathrm{decl}}\approx 1.300\times 10^{3},
\quad
R_{200}\approx 4.71\times 10^{-10}.
\]

(\(M_2^{\mathrm{decl}}\approx 44.7\).)

## 3. Simpson assembly + certificate

| \(n_t\) | \(\lambda_{\min}\) | \(\varepsilon\) | lower | cert? |
|---------|-------------------|-----------------|-------|-------|
| \(10^{5}\) | \(1.504\times 10^{-7}\) | \(4.30\times 10^{-8}\) | \(1.074\times 10^{-7}\) | **yes** |
| \(\mathbf{5\cdot 10^{5}}\) | \(1.504\times 10^{-7}\) | \(2.65\times 10^{-9}\) | \(\mathbf{1.478\times 10^{-7}}\) | **yes** |

\[
n_t^\star\approx 86394
\quad(\varepsilon\le\lambda_{\min}/2),\qquad
\text{also certifiable at \(n_t\le 2\cdot 10^6\)}.
\]

Eigenvalues (\(n_t=5\cdot 10^5\)):
\[
\approx
(1.504\times 10^{-7},\;
2.122\times 10^{-6},\;
6.762\times 10^{-6},\;
4.251\times 10^{-3}).
\]

**Verdict:** `SIMPSON_REPLAY_WITH_SAMPLED_M4_G32`

\[
\lambda_{\min}(G_{32}^{M=3})
\in
\bigl[1.478\times 10^{-7},\; 1.531\times 10^{-7}\bigr]
\]
under declared \(M_4\), \(c_\star\), Simpson+\(R_8\), float center from Simpson \(G_h\).

No \(M=5\) fallback needed (\(M=3\) already PSD with practical cert).

## 4. Comparison

| Gram | \(\lambda_{\min}\) | \(n_t^\star\) | cert at \(5\cdot 10^5\) |
|------|-------------------|--------------|-------------------------|
| \(G_5\) (trap/Lip) | \(\sim 1.47\times 10^{-4}\) | \(\sim 3\times 10^{5}\) | yes |
| \(G_{16}\) (Simpson) | \(\sim 1.88\times 10^{-7}\) | \(\sim 8.3\times 10^{4}\) | yes |
| \(G_{32}\) (Simpson) | \(\sim 1.50\times 10^{-7}\) | \(\sim 8.6\times 10^{4}\) | yes |

Residual-floor scale persists; Simpson order keeps \(n_t^\star\) practical.

## 5. Fence

Finite \(N=32\) PSD enclosure is **not** RH. \(M_4\) declared from FD+\(1.25\times\).
