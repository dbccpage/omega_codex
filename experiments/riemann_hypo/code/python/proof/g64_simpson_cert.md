# Simpson numerical margin (conditional majorants)ificate for Recipe A \(G_{64}\) (QA-19)

**AuthorityEffect:** None  
**Cycle:** 026  
**Status:** EXPERIMENTAL (declared \(M_4\); finite \(N=64\) only — **not RH**)

## 1. Stack

C23–C25 stack: exact poles+\(F\), composite Simpson \(W_\infty\), declared
\(M_4=1.25\max|f^{(4)}|\), \(c_\star=\frac{3d-1}{2}\).

Geometry: \(N=64\), \(M=3\), \(d=4\), \(h\approx 0.2971\), \(t_\ast\approx 6.73\),
\(T_0=200\), \(c_\star=5.5\).

## 2. Majorant

\[
M_4^{\mathrm{decl}}\approx 2.144\times 10^{3},
\quad
M_2^{\mathrm{decl}}\approx 72.7,
\quad
R_{200}\approx 1.58\times 10^{-10}.
\]

## 3. Assembly vs C14/C15 residual floor

C14 trap float \(\lambda_{\min}\sim -6\times 10^{-7}\); C15 ultra
\(\sim -1.3\times 10^{-7}\) (residual-floor diagnostics, not obstructions).

**Exact poles+\(F\)+Simpson** at \(n_t=5\cdot 10^5\):

\[
\lambda_{\min}\approx +2.828\times 10^{-8}>0
\quad(\Delta\text{ vs C15 }\approx +1.58\times 10^{-7}).
\]

| \(n_t\) | \(\lambda_{\min}\) | \(\varepsilon\) | lower | cert? |
|---------|-------------------|-----------------|-------|-------|
| \(10^{5}\) | \(2.828\times 10^{-8}\) | \(6.76\times 10^{-8}\) | \(-3.93\times 10^{-8}\) | no |
| \(\mathbf{5\cdot 10^{5}}\) | \(2.828\times 10^{-8}\) | \(9.73\times 10^{-10}\) | \(\mathbf{2.730\times 10^{-8}}\) | **yes** |

\[
n_t^\star\approx 1.498\times 10^{5}
\quad(\varepsilon\le\lambda_{\min}/2).
\]

Eigenvalues (\(n_t=5\cdot 10^5\)):
\[
\approx
(2.828\times 10^{-8},\;
3.020\times 10^{-7},\;
1.499\times 10^{-6},\;
1.031\times 10^{-3}).
\]

**Verdict:** `SIMPSON_REPLAY_WITH_SAMPLED_M4_G64`

\[
\lambda_{\min}(G_{64}^{M=3})
\in
\bigl[2.730\times 10^{-8},\; 2.925\times 10^{-8}\bigr]
\]
under declared \(M_4\), \(c_\star\), Simpson+\(R_8\).

## 4. Ladder

| Gram | \(\lambda_{\min}\) | \(n_t^\star\) | cert at \(5\cdot 10^5\) |
|------|-------------------|--------------|-------------------------|
| \(G_{16}\) | \(\sim 1.88\times 10^{-7}\) | \(\sim 8.3\times 10^{4}\) | yes |
| \(G_{32}\) | \(\sim 1.50\times 10^{-7}\) | \(\sim 8.6\times 10^{4}\) | yes |
| \(G_{64}\) | \(\sim 2.83\times 10^{-8}\) | \(\sim 1.50\times 10^{5}\) | yes |

Residual floor drops with \(N\); Simpson keeps cert practical (\(n_t^\star\ll 2\cdot 10^6\)).

## 5. Fence

Finite \(N=64\) PSD is **not** RH. C14/C15 negatives **cleared** as incomplete
(assembly/trap) residual, not continuum counterexamples. \(M_4\) declared FD envelope.
