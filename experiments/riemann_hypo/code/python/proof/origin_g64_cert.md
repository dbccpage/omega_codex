# Origin-mode \(G_{64}\) numerical margin (conditional majorants)ificate (QA-23)

**AuthorityEffect:** None  
**Cycle:** 033  
**Status:** EXPERIMENTAL (`ORIGIN_G64_REPLAY_OK_CONDITIONAL_M4`; finite \(N=64\) only — **not RH**)

## 1. Setup

Recipe A origin mode (Cycle 30): \(N=64\), \(M=3\),

\[
\dim=5,\quad
h=\tfrac12\log 64/(3+4)\approx 0.29706,\quad
c_\star=\tfrac{3\cdot 5-1}{2}=7,
\quad
\max|\psi(0)|=\tfrac23.
\]

Exact poles+\(F\) (lobe-aware), Simpson \(W_\infty\), declared
\(M_4=1.25\max|f^{(4)}|\approx 1.715\times 10^{3}\), \(T_0=200\ge t_\ast\).

## 2. Spectrum + budget

| \(n_t\) | \(\lambda_{\min}\) | \(\varepsilon\) | lower | cert? |
|---------|-------------------|-----------------|-------|-------|
| \(10^{5}\) | \(2.121\times 10^{-8}\) | \(6.90\times 10^{-8}\) | \(-4.78\times 10^{-8}\) | no |
| \(\mathbf{5\cdot 10^{5}}\) | \(2.121\times 10^{-8}\) | \(1.21\times 10^{-9}\) | \(\mathbf{2.000\times 10^{-8}}\) | **yes** |

\[
n_t^\star\approx 1.635\times 10^{5}
\quad(\varepsilon\le\lambda_{\min}/2).
\]

Eigenvalues (\(n_t=5\cdot 10^5\)):
\[
\approx
(2.12\times 10^{-8},\;
1.65\times 10^{-7},\;
3.84\times 10^{-7},\;
4.26\times 10^{-6},\;
1.17\times 10^{-3}).
\]

**Verdict:** `ORIGIN_G64_REPLAY_OK_CONDITIONAL_M4`

## 3. Origin ladder (complete through 64)

| model | \(\dim\) | \(\lambda_{\min}\) | \(n_t^\star\) | cert at \(5\cdot 10^5\) |
|-------|----------|--------------------|--------------|-------------------------|
| origin \(G_5\) (C30) | 4 | \(\sim 2.70\times 10^{-6}\) | \(\sim 2.8\cdot 10^{4}\) | yes |
| origin \(G_{16}\) (C31) | 5 | \(\sim 7.29\times 10^{-8}\) | \(\sim 1.0\cdot 10^{5}\) | yes |
| origin \(G_{32}\) (C32) | 5 | \(\sim 1.48\times 10^{-7}\) | \(\sim 8.8\cdot 10^{4}\) | yes |
| origin \(G_{64}\) (C33) | 5 | \(\sim 2.12\times 10^{-8}\) | \(\sim 1.6\cdot 10^{5}\) | yes |
| margin \(G_{64}\) (C26) | 4 | \(\sim 2.83\times 10^{-8}\) | \(\sim 1.5\cdot 10^{5}\) | yes |

Origin residual floor softens \(\sim 25\%\) vs margin at \(N=64\), still practical.

## 4. Fence

Finite \(N=64\) origin-mode PSD is **not** RH. Origin ladder parity with margin
C26 is experimental only; continuum bridge needs SL-03 / B1a-∀.
