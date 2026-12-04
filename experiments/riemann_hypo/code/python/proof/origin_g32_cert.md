# Origin-mode \(G_{32}\) numerical margin (conditional majorants)ificate (QA-22)

**AuthorityEffect:** None  
**Cycle:** 032  
**Status:** EXPERIMENTAL (`ORIGIN_G32_REPLAY_OK_CONDITIONAL_M4`; finite \(N=32\) only — **not RH**)

## 1. Setup

Recipe A origin mode (Cycle 30): \(N=32\), \(M=3\),

\[
\dim=5,\quad
h=\tfrac12\log 32/(3+4)\approx 0.24755,\quad
c_\star=\tfrac{3\cdot 5-1}{2}=7,
\quad
\max|\psi(0)|=\tfrac23.
\]

Exact poles+\(F\) (lobe-aware), Simpson \(W_\infty\), declared
\(M_4=1.25\max|f^{(4)}|\approx 1.056\times 10^{3}\), \(T_0=200\ge t_\ast\).

## 2. Spectrum + budget

| \(n_t\) | \(\lambda_{\min}\) | \(\varepsilon\) | lower | cert? |
|---------|-------------------|-----------------|-------|-------|
| \(10^{5}\) | \(1.479\times 10^{-7}\) | \(4.51\times 10^{-8}\) | \(1.03\times 10^{-7}\) | **yes** |
| \(\mathbf{5\cdot 10^{5}}\) | \(1.479\times 10^{-7}\) | \(3.36\times 10^{-9}\) | \(\mathbf{1.446\times 10^{-7}}\) | **yes** |

\[
n_t^\star\approx 8.771\times 10^{4}
\quad(\varepsilon\le\lambda_{\min}/2).
\]

Eigenvalues (\(n_t=5\cdot 10^5\)):
\[
\approx
(1.48\times 10^{-7},\;
1.73\times 10^{-6},\;
2.12\times 10^{-6},\;
6.76\times 10^{-6},\;
5.48\times 10^{-3}).
\]

**Verdict:** `ORIGIN_G32_REPLAY_OK_CONDITIONAL_M4`

## 3. Comparison

| model | \(\dim\) | \(\lambda_{\min}\) | cert at \(5\cdot 10^5\) |
|-------|----------|--------------------|-------------------------|
| margin \(G_{32}\) (C25) | 4 | \(\sim 1.50\times 10^{-7}\) | yes |
| origin \(G_{32}\) (C32) | 5 | \(\sim 1.48\times 10^{-7}\) | yes |
| origin \(G_{16}\) (C31) | 5 | \(\sim 7.29\times 10^{-8}\) | yes |
| origin \(G_5\) (C30) | 4 | \(\sim 2.70\times 10^{-6}\) | yes |

Origin \(G_{32}\) nearly matches margin residual floor (unlike origin \(G_{16}\), which was
\(\sim 2.6\times\) softer than margin). Ladder parity with C25 restored under origin mode.

## 4. Fence

Finite \(N=32\) origin-mode PSD is **not** RH. \(M_4\) declared FD envelope.
