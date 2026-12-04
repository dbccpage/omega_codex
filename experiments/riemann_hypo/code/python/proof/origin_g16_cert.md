# Origin-mode \(G_{16}\) numerical margin (conditional majorants)ificate (QA-21)

**AuthorityEffect:** None  
**Cycle:** 031  
**Status:** EXPERIMENTAL (`ORIGIN_G16_REPLAY_OK_CONDITIONAL_M4`; finite \(N=16\) only — **not RH**)

## 1. Setup

Recipe A origin mode (Cycle 30): \(N=16\), \(M=3\),

\[
\dim=5,\quad
h=\tfrac12\log 16/(3+4)\approx 0.19804,\quad
c_\star=\tfrac{3\cdot 5-1}{2}=7,
\quad
\max|\psi(0)|=\tfrac23.
\]

Exact poles+\(F\) (lobe-aware), Simpson \(W_\infty\), declared
\(M_4=1.25\max|f^{(4)}|\approx 6.12\times 10^{2}\), \(T_0=200\ge t_\ast\).

## 2. Spectrum + budget

| \(n_t\) | \(\lambda_{\min}\) | \(\varepsilon\) | lower | cert? |
|---------|-------------------|-----------------|-------|-------|
| \(10^{5}\) | \(7.289\times 10^{-8}\) | \(3.68\times 10^{-8}\) | \(3.61\times 10^{-8}\) | **yes** |
| \(\mathbf{5\cdot 10^{5}}\) | \(7.289\times 10^{-8}\) | \(1.26\times 10^{-8}\) | \(\mathbf{6.03\times 10^{-8}}\) | **yes** |

\[
n_t^\star\approx 1.004\times 10^{5}
\quad(\varepsilon\le\lambda_{\min}/2).
\]

Eigenvalues (\(n_t=5\cdot 10^5\)):
\[
\approx
(7.29\times 10^{-8},\;
4.19\times 10^{-6},\;
1.17\times 10^{-5},\;
4.22\times 10^{-4},\;
2.25\times 10^{-2}).
\]

**Verdict:** `ORIGIN_G16_REPLAY_OK_CONDITIONAL_M4`

## 3. Comparison

| model | \(\dim\) | \(\lambda_{\min}\) | cert at \(5\cdot 10^5\) |
|-------|----------|--------------------|-------------------------|
| margin \(G_{16}\) (C24) | 4 | \(\sim 1.88\times 10^{-7}\) | yes |
| origin \(G_{16}\) (C31) | 5 | \(\sim 7.29\times 10^{-8}\) | yes |
| origin \(G_5\) (C30) | 4 | \(\sim 2.70\times 10^{-6}\) | yes |

Origin mode softens the residual floor vs margin (\(\sim 2.6\times\) smaller \(\lambda_{\min}\))
but remains practical under Simpson+\(c_\star\).

## 4. Fence

Finite \(N=16\) origin-mode PSD is **not** RH. \(M_4\) declared FD envelope.
