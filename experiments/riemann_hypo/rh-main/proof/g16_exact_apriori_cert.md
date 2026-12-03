# A priori enclosure attempt for Recipe A \(G_{16}\) (\(M=3\))

**AuthorityEffect:** None  
**Cycle:** 021  
**Status:** EXPERIMENTAL (float PSD; a priori \(n_t^\star\gg 2\cdot 10^6\))

## 1. Assembly

Recipe A, \(N=16\), \(M=3\), \(d=4\):

- \(E_{01}=0\) (POLE-01), \(E_{\mathrm{arith}}=0\) (F-01)
- \(\varphi\) exact sinc\(^4\); \(W_\infty\) split at \(T_0=200\ge t_\ast\approx 10.1\)
- \(M_2:=1.25\max|(\Psi\varphi)''|\approx 32.03\) on polarization dirs
- \(R_{200}\approx 1.79\times 10^{-9}\) (R8); \(\varepsilon=d\cdot 3\cdot E_W=12 E_W\)

## 2. Float witness

Exact poles+\(F\), \(W_\infty\) trap \(T=500\), \(n_t=3\cdot 10^4\):

\[
\lambda_{\min}(G_{16})\approx +1.881\times 10^{-7}>0
\]

(eigenvalues \(\approx(1.88\cdot 10^{-7},\,5.43\cdot 10^{-6},\,1.65\cdot 10^{-4},\,1.79\cdot 10^{-2})\)).

Compare Cycle-6 residual-floor float \(\sim 7.3\times 10^{-8}\): exact poles+\(F\) **raises** the
observed min eigenvalue (still residual-floor scale).

## 3. Budget

\[
\tau:=\tfrac12\lambda_{\min}\approx 9.41\times 10^{-8}.
\]

At \(T_0=150\), \(R_{150}\approx 1.29\times 10^{-8}>\tau/12\) — tail alone blocks.
At \(T_0=200\), \(R\) is fine; trap dominates:

| \(n_t\) | \(\varepsilon\) | lower \(\lambda_{\min}-\varepsilon\) |
|---------|-----------------|--------------------------------------|
| \(2\cdot 10^6\) | \(2.04\cdot 10^{-5}\) | \(-2.02\cdot 10^{-5}\) (fails) |
| \(10^7\) | \(\sim 8\cdot 10^{-7}\) | still \(<0\) |
| \(\mathbf{n_t^\star\approx 3.35\cdot 10^{7}}\) | \(\le\tau\) | \(\ge\tau\) |

**Verdict:** `NT_STAR_3.35e7_EXCEEDS_2E6_BY_16.8X`

No practical cert at \(n_t\le 2\cdot 10^6\). Bottleneck: \(\lambda_{\min}\sim 10^{-7}\) vs Weyl factor \(12\) and \(M_2\sim 32\).

## 4. Fence

Finite \(N=16\) float PSD and large \(n_t^\star\) are **not** RH. Same majorant stack as \(G_5\) does not scale practically to residual-floor eigenvalues without sharper \(M_2\)/Weyl or a better test subspace.
