# Simpson-assembled \(G_{16}\) numerical margin (conditional majorants)ificate (QA-17)

**AuthorityEffect:** None  
**Cycle:** 024  
**Status:** EXPERIMENTAL (declared \(M_4\); finite \(N=16\) only — **not RH**)

## 1. Assembly

Recipe A, \(N=16\), \(M=3\), \(d=4\):

- Poles exact (POLE-01), \(F\) exact (F-01)
- \(W_\infty\): composite **Simpson** on \([0,T_0]\), \(T_0=200\ge t_\ast\), plus (R8) tail
- Exact \(\varphi=\hat g_{\cos}^2\) (sinc\(^4\))
- Polarization Gram as in Cycles 19–23

C23 budget: \(M_4^{\mathrm{decl}}\approx 1.266\times 10^{3}\), \(c_\star=5.5\),
\(E_W=\frac{T_0 h^4 M_4}{180\pi}+|R_{T_0}|\), \(\varepsilon=c_\star E_W\).

## 2. Float witness (Simpson)

| \(n_t\) | \(\lambda_{\min}\) | \(\varepsilon\) | lower \(\lambda_{\min}-\varepsilon\) | cert? |
|---------|-------------------|-----------------|--------------------------------------|-------|
| \(82718\) (\(=n_t^\star\)) | \(1.8814\times 10^{-7}\) | \(9.40\times 10^{-8}\) | \(9.41\times 10^{-8}\) | **yes** |
| \(10^{5}\) | \(1.8814\times 10^{-7}\) | \(4.93\times 10^{-8}\) | \(1.39\times 10^{-7}\) | **yes** |
| \(\mathbf{5\cdot 10^{5}}\) | \(1.8814\times 10^{-7}\) | \(9.93\times 10^{-9}\) | \(\mathbf{1.782\times 10^{-7}}\) | **yes** |

Eigenvalues at \(n_t=5\cdot 10^5\):
\[
\approx
(1.881\times 10^{-7},\;
5.429\times 10^{-6},\;
1.653\times 10^{-4},\;
1.792\times 10^{-2}).
\]

C21 trap float \(\lambda_{\min}\approx 1.881\times 10^{-7}\): Simpson shift
\(\lvert\Delta\rvert\sim 4\times 10^{-11}\) (numerically stable).

## 3. Certificate (primary \(n_t=5\cdot 10^5\))

**Verdict:** `SIMPSON_REPLAY_WITH_SAMPLED_M4`

\[
\lambda_{\min}(G_{16})
\in
\bigl[1.782\times 10^{-7},\; 1.981\times 10^{-7}\bigr]
\]
under declared \(M_4\), \(c_\star=5.5\), Simpson+\(R_8\) error model, with numerical
center from Simpson-assembled \(G_h\).

(Also shows positive conditional margin at \(n_t=n_t^\star\approx 8.27\times 10^{4}\).)

## 4. Fence

- Finite \(N=16\) PSD enclosure is **not** the Riemann Hypothesis.
- \(M_4\) is a declared FD envelope (\(1.25\times\) measure), not closed form.
- Same epistemic status as \(G_5\) C19: constructive residual budget + float center.
