# Composite Simpson \(W_\infty\) under \(M_4\) (QA-16)

**AuthorityEffect:** None  
**Cycle:** 023  
**Status:** EXPERIMENTAL (declared \(M_4\) envelope; classical Simpson remainder)

## 1. Setup

Same Recipe A \(G_{16}\) stack as Cycles 21–22:

- \(E_{01}=E_{\mathrm{arith}}=0\); \(\varphi=\hat g_{\cos}^2\) exact sinc\(^4\)
- Split \(W_\infty=\frac1\pi\int_0^{T_0}\Psi\varphi\,dt+R_{T_0}\), \(T_0=200\ge t_\ast\)
- Tail (R8) unchanged: \(R_{200}\approx 1.795\times 10^{-9}\)
- Weyl \(c_\star=\frac{3d-1}{2}=5.5\) (Cycle 22)
- Float \(\lambda_{\min}\approx 1.881\times 10^{-7}\), \(\tau=\lambda_{\min}/2\)

## 2. Composite Simpson remainder

On \([0,T_0]\) with even panel count \(n_t\), step \(h=T_0/n_t\), for
\(f=\Psi\varphi\in C^4\),

\[
\Bigl|\int_0^{T_0}f-\mathrm{Simpson}(f;n_t)\Bigr|
\le
\frac{T_0\,h^4}{180}\,M_4,
\qquad
M_4\ge\|f^{(4)}\|_{L^\infty[0,T_0]}.
\]

Hence

\[
E_W
=
\frac{T_0 h^4}{180\pi}\,M_4
+|R_{T_0}|,
\qquad
\varepsilon=c_\star E_W.
\]

(Trapezoid used \(T_0 h^2 M_2/(12\pi)\).)

## 3. Declared \(M_4\)

On polarization dirs (\(\|b\|_1\le 2\)), fourth derivative of \(f\) estimated by
four successive centered differences on \(n=8\cdot 10^4\) samples of exact \(\varphi\)
and \(\Psi\); edges discarded. Declared

\[
M_4:=1.25\cdot\max_{\mathrm{dirs}}\lvert f^{(4)}\rvert_{\mathrm{samp}}
\approx 1.25\cdot 1.013\times 10^{3}
=
1.266\times 10^{3}.
\]

(Cross-check: same measure gives \(M_2^{\mathrm{decl}}\approx 30.4\), consistent with C21's \(32\).)

## 4. Schedule for \(G_{16}\)

| quadrature | \(c\) | \(n_t^\star\) (\(\varepsilon\le\tau\)) | \(n_t\) for lower\(>0\) | at \(5\cdot 10^5\) |
|------------|-------|--------------------------------------|------------------------|---------------------|
| trap (C22) | \(5.5\) | \(\approx 2.11\times 10^{7}\) | \(\sim 2\times 10^{7}\) | fail |
| trap (this \(M_2\)) | \(5.5\) | \(\approx 2.05\times 10^{7}\) | — | fail |
| **Simpson** | **\(5.5\)** | **\(\approx 8.27\times 10^{4}\)** | **\(\approx 6.86\times 10^{4}\)** | **cert** |

\[
n_t^\star(\mathrm{Simpson})\approx 82718
\le 2\cdot 10^6
\quad(\sim 255\times\text{ below C22 trap schedule}).
\]

**At \(n_t=5\cdot 10^5\):**

\[
\varepsilon\approx 9.93\times 10^{-9},
\quad
\lambda_{\min}-\varepsilon\approx 1.782\times 10^{-7}>0.
\]

**Verdict:** `SIMPSON_CERT_AT_N_T_5E5`

First **practical** numerical PSD margin (conditional majorants) enclosure attempt for residual-floor \(G_{16}\)
under declared \(M_4\) + \(c_\star\) (float \(\lambda_{\min}\) as center — same reading as \(G_5\) C19).

## 5. Fence

- Finite \(N=16\) only — **not RH**.
- \(M_4\) is a numerical envelope (\(1.25\times\) FD max), not a closed spline identity.
- Rigorous reading: any true Gram within the pol.\(E_T\) ball has
  \(\lambda_{\min}\in[\lambda_h-\varepsilon,\lambda_h+\varepsilon]\) by C22 Weyl.
- True certified assembly still needs Simpson evaluation of the \(W_\infty\) pieces at
  the certified \(n_t\) (schedule proves the budget; float \(G\) from C21 used coarser trap).

## 6. Claims

- **SIMP-01:** classical Simpson remainder for \(W_\infty\) low band — **PROOF_CANDIDATE**
- **SIMP-02:** under declared \(M_4\approx 1.27\times 10^3\), \(G_{16}\) \(n_t^\star\approx 8.27\times 10^4\) and cert at \(5\cdot 10^5\) — **EXPERIMENTAL**
