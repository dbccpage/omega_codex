# A priori positivity certificate for Recipe A \(G_5\) (exact poles + exact \(F\))

**AuthorityEffect:** None  
**Cycle:** 019  
**Status:** EXPERIMENTAL enclosure under declared \(M_2\) envelope (finite \(N=5\) only — **not RH**)

## 1. Assembly

Recipe A, \(N=5\), \(M=2\), \(d=3\):

- **Poles:** exact \(\hat g(0)=\hat g(1)\) via POLE-01 \(\Rightarrow E_{01}=0\).
- **Arith:** exact \(F\) via F-01 \(\Rightarrow E_{\mathrm{arith}}=0\).
- **\(W_\infty\):** exact \(\varphi(t)=\hat g_{\cos}(t)^2\) (sinc\(^4\)); split
  \[
  W_\infty=\frac1\pi\int_0^{T_0}\Psi\varphi\,dt+R_{T_0},
  \quad T_0=120\ge t_\ast=\tfrac2h,
  \]
  with (R8) \(t^{-8}\) tail and composite trap error
  \(\lvert E_{\mathrm{trap}}\rvert\le T_0\Delta_t^2 M_2/12\).

**Declared** \(M_2:=1.25\times\max\lvert(\Psi\varphi)''\rvert\) over polarization dirs
on \([0,T_0]\):

\[
\max\lvert(\Psi\varphi)''\rvert\approx 10.009,\qquad M_2^{\mathrm{decl}}=12.512.
\]

\[
E_T=E_W=E_{\mathrm{trap}}/\pi+\lvert R_{T_0}\rvert,
\quad
\varepsilon_{\mathrm{Weyl}}\le d\cdot 3\cdot E_T=9E_W.
\]

## 2. Float witness

Exact poles+\(F\), \(W_\infty\) trap to \(T=400\), \(n_t=5\cdot 10^4\):

\[
\lambda_{\min}(G_5^{\mathrm{float}})\approx 1.4683\times 10^{-4}>0
\]

(eigenvalues \(\approx(1.47\cdot 10^{-4},\, 3.67\cdot 10^{-3},\, 6.75\cdot 10^{-2})\)).

## 3. Certificate

| \(n_t\) | \(E_W\) | \(\varepsilon\) | lower \(\lambda_{\min}-\varepsilon\) | cert \(>0\)? |
|---------|---------|-----------------|--------------------------------------|--------------|
| \(1.91\cdot 10^5\) | — | \(\approx\lambda_{\min}\) | \(0^+\) | first pos lower |
| \(2.76\cdot 10^5\) | — | \(\le\lambda_{\min}/2\) | \(\ge\lambda_{\min}/2\) | yes |
| \(\mathbf{5\cdot 10^5}\) | \(2.91\cdot 10^{-6}\) | \(2.62\cdot 10^{-5}\) | \(\mathbf{1.21\cdot 10^{-4}}\) | **yes** |
| \(2\cdot 10^6\) | \(7.62\cdot 10^{-7}\) | \(6.86\cdot 10^{-6}\) | \(1.40\cdot 10^{-4}\) | yes |

**Verdict:** `NUMERICAL_POSITIVITY_AT_N_T_5E5_CONDITIONAL`

\[
\lambda_{\min}(G_5)\in
\bigl[1.206\times 10^{-4},\; 1.730\times 10^{-4}\bigr]
\quad\text{under declared \(M_2\) majorant at \(n_t=5\cdot 10^5\)}.
\]

(Uses float \(\lambda_{\min}\) as center; rigorous reading: any true Gram within
entrywise \(\delta\le 3E_W\) has spectrum in \([\lambda_{\min}-\varepsilon,\lambda_{\min}+\varepsilon]\)
by Weyl.)

## 4. Comparison to Cycle 10

C10 needed \(n_t\gtrsim 3.37\cdot 10^5\) for \(\varepsilon<\lambda_{\min}/2\) **with residual**
scaled \(E_{01}+E_{\mathrm{arith}}\). With those killed:

\[
n_t^\star\approx 2.76\cdot 10^5
\quad(\sim 1.22\times\text{ better than C10's }3.37\cdot 10^5).
\]

Main gain is **epistemic**: poles/arith errors are identically zero, not scaled
comparative residuals.

## 5. Fence

Finite \(N=5\) certified PSD for this spline model is **not** the Riemann Hypothesis.
\(M_2\) remains a declared numerical envelope (\(1.25\times\) measured), not a closed-form
spline identity.
