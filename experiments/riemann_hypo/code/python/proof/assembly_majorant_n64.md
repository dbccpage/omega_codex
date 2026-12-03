# Assembly error majorant for Recipe A \(W_{64}\) (\(M=3\))

**AuthorityEffect:** None  
**Cycle:** 016  
**Status:** DEFINED (a priori residual budget; **inconclusive** at C15 ultra grids)

## 0. Setup

Recipe A, \(N=64\), \(M=3\), \(d=4\):

\[
L_g=\tfrac12\log 64=\log 8,\qquad
h=\frac{L_g}{7},\qquad
c_k=(k+2)h\ (k=0,\dots,3).
\]

Polarization directions satisfy \(B_1:=\|b\|_1\le 2\). Exact cosine transform (Cycle 8 Prop. 1):

\[
\hat g_{\cos}(t)=\sum_k b_k\cdot 2h\cos(tc_k)\operatorname{sinc}^4(th/2)
\quad\Rightarrow\quad
\varphi=\hat g_{\cos}^2\text{ has zero spatial FT trap error}.
\]

Target (from Cycle 15 ultra float):

\[
\lambda_{\min}^{\mathrm{ultra}}\approx -1.282\times 10^{-7},\qquad
\tau:=\tfrac12\bigl|\lambda_{\min}^{\mathrm{ultra}}\bigr|\approx 6.41\times 10^{-8}.
\]

## 1. Error decomposition

\[
\bigl|T_{\mathrm{true}}(b)-T_{\mathrm{num}}(b)\bigr|
\le
E_{01}+E_{\mathrm{arith}}+E_{W_\infty}.
\]

### 1.1 Poles \(E_{01}\)

Composite trap on \([-L_g,L_g]\) with \(n_x\) panels, \(\Delta_x=2L_g/n_x\):

\[
M_2^{\mathrm{pole}}
=
e^{L_g/2}\Bigl(\|g''\|_\infty+\|g'\|_\infty+\tfrac14\|g\|_\infty\Bigr),
\quad
E_{\mathrm{pole}}=\frac{L_g\Delta_x^2}{6}M_2^{\mathrm{pole}},
\]

\[
E_{01}
\le
\frac{16}{3}B_1 L_g E_{\mathrm{pole}}+2E_{\mathrm{pole}}^2
\]

(with \(\|g\|_\infty\le\tfrac23 B_1\), \(\|g'\|_\infty\le\tfrac{2B_1}{3h}\), \(\|g''\|_\infty\le\tfrac{2B_1}{h^2}\)).

### 1.2 Arithmetic \(E_{\mathrm{arith}}\)

\[
M_2^{F}=\frac{32 B_1^2}{9h^2},\qquad
|E_F|\le\frac{L_g\Delta_x^2}{6}M_2^{F},
\]

\[
\Sigma_\Lambda:=\sum_{2\le n\le 64}\frac{\Lambda(n)}{\sqrt n}\approx 13.3355,
\qquad
E_{\mathrm{arith}}\le 2\Sigma_\Lambda |E_F|.
\]

### 1.3 Archimedean \(E_{W_\infty}\) (sharp split)

Fix \(T_0\ge t_\ast:=2/h\). With \(\varphi\le K/t^8\) for \(t\ge t_\ast\), \(K=1024 B_1^2/h^6\),

\[
|R_{T_0}|
\le
\frac{K}{\pi}\int_{T_0}^\infty\frac{\log t+C_0}{t^8}\,dt
\quad(C_0=2)
\tag{R8}
\]

as in Cycle 10. Low band: composite trap on \([0,T_0]\),

\[
\bigl|E_{\mathrm{trap}}\bigr|
\le
\frac{T_0\Delta_t^2}{12}M_2,
\quad
M_2\ge\|(\Psi\varphi)''\|_{L^\infty[0,T_0]}.
\]

**Declared envelope** (Cycle 16): \(M_2:=1.25\times\) measured max over all polarization directions on \([0,150]\):

\[
\max\bigl|(\Psi\varphi)''\bigr|\approx 73.3
\;\Rightarrow\;
M_2^{\mathrm{decl}}=91.68.
\]

\[
E_{W_\infty}^{\mathrm{split}}
\le
\frac{E_{\mathrm{trap}}}{\pi}+|R_{T_0}|.
\]

### 1.4 Gram / Weyl

Entrywise polarization: \(\delta\le 3E_T\), Weyl \(\varepsilon\le d\delta=12 E_T\) with \(E_T=E_{01}+E_{\mathrm{arith}}+E_{W_\infty}\).

## 2. Evaluation at Cycle-15 ultra grids

Ultra float assembly: \(n_g=5001\) (\(n_x=5000\)), \(T=800\), \(n_t=12000\).

| term | bound |
|------|-------|
| \(E_{01}\) | \(7.54\times 10^{-4}\) |
| \(E_{\mathrm{arith}}\) | \(1.03\times 10^{-3}\) |
| \(E_{01}+E_{\mathrm{arith}}\) | \(1.79\times 10^{-3}\) |
| \(E_{W_\infty}^{\mathrm{split}}\) (same \(n_t\), \(T_0=150\)) | \(\sim 5.7\times 10^{-2}\) |
| \(E_T^{\mathrm{split}}\) | \(\sim 5.88\times 10^{-2}\) |
| \(\varepsilon_{\mathrm{Weyl}}\) | \(\sim 0.705\) |

Compare to \(\tau\approx 6.41\times 10^{-8}\):

\[
\frac{E_{01}+E_{\mathrm{arith}}}{\tau}\approx 2.8\times 10^{4},
\qquad
\frac{E_T^{\mathrm{split}}}{\tau}\approx 9.2\times 10^{5}.
\]

**Conclusion:** at the grids used for the ultra float \(\lambda_{\min}\), the a priori majorant
**does not** certify \(\operatorname{sign}(\lambda_{\min})\). Spatial trap alone already exceeds \(\tau\).

## 3. Practical schedule (criterion b)

To reach \(E_{01}+E_{\mathrm{arith}}\le \tau/2\) and \(E_{W_\infty}^{\mathrm{split}}\le \tau/2\)
(with \(T_0=150\), \(M_2=91.68\), \(R_{150}\approx 1.1\times 10^{-9}\)):

| goal | \(n_x\) | \(n_t\) (on \([0,T_0]\)) |
|------|---------|---------------------------|
| \(E_T\le\tau\) (sign of \(T(b)\)) | \(\gtrsim 1.18\times 10^{6}\) | \(\gtrsim 1.63\times 10^{7}\) |
| \(\varepsilon_{\mathrm{Weyl}}\le\tau\) (sign of \(\lambda_{\min}\)) | \(\gtrsim 4.09\times 10^{6}\) | \(\gtrsim 7.3\times 10^{7}\) |

**Verdict:** `INCONCLUSIVE_FORCES_LARGER_NT_NX`.

Finite certificates at this residual floor require \(\sim 10^{6}\)–\(10^{7}\) spatial / temporal panels under present majorants — not a continuum RH statement.

## 4. Remarks

1. **Spatial bottleneck is primary** at \(N=64\): \(h\) small and \(\Sigma_\Lambda\sim 13.3\) inflate \(E_{\mathrm{arith}}\).
2. **Tail (R8) is cheap** at \(T_0=150\) (\(\sim 10^{-9}\)); trap \(M_2\) and spatial \(n_x\) dominate.
3. Sharpening \(M_2^{\mathrm{pole}}\), \(M_2^{F}\) (support-localized \(F\)-integrals) or exact \(\hat g(0),\hat g(1)\) closed forms would cut \(n_x\) — open sub-obligation.
4. Zero-side residual in Cycles 14–15 is a **diagnostic**, not this a priori \(E_T\).

## 5. Claims

- **MAJ-N64-01:** Error decomposition + majorants as above — **DEFINED** / PROOF_CANDIDATE for the inequality form.
- **MAJ-N64-02:** Ultra-grid budget exceeds \(\tau\) by \(\ge 10^{4}\) — **EXPERIMENTAL** (float-evaluated majorants).
- **MAJ-N64-03:** Schedule \(n_x\sim 10^{6}\), \(n_t\sim 10^{7}\) for \(E_T\le\tau\) — **EXPERIMENTAL** under declared envelopes.
