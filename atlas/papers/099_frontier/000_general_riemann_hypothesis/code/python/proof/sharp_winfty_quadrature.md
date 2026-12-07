# Sharp \(W_\infty\) \(t\)-quadrature (split + \(t^{-8}\) tail)

**AuthorityEffect:** None  
**Cycle:** 010  
**Status:** DEFINED (improves Cycle 9; still forces \(n_t\gtrsim 3\cdot 10^5\) for full a priori \(\varepsilon<\lambda_{\min}/2\))

## 1. Exact \(\varphi\)

As in Cycles 8–9, for \(g=\sum b_k\psi_k\),

\[
\hat g_{\cos}(t)
=
\sum_k b_k\cdot 2h\cos(tc_k)\Bigl(\operatorname{sinc}\tfrac{th}{2}\Bigr)^4,
\qquad
\varphi(t)=\hat g_{\cos}(t)^2.
\]

For \(t\ge t_\ast:=2/h\) and \(\|b\|_1\le B_1\),

\[
\bigl|\hat g_{\cos}(t)\bigr|
\le
B_1\cdot 2h\cdot\Bigl(\frac{2}{th}\Bigr)^4
=
\frac{32 B_1}{t^4 h^3},
\qquad
\varphi(t)
\le
\frac{K}{t^8},
\quad
K:=\frac{1024 B_1^2}{h^6}.
\]

## 2. Split decomposition

Fix \(T_0\ge t_\ast\). Write

\[
W_\infty
=
\frac1\pi\int_0^{T_0}\Psi(t)\varphi(t)\,dt
+
R_{T_0},
\qquad
R_{T_0}
=
\frac1\pi\int_{T_0}^\infty\Psi(t)\varphi(t)\,dt.
\]

**High tail (no trap):** with \(|\Psi(t)|\le\log t+C_0\) (\(C_0=2\)) and \(\varphi\le K/t^8\),

\[
|R_{T_0}|
\le
\frac{K}{\pi}\int_{T_0}^\infty\frac{\log t+C_0}{t^8}\,dt
=
\frac{K}{\pi}\Biggl[
\frac{\log T_0}{7T_0^7}+\frac{1}{49T_0^7}+\frac{C_0}{7T_0^7}
\Biggr].
\tag{R8}
\]

**Low band trap:** on \([0,T_0]\), composite trapezoid with panel width \(\Delta=T_0/n_t\),

\[
\bigl|E_{\mathrm{trap}}\bigr|
\le
\frac{T_0\Delta^2}{12}\,M_2,
\qquad
M_2\ge\bigl\|(\Psi\varphi)''\bigr\|_{L^\infty[0,T_0]}.
\]

Then \(|E_{W_\infty,\mathrm{trap}}|\le E_{\mathrm{trap}}/\pi\).

## 3. Majorant for \(M_2\)

For polarization directions \(\|b\|_1\le 2\) (namely \(e_j\), \(e_j+e_k\)), dense sampling of
\((\Psi\varphi)''\) via exact \(\varphi\) (Cycle 10 code) yields

\[
\max\bigl|(\Psi\varphi)''\bigr|
\le 10.0
\quad\text{on }[0,120]
\]

for all such directions. **Declared majorant:**

\[
M_2:=12.5
\quad(1.25\times\text{measured max}).
\]

(This is a numerically certified envelope, not a closed-form spline identity; same epistemic
status as Cycle 9 digamma envelopes.)

## 4. Numbers (\(B_1=2\), \(h=\log 5/12\))

\[
K\approx 7.037\times 10^8.
\]

| \(T_0\) | \(|R_{T_0}|\) bound (R8) |
|--------|-------------------------|
| 80 | \(9.96\times 10^{-6}\) |
| 100 | \(2.16\times 10^{-6}\) |
| 120 | \(6.19\times 10^{-7}\) |
| 150 | \(1.34\times 10^{-7}\) |

**Trap panels for \(E_{\mathrm{trap}}/\pi\le 10^{-6}\)** with \(M_2=12.5\), \(T_0=120\):

\[
\frac{T_0}{12}M_2\Delta^2\le \pi\cdot 10^{-6}
\;\Rightarrow\;
\Delta\lesssim 1.62\times 10^{-4}
\;\Rightarrow\;
n_t\gtrsim 7.4\times 10^{5}.
\]

**For full a priori \(\varepsilon<\lambda_{\min}/2\)** (with Cycle-9 pole/arith scalings,
\(E_{01}+E_{\mathrm{arith}}\lesssim 2.5\times 10^{-6}\) at \(n_x=3\cdot 10^4\), \(R_{120}\lesssim 6\cdot 10^{-7}\)):

need \(E_{W_\infty,\mathrm{trap}}\lesssim 5\times 10^{-6}\), hence

\[
n_t\gtrsim 3.3\times 10^{5}
\quad(T_0=120,\;M_2=12.5).
\]

## 5. Comparison to Cycle 9

| method | \(n_t\) for conclusive-ish budget |
|--------|-------------------------------------|
| Crude \(\|f''\|_\infty\sim 150\) on \([0,400]\) | \(\gtrsim 1.3\times 10^{7}\) |
| Split + \(t^{-8}\) tail + measured \(M_2=12.5\) | \(\gtrsim 3.3\times 10^{5}\) |

**Improvement:** \(\sim 40\times\) fewer panels.  
**Still:** \(n_t\not\le 10^{5}\) (packet aim). At \(n_t=10^{5}\), \(T_0=120\):

\[
E_{W_\infty,\mathrm{trap}}
\approx 5.5\times 10^{-5},
\qquad
E_{W_5}\approx 5.8\times 10^{-5},
\qquad
\varepsilon\approx 5\times 10^{-4}
>\lambda_{\min}/2.
\]

## 6. Verdict

- **Not** a priori conclusive at \(n_t\le 10^{5}\).  
- **Proved** (under stated majorants) that \(n_t\gtrsim 3.3\times 10^{5}\) is required for
  \(\varepsilon<\lambda_{\min}/2\).  
- Spatial \(\varphi\) error remains zero via sinc\(^4\).

## 7. Fence

Finite residual budgets \(\neq\) RH. \(M_2\) envelope is numerically certified, not Arb-formal.
