# RH Master Equation Sheet

**AuthorityEffect:** None

## Continuum (Weil)

\[
T(F)
=
\widehat{F}(0)+\widehat{F}(1)
-
\sum_{n\ge 2}\frac{\Lambda(n)}{\sqrt{n}}\bigl(F(\log n)+F(-\log n)\bigr)
+
W_\infty(F)
\]

\[
\mathbf{RH}\;\Longleftrightarrow\; T(F)\ge 0\quad\forall F=g*g^\sharp\in\mathcal{A}
\]

## Archimedean (Cycle 2)

\[
\varphi(t)=\widehat{F}\bigl(\tfrac12+it\bigr)=\int F(x)\,e^{itx}\,dx
\]

\[
\Psi(t)=\operatorname{Re}\psi\Bigl(\tfrac14+\tfrac{it}{2}\Bigr)-\log\pi
\]

\[
W_\infty(F)=\frac{1}{2\pi}\int_{-\infty}^{\infty}\varphi(t)\,\Psi(t)\,dt
=
\frac{1}{\pi}\int_{0}^{\infty}\varphi(t)\,\Psi(t)\,dt
\quad(\varphi\text{ even})
\]

## Finite

\[
W_N(F)
=
\widehat{F}(0)+\widehat{F}(1)
-
\sum_{2\le n\le N}\frac{\Lambda(n)}{\sqrt{n}}\bigl(F(\log n)+F(-\log n)\bigr)
+
W_\infty(F),
\quad \operatorname{supp} F\subset[-\log N,\log N]
\]

## Discrete residual (Cycle 1; **no** \(W_\infty\))

\[
R_N(b)
=
\widehat{F_b}(0)+\widehat{F_b}(1)
-
\sum_{2\le n\le N}\frac{\Lambda(n)}{\sqrt{n}}\bigl(F_b(\log n)+F_b(-\log n)\bigr)
=
b^\top H_N b
\]

with \(F_b = g_b * g_b\), \(g_b=\sum_j b_j\psi_j\).

## Full finite Gram (Cycle 2–3; **needs Recipe A/B**)

\[
W_N(F_b)=b^\top G_N b,
\qquad
G_N=H_N+G^\infty_N,
\qquad
b^\top G^\infty_N b=W_\infty(F_b)
\]

## Convolution support law (Cycle 4)

\[
\operatorname{supp} g\subset[-L,L]
\;\Rightarrow\;
\operatorname{supp}(g*g)\subset[-2L,2L].
\]

**Recipe A:** \(L_g=\tfrac12\log N\) \(\Rightarrow\) true \(W_N\).  
**Recipe B:** \(L_g=\log N\) \(\Rightarrow\) sum primes to \(e^{2L}=N^2\), report \(W_{N^2}\).

Convolution theorem (playpen FT):

\[
\widehat{g*g}(s)=\hat g(s)\,\hat g(1-s),
\qquad
\varphi(t)=\bigl|\hat g(\tfrac12+it)\bigr|^2.
\]

## Bridge (Cycle 27 skeleton — see `proof/bridge_b1_skeleton.md`)

Compact-support class \(\mathcal{A}\): (B2)+(B3) reduce to support exhaustion (tautological).
Bridge collapses to full finite positivity:

\[
\bigl(\forall N,\; W_N|_{\mathcal{A}_N}\ge 0\bigr)
\;\Longrightarrow\;
T|_{\mathcal{A}}\ge 0
\;\Longrightarrow\;
\mathbf{RH}
\quad\text{(Weil CLASSICAL)}.
\]

Programme gap (C39/C040b): on \(\mathcal{A}_N^{\mathrm{slice}}\), \(W_N=T\) (A3-1). B1@\(N\)
**is** Weil positivity for support width \(2\log N\) **on the slice** (A3-2), outside Yoshida
island for \(N\ge 5\) (KR-A3). Mesh PSD (EXPERIMENTAL) cannot promote to B1 without A3-L1/L2.
SL-02a-origin **REFUTED** in \(C^2\); SL-02b-origin **OPEN / UNPROVED / BLOCKED_ON_SL02A_REPLACEMENT**
(C35 proof artifact VOID); square→slice bridge **OPEN**.
Nested \(S_h^{\mathrm{even}}\) ready; B1a-∀ mesh path exhausted. A3-L2 for \(N=5\) **not
authorized** under `RH_STOP`.

## Fourier convention

\[
\widehat{F}(s)=\int_{\mathbb{R}} F(x)\,e^{(s-1/2)x}\,dx
\]
