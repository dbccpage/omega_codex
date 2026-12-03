# Exact autocorrelation \(F=g*g\) for even cubic B-spline Recipe A

**AuthorityEffect:** None  
**Cycle:** 018  
**Status:** DEFINED (exact via \(B_3\) autocorrelation; float-verified; kills \(E_{\mathrm{arith}}\))

## 1. Decomposition

Let \(\eta_c(x)=B_3\bigl((x-c)/h\bigr)\) (full shifted cardinal cubic; support \([c-2h,c+2h]\)).
Under Recipe A margin, \(\operatorname{supp}\eta_{c_k}\subset[0,L]\). The even basis function is

\[
\psi_k=\eta_{c_k}+\eta_{c_k}^{R},\qquad \eta^{R}(x):=\eta(-x).
\]

For \(g=\sum_k b_k\psi_k\),

\[
F(x)=\int g(y)g(y-x)\,dy
=
\sum_{i,j}b_i b_j
\sum_{\varepsilon,\delta\in\{0,1\}}
\int \eta_i^{(\varepsilon)}(y)\,\eta_j^{(\delta)}(y-x)\,dy
\]

with \(\eta^{(0)}=\eta\), \(\eta^{(1)}=\eta^{R}\).

## 2. Cardinal autocorrelation

\[
C(v):=\int_{\mathbb{R}} B_3(u)\,B_3(u-v)\,du
=
\begin{cases}
\text{piecewise polynomial degree }7,&|v|<4,\\
0,&|v|\ge 4,
\end{cases}
\quad C(-v)=C(v).
\]

Computed by exact product integration of the four cubic pieces of \(B_3\) on integer
knots (playpen: `src/exact_F.py::integrate_b3_product`).

**Scaling.** \(\int \eta_{c_i}(y)\eta_{c_j}(y-x)\,dy = h\,C\bigl((x-(c_i-c_j))/h\bigr)\).

## 3. Closed assembly

\[
\boxed{
\begin{aligned}
F(x)
&=
h\sum_{i,j}b_i b_j\Big[
C\Bigl(\frac{x-(c_i-c_j)}{h}\Bigr)
+
C\Bigl(\frac{x+(c_i-c_j)}{h}\Bigr)
\\
&\qquad\qquad+
C\Bigl(\frac{x-c_i-c_j}{h}\Bigr)
+
C\Bigl(\frac{x+c_i+c_j}{h}\Bigr)
\Big].
\end{aligned}
}
\tag{F}
\]

(The four terms are \(\eta_i*\eta_j\), \(\eta_i^{R}*\eta_j^{R}\), \(\eta_i*\eta_j^{R}\), \(\eta_i^{R}*\eta_j\).)

## 4. Arithmetic term

\[
\mathrm{Arith}(g)
=
\sum_{2\le n\le N}\frac{\Lambda(n)}{\sqrt n}\,2F(\log n)
\]

is **exact** (no spatial trap) when \(F\) uses (F). Hence \(E_{\mathrm{arith}}\equiv 0\) in the
assembly majorant whenever arithmetic is evaluated this way.

## 5. Verification (Cycle 18, \(N=64\), \(M=3\))

| check | result |
|-------|--------|
| \(C(v)\) vs fine trap | abs err \(\lesssim 10^{-14}\) for \(|C|\gtrsim 10^{-6}\); near-zero tail OK |
| \(F(x)\) vs trap (\(n=3\cdot 10^4\)) | max rel \(\le 1.6\times 10^{-8}\) |
| \(\mathrm{Arith}\) all polarization dirs vs trap | max rel \(\le 2.3\times 10^{-14}\) |

## 6. Majorant schedule with \(E_{01}=E_{\mathrm{arith}}=0\)

Only \(E_{W_\infty}^{\mathrm{split}}\) remains (C10/C16 envelopes, \(T_0=150\), \(M_2=91.68\)):

| goal | \(n_t\) on \([0,150]\) |
|------|------------------------|
| \(E_W\le\tau\approx 6.41\times 10^{-8}\) | \(\gtrsim 1.14\times 10^{7}\) |
| \(E_W\le\tau/2\) | \(\gtrsim 1.63\times 10^{7}\) |
| Weyl \(\varepsilon\le\tau\) (\(d=4\)) | \(\gtrsim 4.42\times 10^{7}\) |

At C15 ultra \(n_t=12000\): \(E_W\sim 5.7\times 10^{-2}\gg\tau\) (ratio \(\sim 8.9\times 10^{5}\)).
**Spatial \(n_x\) requirement: eliminated** for poles+arith. Remaining bottleneck is pure \(t\)-trap.

## 7. Claims

- **F-01:** Formula (F) — **PROOF_CANDIDATE** (decomposition + scaling; float-checked).  
- **F-02:** \(E_{\mathrm{arith}}=0\) under (F) — **DEFINED**.  
- Not RH.
