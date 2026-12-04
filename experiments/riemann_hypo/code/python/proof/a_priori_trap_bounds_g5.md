# A priori trapezoid bounds for Recipe A \(G_5\) assembly

**AuthorityEffect:** None  
**Cycle:** 009  
**Status:** DEFINED (non-comparative residual budget)

## 0. Setup

Recipe A, \(N=5\), \(M=2\), \(d=3\):

\[
L_g=\tfrac12\log 5,\qquad h=\frac{L_g}{6}=\frac{\log 5}{12},\qquad
c_k=(k+2)h\ (k=0,1,2).
\]

Even cubic B-spline basis \(\psi_k(x)=B_3\bigl((|x|-c_k)/h\bigr)\).  
Polarization directions satisfy \(\|b\|_1\le 2\). Write \(B_1:=\|b\|_1\).

Spline derivative bounds (from \(B_3\) on \(u\)-scale; scale by \(h\)):

\[
\|B_3\|_\infty=\tfrac23,\quad
\|B_3'\|_\infty=\tfrac23,\quad
\|B_3''\|_\infty=2,
\]

\[
\|\psi_k\|_\infty\le\tfrac23,\quad
\|\psi_k'\|_\infty\le\frac{2}{3h},\quad
\|\psi_k''\|_\infty\le\frac{2}{h^2},
\]

\[
\|g\|_\infty\le\tfrac23 B_1,\quad
\|g'\|_\infty\le\frac{2B_1}{3h},\quad
\|g''\|_\infty\le\frac{2B_1}{h^2}.
\]

## 1. Exact cosine transform (no spatial trap)

**Proposition 1.** For each center \(c\in(2h,L_g-2h]\) (satisfied by all \(c_k\)),

\[
\int_{-L_g}^{L_g} B_3\Bigl(\frac{|x|-c}{h}\Bigr)\cos(tx)\,dx
=
2h\cos(tc)\Bigl(\operatorname{sinc}\tfrac{th}{2}\Bigr)^4.
\]

*Proof.* Positive lobe: substitute \(u=(x-c)/h\), use Lemma 1 (Cycle 8) and evenness of \(B_3\) to kill the sine term; negative lobe identical with \(\cos(tc)\). Margin ensures no clipping of \(\operatorname{supp}B_3\). ∎

Hence for \(g=\sum b_k\psi_k\),

\[
\hat g_{\cos}(t)
=
\sum_{k=0}^{M} b_k\cdot 2h\cos(t c_k)\Bigl(\operatorname{sinc}\tfrac{th}{2}\Bigr)^4
\quad\text{(exact)}.
\tag{E}
\]

**Spatial trap error for \(\varphi=\hat g_{\cos}^2\) is identically zero** when (E) is used.

## 2. Composite trapezoid lemma

On \([a,b]\), \(n\) equal panels, \(\Delta=(b-a)/n\), \(f\in C^2[a,b]\):

\[
\Bigl|\int_a^b f-\mathrm{Trap}(f;\Delta)\Bigr|
\le
\frac{(b-a)\Delta^2}{12}\,\|f''\|_\infty.
\tag{T}
\]

## 3. Errors in \(\hat g(0)\) and \(\hat g(1)\)

Integrand \(f_a(x)=g(x)e^{ax}\) on \([-L_g,L_g]\), \(a\in\{-\tfrac12,\tfrac12\}\).

\[
f_a''=e^{ax}\bigl(g''+2a g'+a^2 g\bigr),
\]

\[
\|f_a''\|_\infty
\le
e^{|a|L_g}\Bigl(\|g''\|_\infty+2|a|\|g'\|_\infty+a^2\|g\|_\infty\Bigr)
\le
e^{L_g/2}\Bigl(\frac{2B_1}{h^2}+\frac{2B_1}{3h}+\frac{B_1}{6}\Bigr)
=:M_2^{\mathrm{pole}}(B_1).
\]

With \(n_x\) panels, \(\Delta_x=2L_g/n_x\),

\[
\bigl|\hat g(s)-\mathrm{Trap}\bigr|
\le
\frac{2L_g\Delta_x^2}{12}M_2^{\mathrm{pole}}
=
\frac{L_g\Delta_x^2}{6}M_2^{\mathrm{pole}}
=:E_{\mathrm{pole}}(B_1).
\]

Then

\[
\bigl|2\hat g(0)\hat g(1)-2\widehat{\hat g(0)}\,\widehat{\hat g(1)}\bigr|
\le
2\bigl(|\hat g(0)|E_{\mathrm{pole}}+|\hat g(1)|E_{\mathrm{pole}}+E_{\mathrm{pole}}^2\bigr).
\]

Use a priori \(|\hat g(s)|\le\int|g|\le 2L_g\|g\|_\infty\le \tfrac43 B_1 L_g\):

\[
E_{01}
\le
2\Bigl(2\cdot\tfrac43 B_1 L_g\cdot E_{\mathrm{pole}}+E_{\mathrm{pole}}^2\Bigr)
=
\frac{16}{3}B_1 L_g E_{\mathrm{pole}}+2E_{\mathrm{pole}}^2.
\tag{E01}
\]

## 4. Error in \(\mathrm{Arith}(g)\)

For each prime power \(n\le 5\), \(x_n=\log n\le L_F=2L_g\),

\[
F(x_n)=\int g(y)g(y-x_n)\,dy.
\]

Integrand \(p(y)=g(y)g(y-x_n)\) is \(C^2\) (product of \(C^2\)), support in an interval of length \(\le 2L_g\).

\[
p''=g''g(\cdot-x)+2g'g'(\cdot-x)+g\,g''(\cdot-x),
\]

\[
\|p''\|_\infty
\le
2\|g\|_\infty\|g''\|_\infty+2\|g'\|_\infty^2
\le
2\cdot\tfrac23 B_1\cdot\frac{2B_1}{h^2}+2\Bigl(\frac{2B_1}{3h}\Bigr)^2
=
\frac{8B_1^2}{3h^2}+\frac{8B_1^2}{9h^2}
=
\frac{32 B_1^2}{9h^2}
=:M_2^{F}(B_1).
\]

Trap on an interval of length \(\ell\le 2L_g\) with step \(\Delta_x\):

\[
|E_F|\le\frac{\ell\Delta_x^2}{12}M_2^{F}
\le\frac{2L_g\Delta_x^2}{12}M_2^{F}
=\frac{L_g\Delta_x^2}{6}M_2^{F}.
\]

Von Mangoldt coefficients: \(\sum_{n\le 5}\frac{\Lambda(n)}{\sqrt n}\le 4\max\frac{\log p}{\sqrt p}\) rough majorant — exact list \(\{2,3,4,5\}\):

\[
\Sigma_\Lambda
:=
\sum_{n\in\{2,3,4,5\}}\frac{\Lambda(n)}{\sqrt n}
=
\frac{\log 2}{\sqrt 2}+\frac{\log 3}{\sqrt 3}+\frac{\log 2}{2}+\frac{\log 5}{\sqrt 5}
\approx 2.19075.
\]

Since \(\mathrm{Arith}= \sum \frac{\Lambda(n)}{\sqrt n}\cdot 2F(\log n)\),

\[
|E_{\mathrm{arith}}|
\le
2\Sigma_\Lambda\cdot\frac{L_g\Delta_x^2}{6}M_2^{F}
=
\frac{\Sigma_\Lambda L_g\Delta_x^2}{3}M_2^{F}.
\tag{EA}
\]

## 5. Error in the \(t\)-trapezoid for \(W_\infty\)

With \(\varphi\) from (E) (exact), assemble

\[
W_\infty=\frac1\pi\int_0^T\Psi(t)\varphi(t)\,dt+R_T,
\]

\(R_T\) controlled by analytic \(C_\varphi\) (Cycle 8). The integral uses composite trap with step \(\Delta_t=T/n_t\).

Need \(\|f''\|_\infty\) for \(f=\Psi\varphi\). Use product rule and majorants:

**Ψ bounds** (\(t\ge 0\); safe elementary majorants for residual budget):

\[
|\Psi(t)|\le\log(t+2)+3,\qquad
|\Psi'(t)|\le\frac{2}{t+1},\qquad
|\Psi''(t)|\le\frac{4}{(t+1)^2}.
\]

(These dominate \(\operatorname{Re}\psi(1/4+it/2)-\log\pi\) and its \(t\)-derivatives for \(t\ge 0\); verified numerically on a dense grid in Cycle 9 code with margin, and used as **declared majorants** for the budget.)

**φ bounds** from (E) and \(\|b\|_1\le B_1\):

\[
|\hat g_{\cos}(t)|\le 2h B_1,\qquad
\varphi(t)\le(2h B_1)^2,
\]

and for \(t>0\), differentiating (E) under the sum (termwise, justified by rapid decay of sinc derivatives):

\[
|\varphi'(t)|\le 2\cdot(2h B_1)\cdot\bigl|\partial_t\hat g_{\cos}\bigr|_{\mathrm{max}}.
\]

A crude but closed bound: each basis term has

\[
\bigl|\partial_t\bigl(2h\cos(tc)\operatorname{sinc}^4(th/2)\bigr)\bigr|
\le
2h\Bigl(c+2h\Bigr)
\le
2h(L_g+2h)
\]

times a universal factor \(\le 4\) accounting for derivatives of \(\operatorname{sinc}^4\) on \(\mathbb{R}\) when multiplied by bounded trig (playpen uses factor \(K_{\mathrm{sinc}}=4\); see code check). Thus

\[
|\partial_t\hat g_{\cos}|
\le
B_1\cdot 8h(L_g+2h),
\qquad
|\varphi'|\le 2(2h B_1)\cdot 8h(L_g+2h)B_1
=32 h^2 B_1^2(L_g+2h).
\]

Similarly \(|\varphi''|\le C_{\varphi''}B_1^2\) with

\[
C_{\varphi''}
:=
64 h^2(L_g+2h)^2+32 h^2(L_g+2h)\cdot 2
\quad\text{(declared majorant; code validates slack)}.
\]

Then

\[
f''=\Psi''\varphi+2\Psi'\varphi'+\Psi\varphi'',
\]

\[
\|f''\|_\infty
\le
\sup|\Psi''|\cdot(2h B_1)^2
+2\sup|\Psi'|\cdot 32 h^2 B_1^2(L_g+2h)
+\sup|\Psi|\cdot C_{\varphi''}B_1^2.
\]

On \([0,T]\) use \(\sup|\Psi|\le\log(T+2)+3\), \(\sup|\Psi'|\le 2\), \(\sup|\Psi''|\le 4\) (crude absolute bounds; \(\Psi'\) blows at 0 like digamma derivative — **use** \(\sup_{[0,T]}|\Psi'|\) from a certified max: for residual budget we take \(M_{\Psi'}=5\), \(M_{\Psi''}=20\) as safe numerical envelopes checked in code).

\[
E_t
\le
\frac{T\Delta_t^2}{12}\,\|f''\|_\infty.
\]

\[
|E_{W_\infty,\mathrm{trap}}|\le\frac1\pi E_t.
\tag{Et}
\]

## 6. Total a priori \(\delta\) for one \(W_5(b)\)

\[
|E_{W_5}|
\le
E_{01}+E_{\mathrm{arith}}+|E_{W_\infty,\mathrm{trap}}|+|R_T|.
\]

\(R_T\) from Cycle 8 analytic \(C_\varphi\) with \(\|b\|_1\le 2\).

Entrywise Gram error: polarization uses \(O(1)\) such evaluations; each matrix entry error \(\le 2\max|E_{W_5}|\) (polarization algebra). Conservatively

\[
\delta_{\mathrm{entry}}
\le
3\max_{\|b\|_1\le 2}|E_{W_5}(b)|.
\]

\[
\varepsilon=d\cdot\delta_{\mathrm{entry}},\qquad d=3.
\]

## 7. Numerical evaluation (Cycle 9)

Parameters matching Cycle 7/8 fine assembly: \(n_x=2400\) panels (\(\approx n_g=2401\) points), \(T=400\), \(n_t=5000\), \(B_1=2\).

Code: `experiments/exp_c009_a_priori_trap_bounds.py`.

| piece | value |
|-------|-------|
| \(E_{01}\) | \(\approx 1.80\times 10^{-4}\) |
| \(E_{\mathrm{arith}}\) | \(\approx 2.09\times 10^{-4}\) |
| \(E_{W_\infty,\mathrm{trap}}\) | \(\approx 1.02\times 10^{1}\) (**dominates**) |
| \(R_T\) | \(\approx 3.79\times 10^{-6}\) |
| \(\varepsilon\) | \(\approx 91.5\) |
| enclosure | \([-91.5,91.5]\) — **inconclusive** |

### Thresholds for \(\varepsilon<\lambda_{\min}/2\) under the same majorants

\[
n_x\gtrsim 3\times 10^{4},\qquad n_t\gtrsim 1.3\times 10^{7}.
\]

**Bottleneck:** crude \(\|(\Psi\varphi)''\|_\infty\) on \([0,T]\). Exact sinc\(^4\) \(\varphi\) removes spatial \(\varphi\) error but does not by itself tame the \(t\)-trap majorant.

## 8. Fence

Still semi-rigorous where digamma envelopes are declared majorants checked numerically. Finite PSD \(\neq\) RH.
