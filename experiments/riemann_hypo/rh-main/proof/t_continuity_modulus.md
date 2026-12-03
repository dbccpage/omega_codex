# Continuity modulus for the Weil functional \(T\) on fixed support (SL-01)

**AuthorityEffect:** None  
**Cycle:** 028  
**Status:** PROOF_CANDIDATE (explicit analytic estimates, not Lean-formalized).
PR #204 review corrects the Fourier normalization and supplies the global
digamma bound; former interval-enclosure and density upgrades are withdrawn below.

**Fence:** Continuity of \(T\) is **not** positivity of \(T\), and **not** RH.

---

## 0. Statement

Let \(L>0\). Write \(\mathcal{V}_L\) for the Banach space of even real functions
\(F\in C^2(\mathbb{R})\) with \(\operatorname{supp} F\subset[-L,L]\), norm

\[
\|F\|_{C^2(L)}
:=
\|F\|_\infty+\|F'\|_\infty+\|F''\|_\infty.
\]

Playpen Fourier transform and Weil functional (even \(F\)):

\[
\widehat{F}(s)=\int_{\mathbb{R}}F(x)\,e^{(s-1/2)x}\,dx,
\quad
\varphi(t)=\widehat{F}\bigl(\tfrac12+it\bigr)=2\int_0^L F(x)\cos(tx)\,dx,
\]

\[
T(F)
=
\widehat{F}(0)+\widehat{F}(1)
-
\sum_{n\ge 2}\frac{\Lambda(n)}{\sqrt{n}}\bigl(F(\log n)+F(-\log n)\bigr)
+
W_\infty(F),
\qquad
W_\infty(F)=\frac1\pi\int_0^\infty\varphi(t)\,\Psi(t)\,dt,
\]

\[
\Psi(t)=\operatorname{Re}\psi\Bigl(\tfrac14+\tfrac{it}{2}\Bigr)-\log\pi.
\]

**Theorem (SL-01).** For every \(L>0\),

\[
\bigl|T(F)\bigr|
\le
C(L)\,\|F\|_{C^2(L)}
\qquad\forall F\in\mathcal{V}_L,
\]

with the **explicit** constant

\[
\boxed{
C(L)
=
8\sinh\tfrac{L}{2}
+
2\,S(L)
+
\frac{2L}{\pi}\,I_\Psi
}
\]

where

\[
S(L)
:=
\sum_{2\le n\le\lfloor e^{L}\rfloor}
\frac{\Lambda(n)}{\sqrt{n}}
\quad\text{(finite sum)},
\]

and, under the digamma majorant of Lemma 3,

\[
I_\Psi
:=
\int_0^1\bigl(\log(t+2)+6\bigr)\,dt
+
\int_1^\infty t^{-2}\bigl(\log(3t)+6\bigr)\,dt
=
4\log 3-2\log 2+12.
\]

Numerically \(I_\Psi\approx 15.008\), so the archimedean piece is
\(\frac{2L}{\pi}I_\Psi\approx 9.55449\,L\) (ordinary evaluation, not an interval bound).

The same \(C(L)\) bounds \(|W_N(F)|\) for all \(N\ge e^{L}\) (then \(W_N(F)=T(F)\)).

---

## 1. Pole terms \(\widehat{F}(0)+\widehat{F}(1)\)

Since \(F\) is even and supported in \([-L,L]\),

\[
\widehat{F}(0)
=
\int_{-L}^{L}F(x)\,e^{-x/2}\,dx,
\qquad
\widehat{F}(1)
=
\int_{-L}^{L}F(x)\,e^{x/2}\,dx.
\]

\[
\bigl|\widehat{F}(0)\bigr|
\le
\|F\|_\infty\int_{-L}^{L}e^{-x/2}\,dx
=
\|F\|_\infty\cdot 4\sinh\tfrac{L}{2},
\]

and likewise \(\lvert\widehat{F}(1)\rvert\le 4\sinh(L/2)\,\|F\|_\infty\). Hence

\[
\bigl|\widehat{F}(0)+\widehat{F}(1)\bigr|
\le
8\sinh\tfrac{L}{2}\,\|F\|_\infty
\le
8\sinh\tfrac{L}{2}\,\|F\|_{C^2(L)}.
\tag{P}
\]

---

## 2. Arithmetic (Mangoldt) sum

Evenness gives \(F(\log n)+F(-\log n)=2F(\log n)\). Support forces
\(F(\log n)=0\) unless \(\log n\le L\), i.e. \(n\le e^{L}\). Thus

\[
\sum_{n\ge 2}\frac{\Lambda(n)}{\sqrt{n}}\bigl(F(\log n)+F(-\log n)\bigr)
=
2\sum_{2\le n\le\lfloor e^{L}\rfloor}\frac{\Lambda(n)}{\sqrt{n}}F(\log n),
\]

\[
\biggl|
\sum_{n\ge 2}\frac{\Lambda(n)}{\sqrt{n}}\bigl(F(\log n)+F(-\log n)\bigr)
\biggr|
\le
2\,S(L)\,\|F\|_\infty
\le
2\,S(L)\,\|F\|_{C^2(L)}.
\tag{A}
\]

**Remark (Chebyshev form, optional).** With the elementary bound \(\psi(x):=\sum_{n\le x}\Lambda(n)\le 2x\)
(Chebyshev), partial summation yields \(S(L)\le 4e^{L/2}-2\), hence
\(2S(L)\le 8e^{L/2}-4\). The finite-sum form of \(S(L)\) is sharper and fully explicit.

---

## 3. Decay of \(\varphi\) from \(C^2\) compact support

Because \(F\in C^2_c(\mathbb{R})\) is even, one has \(F(\pm L)=F'(\pm L)=0\) and \(F'(0)=0\).

**Lemma 1.** For \(t\neq 0\),

\[
\varphi(t)
=
-\frac{2}{t^2}\int_0^L F''(x)\cos(tx)\,dx.
\]

*Proof.* \(\varphi(t)=2\int_0^L F\cos(tx)\,dx\). Integrate by parts
(\(u=F\), \(dv=\cos(tx)\,dx\)): boundary terms vanish because \(F(L)=0\) and \(\sin0=0\),

\[
\varphi(t)=-\frac{2}{t}\int_0^L F'(x)\sin(tx)\,dx.
\]

Integrate by parts again (\(u=F'\), \(dv=\sin(tx)\,dx\)):
\(F'(L)=F'(0)=0\), so

\[
\int_0^L F'\sin(tx)\,dx
=
\frac1t\int_0^L F''(x)\cos(tx)\,dx,
\]

and the claim follows. \(\square\)

**Corollary.**

\[
\bigl|\varphi(t)\bigr|
\le
\frac{2L}{t^2}\,\|F''\|_\infty
\quad(t\neq 0),
\qquad
\bigl|\varphi(t)\bigr|
\le
2L\,\|F\|_\infty
\quad(t\in\mathbb{R}).
\]

Hence

\[
\bigl|\varphi(t)\bigr|
\le
2L\,\|F\|_{C^2(L)}\,\min\bigl(1,t^{-2}\bigr)
\quad(t>0).
\tag{φ}
\]

---

## 4. Digamma density majorant

**Correction.** The previous asymptotic omitted the constant \(-\log\pi\),
and an asymptotic plus sampled compact values did not establish a global bound.
The correct asymptotic is \(\Psi(t)=\log(t/(2\pi))+O(t^{-2})\).
It is not used to choose a cutoff in the following proof.

**Lemma 3.** For every \(t\ge0\),
\[
 |\Psi(t)|\le \log(t+2)+6. \tag{Ψ★}
\]

*Proof.* Put \(a=1/4\) and \(y=t/2\). The convergent digamma series gives
\[
 \operatorname{Re}\psi(a+iy)
 =-\gamma-\frac{a}{a^2+y^2}
  +\sum_{n\ge1}\left(\frac1n-\frac{n+a}{(n+a)^2+y^2}\right).
\]
The series identity is the only special-function import used here:
[NIST DLMF, equation 5.7.6](https://dlmf.nist.gov/5.7.E6).

Each summand is nonnegative. Hence
\(\Psi(t)\ge-\gamma-4-\log\pi>-(6+\log2)\), using
\(0<\gamma<1\), \(\pi<4\), and \(\log2<1\).
For the upper bound let \(m=\lceil\max(1,y)\rceil\). The first \(m\)
summands are at most \(H_m\le1+\log m\). For \(n>m\),
\[
 \frac1n-\frac{n+a}{(n+a)^2+y^2}
 =\frac{a}{n(n+a)}+
   \frac{y^2}{(n+a)((n+a)^2+y^2)}
 \le\frac{a}{n^2}+\frac{y^2}{n^3}.
\]
Integral comparison bounds the remaining sum by
\(a/m+y^2/(2m^2)\le3/4\). Since \(m\le y+1\), dropping the negative
initial terms gives
\[
 \Psi(t)\le\tfrac74+\log(y+1)-\log\pi
 \le\log(t+2)+6.
\]
The lower bound above is at least \(-[\log(t+2)+6]\). This proves (Ψ★)
without assuming RH or treating a numerical grid as a supremum. \(\square\)

---

## 5. Archimedean term

\[
\bigl|W_\infty(F)\bigr|
\le
\frac1\pi\int_0^\infty\bigl|\varphi(t)\bigr|\,\bigl|\Psi(t)\bigr|\,dt
\le
\frac{2L}{\pi}\,\|F\|_{C^2(L)}
\int_0^\infty\min(1,t^{-2})\,\bigl(\log(t+2)+6\bigr)\,dt
\le
\frac{2L}{\pi}I_\Psi\,\|F\|_{C^2(L)}.
\tag{W}
\]

**Evaluation of \(I_\Psi\).**

\[
\int_0^1\bigl(\log(t+2)+6\bigr)\,dt
=
\bigl[(t+2)\log(t+2)-t+6t\bigr]_0^1
=
3\log 3-1+6-2\log 2
=
3\log 3-2\log 2+5.
\]

For the tail use \(\log(t+2)\le\log(3t)=\log 3+\log t\) (\(t\ge 1\)):

\[
\int_1^\infty t^{-2}\bigl(\log(t+2)+6\bigr)\,dt
\le
\int_1^\infty t^{-2}(\log t+\log 3+6)\,dt
=
\underbrace{\int_1^\infty t^{-2}\log t\,dt}_{=1}
+
(\log 3+6)\underbrace{\int_1^\infty t^{-2}\,dt}_{=1}
=
7+\log 3.
\]

(Equality form used in the box: replace the inequality by the exact split
\(\int_1^\infty t^{-2}(\log(t+2)+6)\,dt\), which is finite and \(\le 7+\log 3\);
we **define** \(I_\Psi\) via the closed upper bound

\[
I_\Psi
:=
(3\log 3-2\log 2+5)+(7+\log 3)
=
4\log 3-2\log 2+12,
\]

which is rigorous for (W).)

---

## 6. Assembly

Add (P)+(A)+(W):

\[
\bigl|T(F)\bigr|
\le
\Bigl(
8\sinh\tfrac{L}{2}
+
2S(L)
+
\frac{2L}{\pi}I_\Psi
\Bigr)
\|F\|_{C^2(L)}
=
C(L)\,\|F\|_{C^2(L)}.
\]

**Corollary (B1c).** On each fixed \(N\), \(W_N=T\) is continuous on
\(\mathcal{A}_N\subset\mathcal{V}_{\log N}\) for \(\|\,\cdot\,\|_{C^2(\log N)}\), with
modulus \(C(\log N)\).

**Support-growth caveat.** The constant depends on \(L\). For errors supported
in \([-L_j,L_j]\), convergence requires
\(C(L_j)\|F_j-F\|_{C^2(L_j)}\to0\); uniform \(C^2\) bounds alone do not give it.

---

## 7. Numerical values and their boundary

**WITHDRAWN:** the previous table of approximate \(S(L)\) and \(C(L)\)
values was not bound to a checked computation of the displayed finite sum.
The exact formulas in §§0–6 are controlling. No replacement decimal table is
certified by this proof edit. The Cycle 28 sampled ratios are experimental
checks only; they are neither needed for Lemma 3 nor proofs of a supremum.

## 8. Claims

| ID | Claim | Status |
|----|-------|--------|
| SL-01 | \(|T(F)|\le C(L)\|F\|_{C^2(L)}\) | PROOF_CANDIDATE, analytic derivation §§0–6 |
| SL-01-Ψ | Global bound (Ψ★), constant 6 | PROOF_CANDIDATE, series proof §4 |
| CP-04a | Corrected fixed-support \(H^s\) continuity, \(s>1/2\) | PROOF_CANDIDATE, §11 |
| CP-04b | Weighted Fourier norm and convolution estimate | PROOF_CANDIDATE, §12; no Besov identification |
| CP-04c | Whole-space evaluation threshold | PROOF_CANDIDATE, §13; not a density theorem |

None of these analytic proofs is formalized by the repository's arithmetic
Lean threshold predicates, and continuity is not positivity or RH.

## 9. Remaining approximation obligation

A spline approximation theorem must specify its generator class, support,
norm, and refinements. The claimed real-even-square density in the whole
positive-type slice is **REFUTED** by the fixed-support counterexample in
`a_n_controlling_definition.md` §§9–10. A separate density theorem within
a correctly specified square subclass remains an independent obligation.

## 10. Historical status correction

The earlier Cycle 42 interval table used the wrong Fourier normalization and
is withdrawn as an enclosure of the constants defined below. A new numerical
receipt must enclose these corrected formulas, with its own tail and rounding
bounds; replacing the prose constants does not validate an old receipt.

## 11. Fixed-support \(H^s\) continuity (CP-04a / CP-SL01-HS)

Fix \(L>0\), \(s>1/2\), and even real \(F\in H^s(\mathbb R)\) supported
in \([-L,L]\). Use the explicit normalization
\[
 \|F\|_{H^s}^2=\frac1{2\pi}\int_{\mathbb R}(1+t^2)^s|\varphi(t)|^2\,dt.
\]
Fourier inversion and Cauchy–Schwarz give
\[
 \|F\|_\infty\le\kappa_s\|F\|_{H^s},\qquad
 \kappa_s=\left(\frac1{2\pi}\int_{\mathbb R}(1+t^2)^{-s}\,dt\right)^{1/2}
 =\left(\frac{\sqrt\pi\,\Gamma(s-1/2)}{2\pi\,\Gamma(s)}\right)^{1/2}.
\]
Define
\[
 J_s=\left(\int_0^\infty(1+t^2)^{-s}[\log(t+2)+6]^2\,dt\right)^{1/2}<\infty.
\]
Evenness gives \(\int_0^\infty(1+t^2)^s|\varphi(t)|^2dt
=\pi\|F\|_{H^s}^2\). Hence the archimedean term satisfies
\[
 |W_\infty(F)|\le\frac{J_s}{\sqrt\pi}\|F\|_{H^s},
\]
and the pole and finite arithmetic estimates in §§1–2 yield
\[
 \boxed{C_s(L)=\bigl(8\sinh(L/2)+2S(L)\bigr)\kappa_s+rac{J_s}{\sqrt\pi}},
 \qquad |T(F)|\le C_s(L)\|F\|_{H^s}.
\]
This defines a continuous arithmetic-plus-archimedean functional on the
fixed-support carrier. It does not by itself prove a contour-shift identity
or absolute zero-sum convergence for every element of that \(H^s\) carrier.
Those are separate admissibility questions (CP-07).

**Normalization correction:** the former prefactors \(1/(2\pi)\) in
\(\kappa_s\) and \(1/\pi\) multiplying \(J_s\) were too small for this
norm. At \(s=1\), for example, the corrected \(\kappa_1=1/\sqrt2\).

## 12. Generator topology: the identity actually proved (CP-04b)

For an autocorrelation \(F=g*\widetilde g\), with
\(\widetilde g(x)=\overline{g(-x)}\), define explicitly
\[
 \|g\|_{g,s}:=\left(\int_{\mathbb R}(1+t^2)^s|\widehat g(t)|^4dt\right)^{1/4}.
\]
On the real axis \(\widehat F=|\widehat g|^2\), so
\[
 \|g*\widetilde g\|_{H^s}=\frac1{\sqrt{2\pi}}\|g\|_{g,s}^2.
\]
The elementary inequality
\(\big||u|^2-|v|^2\big|\le(|u|+|v|)|u-v|\), followed by weighted
Hölder, proves
\[
 \|g_1*\widetilde g_1-g_2*\widetilde g_2\|_{H^s}
 \le\frac{\|g_1\|_{g,s}+\|g_2\|_{g,s}}{\sqrt{2\pi}}
       \|g_1-g_2\|_{g,s}.
\]
For real even generators this specializes to \(g*g\). It does not assert
that every positive-type function has such a real even generator.

**WITHDRAWN:** identification of this weighted Fourier \(L^4\) norm with
\(B_{2,4}^{s/2}\), and the assertion that compact support alone makes
\(H^{s/2}\) approximation control it. Neither was established. A spline
density argument must directly control the displayed norm, or supply and
prove an appropriate embedding; a label is not that proof.

## 13. Evaluation threshold is not a density theorem (CP-04c)

On whole-space \(H^s(\mathbb R)\), derivative evaluation of order \(k\)
has a bounded extension exactly for \(s>k+1/2\). With the norm above,
\[
 |f^{(k)}(0)|\le\frac1{\sqrt{2\pi}}
  \left(\int_{\mathbb R}t^{2k}(1+t^2)^{-s}dt\right)^{1/2}\|f\|_{H^s}.
\]
For the converse put
\(I_R=\int_{1\le|t|\le R}t^{2k}(1+t^2)^{-s}dt\), and choose a function
whose Fourier transform is \((it)^k(1+t^2)^{-s}\) on that band and zero
elsewhere (the inverse transform uses \(e^{-itx}\)). Its norm squared and
its \(k\)-th derivative at zero both equal \(I_R/(2\pi)\).
After normalizing the norm to one, the evaluation is
\(\sqrt{I_R/(2\pi)}\), which diverges when \(s\le k+1/2\).
These functions have finite spectral support, so differentiation under the
Fourier integral is justified. This proves unboundedness, including the
endpoint, without inferring it merely from a failed upper-bound estimate.

For \(k=2\), the threshold is \(5/2\). **WITHDRAWN:** the conclusion that
this fact completely dissolves the origin-jet obstruction or establishes
spline density below \(5/2\). Unbounded evaluation on the whole carrier
neither constructs fixed-support spline approximants nor controls the
nonlinear image of a restricted generator family. In particular it cannot
remove the independent complex-zero obstruction to real-even-square
approximation in `a_n_controlling_definition.md`.

The Lean module `SobolevEmbeddingCutoff.lean` proves arithmetic facts about
predicates defined by inequalities in a natural-number parameter; it does
not implement the analytic spaces, Fourier argument, or spline density here.
