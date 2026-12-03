# Archimedean term \(W_\infty(F)\) in playpen Fourier convention

**AuthorityEffect:** None  
**Status:** DEFINED + EXPERIMENTAL (float64 spectral quadrature; not interval-certified)  
**Cycle:** 002  
**Obligation:** QA-03 / A01

## 1. Fourier convention (playpen, fixed)

\[
\widehat{F}(s)=\int_{-\infty}^{\infty} F(x)\,e^{(s-1/2)x}\,dx.
\]

On the critical line \(s=\tfrac12+it\),

\[
\varphi(t):=\widehat{F}\bigl(\tfrac12+it\bigr)=\int_{-\infty}^{\infty} F(x)\,e^{itx}\,dx.
\]

For real even \(F\), \(\varphi\) is real and even:

\[
\varphi(t)=2\int_{0}^{\infty} F(x)\cos(tx)\,dx.
\]

## 2. Explicit formula side used here

Guinand–Weil form matching this \(\varphi\), with the sufficient-class and
primary-source normalization check in §2.1:

\[
\Phi(1)+\Phi(0)-\sum_{\rho}\Phi(\rho)
=
\sum_{p,m}\frac{\log p}{p^{m/2}}\bigl(F(\log p^{m})+F(-\log p^{m})\bigr)
-
\frac{1}{2\pi}\int_{-\infty}^{\infty}\varphi(t)\,\Psi(t)\,dt,
\]

with \(\Phi(\tfrac12+it)=\varphi(t)\) and digamma density

\[
\Psi(t)=-\log\pi+\operatorname{Re}\psi\Bigl(\tfrac14+\tfrac{it}{2}\Bigr),
\qquad
\psi=\frac{\Gamma'}{\Gamma}.
\]

Rearrangement to the zero side (playpen master equation):

\[
\sum_{\rho}\widehat{F}(\rho)
=
\widehat{F}(0)+\widehat{F}(1)
-
\sum_{n\ge 2}\frac{\Lambda(n)}{\sqrt{n}}\bigl(F(\log n)+F(-\log n)\bigr)
+
W_\infty(F),
\]

where the **archimedean term** is

\[
\boxed{
W_\infty(F)
=
\frac{1}{2\pi}\int_{-\infty}^{\infty}
\varphi(t)\,\Psi(t)\,dt
=
\frac{1}{\pi}\int_{0}^{\infty}
\varphi(t)\,\Psi(t)\,dt
\quad(\varphi\text{ even}).
}
\]

### 2.1 Admissibility hypotheses: a sufficient class, not an H^s shortcut

**PR #204 withdrawal.** The former list equated bounded variation with
\(H^s\), \(s>1/2\), and replaced the full zero sum by critical-line
samples without assuming RH. Neither step was justified. The following
sufficient class includes the declared \(C_c^2\) slice and cubic-generator
convolutions; it does not identify every fixed-support \(H^s\) function
with this class.

Let \(F\in C_c^2(\mathbb R)\) be even and real, supported in \([-L,L]\).
Set \(q(u)=u^{-1/2}F(\log u)\), \(u>0\). In the Mellin convention
\(Mq(s)=\int_0^\infty q(u)u^sdu/u\), substitution \(u=e^x\) gives
\(Mq(s)=\widehat F(s)\).

The named import is Burnol's theorem for the class \((E)\), in
[The explicit formula in simple terms, “A convolution algebra”](https://arxiv.org/html/math/9810169).
Its hypotheses are continuity, weighted bounded total variation for some
positive decay exponent, and log-weighted integrability of the Mellin
transform on each vertical line in the indicated strip. Here:

1. \(q\) is \(C^2\), supported in the compact interval \([e^{-L},e^L]\)
   away from zero. Multiplication by the stated weights preserves bounded
   variation; the midpoint convention at jumps is automatic.
2. For every bounded interval of \(\beta\), let
   \(H_\beta(x)=e^{(\beta-1/2)x}F(x)\). Twice integrating by parts gives
   \[
    |\widehat F(\beta+it)|\le |t|^{-2}\|H_\beta''\|_1\quad(t\ne0),
    \qquad |\widehat F(\beta+it)|\le\|H_\beta\|_1.
   \]
   Both norms are uniformly bounded in \(\beta\) on that interval.
   Thus the required log-weighted line integrals converge absolutely.
3. The same estimate is uniform on \(0\le\beta\le1\). Together with
   the classical zero-count bound \(N(T)=O(T\log(T+2))\), it proves
   \(\sum_\rho|\widehat F(\rho)|<\infty\). No zero is moved to the
   critical line in this argument.

To check the normalization, Burnol's transpose
\(q^\tau(u)=u^{-1}q(1/u)\) replaces \(F(x)\) by \(F(-x)\).
His prime term is precisely the sum in §2. His archimedean contour term
uses \(-L_r'/L_r\), where \(L_r(s)=\pi^{-s/2}\Gamma(s/2)\).
On \(s=1/2+it\), pair \(t\) and \(-t\) and use
\(\operatorname{Re}(L_r'/L_r)=\Psi(t)/2\): that contour term is
\(-W_\infty(F)\). Rearranging gives exactly the displayed master equation.
This is a classical import plus a written hypothesis/convention check,
not a Lean theorem and not numerical proof of the explicit formula.

**Remaining CP-07 scope.** The continuity estimate for the arithmetic-plus-
archimedean expression on fixed-support \(H^s\), \(s>1/2\), is separate.
No claim here establishes the same absolute zero-sum identity for every
member of that larger carrier from the Sobolev hypothesis alone.

**RH dependency.** Only under RH may the full sum above be written using
\(\rho=1/2+i\gamma\) with real \(\gamma\). For real even positive-type
\(F\), this then yields nonnegative summands. A computation using known
critical-line zeros is not an unconditional sum over all zeros.

## 3. Digamma density

\[
\Psi(t)=\operatorname{Re}\psi\Bigl(\tfrac14+\tfrac{it}{2}\Bigr)-\log\pi.
\]

Asymptotics: \(\Psi(t)=\log(|t|/(2\pi))+O(|t|^{-2})\) as \(|t|\to\infty\).
The former formula omitted \(-\log\pi\). Absolute convergence follows when
\(\varphi(t)=O((1+|t|)^{-1-\delta})\); a global majorant is proved in
`t_continuity_modulus.md` §4.

At \(t=0\): \(\Psi(0)=\psi(1/4)-\log\pi\approx -5.37218<0\).

## 4. Compact-support computational form

If \(\operatorname{supp} F\subset[-L,L]\) and \(F\) is even Lipschitz (hat-basis convolutions),

\[
\varphi(t)=2\int_{0}^{L} F(x)\cos(tx)\,dx,
\]

and

\[
W_\infty(F)=\frac{2}{\pi}\int_{0}^{T_{\mathrm{cut}}}
\Psi(t)\Bigl(\int_{0}^{L} F(x)\cos(tx)\,dx\Bigr)\,dt
+R(T_{\mathrm{cut}}),
\]

with tail \(|R(T)|\ll \int_{T}^{\infty}(\log t)\,|\varphi(t)|\,dt\). For piecewise-linear \(F\), \(\varphi(t)=O(t^{-2})\), so \(R(T)=O((\log T)/T)\).

**Playpen implementation:** trapezoid / scipy quadrature on \(t\in[0,T]\) with \(T\) large (default \(T=200\)–\(400\)), digamma via `mpmath.digamma`. Exactness: **float64 / high-dps float, not a validated enclosure** (QA-04 remains open).

## 5. Real-line (sinh) companion — status

A classical equivalent form for sufficiently regular even \(F\) is of the shape

\[
W_\infty(F)
=
\int_{0}^{\infty} K(x)\bigl(F(0)-F(x)\bigr)\,dx
-
c\,F(0),
\]

with \(K\) built from \(1/\sinh(x/2)\) (or \(e^{-x/2}/(1-e^{-x})\)) and \(c\in\tfrac12(\gamma+\log(4\pi))\) up to convention.  
**Cycle 2 does not freeze a sinh kernel** as primary: the displayed schematic
kernel is not an exact formula for use in a certificate. The spectral
normalization is checked in §2.1; a different real-line representation needs
its own exact kernel and constants. Interval arithmetic alone would not
prove that analytic identity.

## 6. Quadratic form on the convolution model

With real even generators \(\psi_j\), \(g=\sum_j b_j\psi_j\), and
\(F=g*g\) (additive convolution), \(W_\infty(F)\) is a quadratic form

\[
W_\infty(F_b)=b^\top G^\infty b.
\]

Assemble \(G^\infty\) by polarization:

\[
G^\infty_{jk}
=
\tfrac12\bigl(W_\infty(F_{e_j+e_k})-W_\infty(F_{e_j})-W_\infty(F_{e_k})\bigr).
\]

Full finite matrix (still **not** continuum \(T\)):

\[
G_N = H_N + G^\infty,
\qquad
H_N = G^{0}+G^{1}-G^{\mathrm{arith}}
\quad\text{(Cycle 1 residual)}.
\]

\[
W_N(F_b)=b^\top G_N b.
\]

## 7. Fences

1. \(G_N\succeq 0\) at one \(N\) does **not** imply RH.  
2. Float64 \(\lambda_{\min}(G_N)>0\) is **EXPERIMENTAL**, not a certificate.  
3. Omitting the archimedean tail \(R(T)\) can flip deep eigenvalues (cf. archimedean tail-order phenomena in finite Galerkin models); for \(N=5,M=2\) scales are \(O(10^{-2})\) and \(T\sim 400\) is ample for sign diagnostics, not for proof.

## 8. References

- J.-F. Burnol, [The explicit formula in simple terms](https://arxiv.org/html/math/9810169),
  sections “The explicit formula: classical approach” and “A convolution algebra”.
- [NIST DLMF §5.7](https://dlmf.nist.gov/5.7.E6), digamma series used in the
  independent majorant proof in `t_continuity_modulus.md`.
