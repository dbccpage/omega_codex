# Exact \(\hat g(0),\hat g(1)\) for even cubic B-spline Recipe A basis

**AuthorityEffect:** None  
**Cycle:** 017  
**Status:** DEFINED (closed form; float-verified; kills \(E_{01}\))

## 1. Setup

Even cubic basis (margin construction): \(h=L/(M+4)\), \(c_k=(k+2)h\),

\[
\psi_k(x)=B_3\Bigl(\frac{|x|-c_k}{h}\Bigr),\qquad |x|\le L,
\]

with full \(B_3\)-support of each lobe inside \([0,L]\) (and even extension). Fourier convention:

\[
\hat g(s)=\int_{-L}^{L} g(x)\,e^{(s-1/2)x}\,dx.
\]

## 2. Lemma (analytic continuation of the cosine transform)

**Lemma 1 (Cycle 8).** \(\displaystyle\int_{\mathbb{R}} B_3(u)\cos(\zeta u)\,du=\bigl(\operatorname{sinc}\tfrac{\zeta}{2}\bigr)^4\).

**Corollary (cosh / sinhc).** For all real \(\omega\),

\[
\int_{\mathbb{R}} B_3(u)\cosh(\omega u)\,du
=
\Bigl(\operatorname{sinhc}\tfrac{\omega}{2}\Bigr)^4,
\qquad
\operatorname{sinhc}z:=\begin{cases}1,&z=0,\\ \sinh z/z,&z\neq 0.\end{cases}
\]

*Proof.* Substitute \(\zeta=-i\omega\) in Lemma 1: \(\cos((-i\omega)u)=\cosh(\omega u)\) and
\(\operatorname{sinc}((-i\omega)/2)=\operatorname{sinhc}(\omega/2)\). Analytic continuation is entire. ∎

## 3. Proposition (exact Mellin–Fourier of \(\psi_k\))

**Proposition.** For every \(s\in\mathbb{C}\) and each basis index \(k\), with \(a=s-\tfrac12\),

\[
\boxed{
\widehat{\psi_k}(s)
=
2h\,\cosh(a\,c_k)\,
\Bigl(\operatorname{sinhc}\tfrac{a h}{2}\Bigr)^4.
}
\tag{P}
\]

*Proof.* Write

\[
\widehat{\psi_k}(s)
=
\int_{c_k-2h}^{c_k+2h} B_3\Bigl(\frac{x-c_k}{h}\Bigr)e^{ax}\,dx
+
\int_{-(c_k+2h)}^{-(c_k-2h)} B_3\Bigl(\frac{|x|-c_k}{h}\Bigr)e^{ax}\,dx.
\]

The second integral equals \(\int B_3((y-c_k)/h)\,e^{-ay}\,dy\). Sum:

\[
\int_{c-2h}^{c+2h} B_3\Bigl(\frac{x-c}{h}\Bigr)\,2\cosh(ax)\,dx.
\]

Substitute \(u=(x-c)/h\):

\[
2h\int_{-2}^{2} B_3(u)\cosh\bigl(a(c+hu)\bigr)\,du
=
2h\cosh(ac)\int B_3\cosh(ahu)\,du
+
2h\sinh(ac)\int B_3\sinh(ahu)\,du.
\]

The sinh integral vanishes (\(B_3\) even, \(\sinh\) odd). Corollary gives the claim. ∎

**Special case \(s\in\{0,1\}\)** (\(a=\mp\tfrac12\)):

\[
\widehat{\psi_k}(0)
=
\widehat{\psi_k}(1)
=
2h\,\cosh\bigl(\tfrac{c_k}{2}\bigr)\,
\Bigl(\operatorname{sinhc}\tfrac{h}{4}\Bigr)^4.
\tag{P01}
\]

Hence for \(g=\sum b_k\psi_k\) (even),

\[
\hat g(0)=\hat g(1)
=
\Bigl(\operatorname{sinhc}\tfrac{h}{4}\Bigr)^4
\sum_k b_k\cdot 2h\cosh\bigl(\tfrac{c_k}{2}\bigr),
\qquad
2\hat g(0)\hat g(1)=2\bigl[\hat g(0)\bigr]^2.
\]

Consistency: (P) at pure imaginary \(a=it\) recovers the exact cosine formula
\(2h\cos(tc)\operatorname{sinc}^4(th/2)\) used for \(W_\infty\).

## 4. Consequence for assembly majorants

When poles use (P01), the **spatial trap error \(E_{01}\) is identically zero**
(no quadrature). The MAJ-N64 budget collapses to

\[
E_T=E_{\mathrm{arith}}+E_{W_\infty}^{\mathrm{split}}.
\]

## 5. Float verification (Cycle 17)

Against trapezoid with \(n_x=50001\) on all polarization directions (\(N=64,M=3\)):

\[
\max\frac{|\hat g_{\mathrm{exact}}-\hat g_{\mathrm{trap}}|}{|\hat g_{\mathrm{exact}}|}
\le 6\times 10^{-16},
\qquad
\max\bigl|\hat g(0)-\hat g(1)\bigr|_{\mathrm{exact}}=0.
\]

## 6. Updated schedule vs \(\tau\approx 6.41\times 10^{-8}\)

| quantity | C16 (with \(E_{01}\)) | C17 (\(E_{01}=0\)) |
|----------|----------------------|---------------------|
| \(n_x\) for spatial \(\le\tau/2\) | \(\sim 1.18\times 10^{6}\) | \(\sim 8.97\times 10^{5}\) (arith only) |
| \(n_t\) for \(E_W\le\tau/2\) | \(\sim 1.63\times 10^{7}\) | \(\sim 1.63\times 10^{7}\) (unchanged) |
| \(n_x\) Weyl \(\varepsilon\le\tau\) | \(\sim 4.1\times 10^{6}\) | \(\sim 3.1\times 10^{6}\) |
| \(n_t\) Weyl | \(\sim 7.3\times 10^{7}\) | \(\sim 7.3\times 10^{7}\) |
| Ultra \(E_{\mathrm{arith}}\) (\(n_x=5000\)) | — | \(\sim 1.03\times 10^{-3}\gg\tau\) |

**Reduction factor on \(n_x\):** \(\approx 1.32\times\) only — \(E_{\mathrm{arith}}\) already dominated C16 spatial error.  
Ultra grids remain **inconclusive** for sign certification.

## 7. Claims

- **POLE-01:** Formula (P)–(P01) — **PROOF_CANDIDATE** (elementary FT + parity; float-checked).  
- **POLE-02:** \(E_{01}=0\) when poles use (P01) — **DEFINED**.  
- Not RH.
