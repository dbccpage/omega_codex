# Analytic \(C_\varphi\) bound for Recipe A cubic B-splines

**AuthorityEffect:** None  
**Cycle:** 008  
**Status:** DEFINED (closed-form bound; replaces grid-max \(C_\varphi\) in arch tail)

## 1. Cardinal cubic B-spline Fourier transform

Let \(B_3\) be the centered cubic B-spline of §`src/bspline_basis.py`:

\[
B_3(u)=
\begin{cases}
\tfrac23-u^2+\tfrac12|u|^3, & |u|\le 1,\\
\tfrac16(2-|u|)^3, & 1\le|u|\le 2,\\
0, & |u|\ge 2,
\end{cases}
\qquad\int_{\mathbb{R}}B_3=1.
\]

**Lemma 1 (sinc\(^4\) transform).** For all \(\omega\in\mathbb{R}\),

\[
\int_{-\infty}^{\infty} B_3(u)\cos(\omega u)\,du
=
\Bigl(\operatorname{sinc}\tfrac{\omega}{2}\Bigr)^4,
\qquad
\operatorname{sinc}\theta:=\begin{cases}1,&\theta=0,\\ \sin\theta/\theta,&\theta\neq 0.\end{cases}
\]

*Proof sketch.* \(B_3= \mathbf{1}_{[-1/2,1/2]}^{\ast 4}\) (four-fold convolution of the unit-indicator of length 1), up to the standard centering of the cardinal cubic spline; the FT of \(\mathbf{1}_{[-1/2,1/2]}\) is \(\operatorname{sinc}(\omega/2)\), and convolution becomes a product. Direct numerical check in playpen: relative error \(<10^{-14}\) on a \(\omega\)-sample (Cycle 8 script). ∎

## 2. Scaled even basis functions

Recipe A (\(N=5\), \(M=2\)): \(L_g=\tfrac12\log 5\), mesh \(h=L_g/(M+4)=L_g/6\),

\[
h=\frac{\log 5}{12}.
\]

For \(x>0\), a one-sided scaled lobe is \(B_3\bigl((x-c)/h\bigr)\). Its cosine transform satisfies

\[
\Bigl|\int_{0}^{\infty} B_3\Bigl(\frac{x-c}{h}\Bigr)\cos(tx)\,dx\Bigr|
\le
h\Bigl|\operatorname{sinc}\tfrac{th}{2}\Bigr|^4,
\]

by the shift theorem (modulus invariant) and Lemma 1.

The playpen basis function is the **even** extension \(\psi_k(x)=B_3\bigl((|x|-c_k)/h\bigr)\). Hence

\[
\bigl|\widehat{\psi_k}^{\cos}(t)\bigr|
=
\Bigl|\int_{-L_g}^{L_g}\psi_k(x)\cos(tx)\,dx\Bigr|
\le
2h\Bigl|\operatorname{sinc}\tfrac{th}{2}\Bigr|^4.
\tag{★}
\]

(The factor \(2\) is the triangle inequality on the two half-lines; both endpoints have full two-sided \(B_3\) support inside \([-L_g,L_g]\) by the \(2h\)-margin construction, so no truncation of \(B_3\).)

## 3. Span bound

For \(g=\sum_{k=0}^{M} b_k\psi_k\),

\[
\bigl|\hat g_{\cos}(t)\bigr|
\le
\|b\|_1\cdot 2h\Bigl|\operatorname{sinc}\tfrac{th}{2}\Bigr|^4.
\]

Thus

\[
\varphi(t)t^4
=
\hat g_{\cos}(t)^2\,t^4
\le
\|b\|_1^2\cdot 4h^2\Bigl|\operatorname{sinc}\tfrac{th}{2}\Bigr|^8 t^4.
\]

## 4. Closed-form \(C_\varphi\) for \(t\ge t_0\)

Set \(z=th/2\). Then \(t=2z/h\) and

\[
4h^2\Bigl|\frac{\sin z}{z}\Bigr|^8 t^4
=
\frac{64}{h^2}\cdot\frac{\sin^8 z}{z^4}
\le
\frac{64}{h^2 z^4},
\]

using \(|\sin z|\le 1\). For all \(t\ge t_0>0\), one has \(z\ge z_0:=t_0 h/2\), hence

\[
\boxed{
C_\varphi(b;t_0)
:=
\sup_{t\ge t_0}\varphi(t)t^4
\le
\|b\|_1^2\cdot\frac{64}{h^2 z_0^4}
=
\|b\|_1^2\cdot\frac{64}{h^2\bigl(t_0 h/2\bigr)^4}
=
\|b\|_1^2\cdot\frac{1024}{t_0^4 h^6}.
}
\tag{Cφ}
\]

**Specialization** (\(t_0=40\), \(h=\log 5/12\)):

\[
\frac{1024}{40^4 h^6}
=
\frac{1024}{2\,560\,000\cdot h^6}
\approx 68.723.
\]

Polarization directions for the Gram use \(\|b\|_1\le 2\) (namely \(e_j\) and \(e_j+e_k\)):

\[
C_\varphi^{\mathrm{pol}}
\le
4\cdot\frac{1024}{40^4 h^6}
\approx 274.892.
\]

## 5. Archimedean tail with analytic \(C_\varphi\)

As in Cycle 7, for \(T\ge t_0\ge 7\) and \(C_0=2\),

\[
|R_T|
\le
\frac{C_\varphi}{\pi}\int_T^\infty\frac{\log t+C_0}{t^4}\,dt
\le
\frac{C_\varphi}{\pi}\cdot\frac{\log T+C_0+\tfrac13}{3T^3}.
\]

With \(C_\varphi=C_\varphi^{\mathrm{pol}}\) and \(T=400\):

\[
\delta_T
\le
\frac{274.892}{\pi}\cdot\frac{\log 400+2+\tfrac13}{3\cdot 400^3}
\approx 3.794\times 10^{-6}.
\]

(No grid-max of \(\varphi t^4\). The factor \(|\sin z|\le 1\) is crude versus the oscillatory envelope \(\sup|\operatorname{sinc}|^8\), which samples near \(\approx 30\) for \(\|b\|_1=2\); the closed form prefers a fully elementary majorant.)

## 6. Updated residual budget (Cycle 8)

Reusing Cycle-7 fine/coarse matrices (\(\delta_{\mathrm{grid}}\approx 3.889\times 10^{-7}\), \(\lambda_{\min}(G_h)\approx 1.4708\times 10^{-4}\), \(d=3\)):

| piece | value |
|-------|-------|
| \(\delta_{\mathrm{grid}}\) | \(3.889\times 10^{-7}\) |
| \(\delta_T\) (analytic \(C_\varphi\)) | \(3.794\times 10^{-6}\) |
| \(\delta_{\mathrm{rnd}}\) | \(\lesssim 10^{-14}\) |
| \(\delta\) | \(\approx 4.183\times 10^{-6}\) |
| \(\varepsilon=d\delta\) | \(\approx 1.255\times 10^{-5}\) |
| enclosure | \([1.345\times 10^{-4},\; 1.596\times 10^{-4}]\) |

**Lower bound \(>0\):** semi-rigorous PSD certificate **survives** replacement of grid-max \(C_\varphi\) by (Cφ).

## 7. Remaining formal gaps

1. Lemma 1 cited as standard cardinal-spline FT (or completed as elementary Fourier exercise); playpen checks to \(10^{-14}\) but is not a formal proof package.  
2. \(\delta_{\mathrm{grid}}\) still comparative (fine vs coarse), not an a priori trapezoid constant.  
3. \(\log p\) and digamma still float/mpmath, not Arb.  
4. Factor \(2\) in (★) is triangle-inequality sharp only in modulus; acceptable for upper bounds.

## 8. Fence

Finite-dimensional Recipe A PSD under a residual budget is **not** RH.
