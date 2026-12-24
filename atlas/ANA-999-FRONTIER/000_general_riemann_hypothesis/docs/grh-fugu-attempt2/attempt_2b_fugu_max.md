No non-circular proof of full Dirichlet GRH is obtained by these two routes. Below are the strongest unconditional facts I can prove from the two mechanisms, followed by the exact symbolic obstructions. I do not use the refuted Attempt 1B derivative-cancellation claim.

---

## Mechanism 1: character-group positive prime kernel

Let \(\chi \bmod q\) be any Dirichlet character. Let \(\chi^0\) denote the principal character modulo \(q\), and for \(l\in\mathbb Z\) put \(\psi_l=\chi^l\) with \(\psi_{-l}=\overline{\chi}^{\,l}\). Let
\[
P(\theta)=\sum_{l=-K}^{K} c_l e^{il\theta}\ge 0,\qquad c_0>0,
\]
and by Fejér–Riesz write \(P(\theta)=|Q(e^{i\theta})|^2\) with
\[
Q(z)=\sum_{k=1}^{K} b_k z^k
\]
(we may multiply by a power of \(z\) without changing \(P\) on \(|z|=1\), so \(Q(0)=0\)). Put
\[
c_l=\sum_{j-k=l} b_j\overline{b_k}.
\]
Define
\[
\mathcal K_{\chi,t,Q}(u)
:=\sum_{n\ge 2}\frac{\Lambda(n)}{\sqrt n}\,
|Q(\chi(n)n^{-it})|^2G(u-\log n).
\]

### Theorem 1.1 (unconditional positivity and exact Laplace transform)

For every \(u\in\mathbb R\),
\[
\mathcal K_{\chi,t,Q}(u)\ge 0.
\]
Its bilateral Laplace transform
\[
\widehat{\mathcal K}(s)=\int_{\mathbb R}\mathcal K_{\chi,t,Q}(u)e^{-su}\,du
\]
is, meromorphically,
\[
\boxed{
\widehat{\mathcal K}(s)
=e^{s^2}\sum_{l=-K}^{K} c_l
\left[-\frac{L'}{L}\!\left(s+\frac12+itl,\psi_l\right)\right].
}
\]
Equivalently, with
\[
I_y(u):=\int_1^\infty G(u-\log x)x^{-1/2-iy}\,dx,
\]
and
\[
D_{\psi,y}(u):=
\sum_{n\ge2}\frac{\psi(n)\Lambda(n)}{\sqrt n}n^{-iy}G(u-\log n)
-\mathbf 1_{\psi=\chi^0}I_y(u),
\]
one has the exact identity
\[
\boxed{
\mathcal K_{\chi,t,Q}(u)
=
\sum_{l=-K}^{K} c_l\,D_{\psi_l, tl}(u)
+
\sum_{\substack{-K\le l\le K\\ \psi_l=\chi^0}} c_l\,I_{tl}(u).
}
\]
The pole of \(-L'/L(z,\psi_l)\) at \(z=1\) occurs only when \(\psi_l=\chi^0\); in the \(s\)-variable it is at
\[
s_l=\frac12-itl,
\]
with raw-kernel residue \(c_l e^{s_l^2}\). For \(t=0\) all these principal poles coalesce at \(s=1/2\).

### Theorem 1.2 (exact pole-vs-zero obstruction)

Let \(\chi\) have order \(d\). For \(t=0\), set
\[
S_P:=\sum_{l\in d\mathbb Z}c_l
=\frac1d\sum_{j=0}^{d-1}P\!\left(\frac{2\pi j}{d}\right)\ge 0.
\]
If \(S_P>0\), then
\[
\boxed{
\mathcal K_{\chi,0,Q}(u)
=S_P e^{1/4}e^{u/2}
+o(e^{u/2})\qquad (u\to+\infty).
}
\]
If \(S_P=0\), then \(P\) vanishes on all \(d\)-th roots of unity, and since \(Q(0)=0\), one has \(\mathcal K_{\chi,0,Q}\equiv 0\).

Now let \(\rho=\beta+i\gamma\) be a zero of some \(L(s,\psi_l)\) with \(\beta<1\). Its contribution to \(\mathcal K_{\chi,0,Q}\) has singularity in the \(s\)-variable at
\[
s_{\rho,l}=\rho-\frac12,
\qquad
\Re s_{\rho,l}=\beta-\frac12,
\]
so its size is
\[
O\!\left(e^{(\beta-1/2)u}\right)=o(e^{u/2}).
\]
The gap is exactly
\[
\boxed{
\Re s_{\text{principal pole}}=\frac12
>
\Re s_{\rho,l}=\beta-\frac12
\qquad\Longleftrightarrow\qquad
1-\beta>0.
}
\]
Thus for every finite nonnegative trigonometric polynomial \(P\), and every possible off-line zero with \(1/2<\beta<1\), the principal \(s=1/2\) pole is asymptotically strictly larger than the zero contribution. Therefore nonnegativity of \(\mathcal K_{\chi,t,Q}\) can never contradict a zero with \(\beta<1\). This is the exact barrier of Mechanism 1.

**Hard arrows supplied/failed.** Mechanism 1 supplies unconditional positivity of a prime-weighted character-group kernel. It does not supply a Hilbert-space conservation law, and it fails the second arrow: the positive principal pole at \(s=1/2\) dominates every possible off-line zero contribution with \(\beta<1\).

---

## Mechanism 2A: Maass–Selberg positivity on \(\Gamma_0(q)\backslash\mathbb H\)

The hyperbolic Laplacian \(\Delta\) is unconditionally self-adjoint on \(L^2(\Gamma_0(q)\backslash\mathbb H)\). For the Eisenstein series, the Maass–Selberg relation gives an exact nonnegative norm for the truncated Eisenstein series. For \(q=1\), with
\[
E(z,s)=y^s+\phi(s)y^{1-s}+\cdots,
\qquad
\phi(s)=\frac{\xi(2s-1)}{\xi(2s)},
\]
one has
\[
\|E^T(\cdot,s)\|^2\ge 0
\]
for all \(T>0\) and all \(s\) not at poles. On the unitary line,
\[
|\phi(1/2+it)|=1.
\]

For a zero \(\rho=\beta+i\gamma\) of \(\xi(s)\), i.e. of the relevant completed \(L\)-function, the scattering function has a pole at
\[
s_0=\frac{\rho}{2},
\]
and a zero at
\[
s_*=\frac{1+\rho}{2}.
\]
The formal Laplacian eigenvalue at the pole is
\[
\lambda_\rho
=s_0(1-s_0)
=\frac{\rho}{2}\left(1-\frac{\rho}{2}\right).
\]
Writing \(\rho=\beta+i\gamma\),
\[
\boxed{
\Im\lambda_\rho
=\frac{\gamma}{2}(1-\beta).
}
\]
In particular, even on the critical line \(\beta=1/2\), one gets
\[
\Im\lambda_\rho=\frac{\gamma}{4}\ne 0
\]
when \(\gamma\ne0\). So the pole \(\rho/2\) of \(E(z,s)\) never corresponds to a real eigenvalue of a self-adjoint operator, even under RH.

Near \(s=\rho/2\), if
\[
\phi(s)=\frac{r_\rho}{s-\rho/2}+O(1),
\]
then the Maass–Selberg norm has leading Laurent behavior
\[
\boxed{
\|E^T(\cdot,s)\|^2
\sim
\frac{|r_\rho|^2T^{1-\beta}}{(1-\beta)|s-\rho/2|^2}
\qquad (s\to \rho/2).
}
\]
Since a nontrivial zero satisfies \(\beta<1\), the coefficient is positive. Hence the pole produces a positive divergence, not a contradiction:
\[
\boxed{
\|E^T(\cdot,\rho/2)\|^2
\sim
\frac{|r_\rho|^2}{1-\beta}T^{1-\beta}
\longrightarrow+\infty.
}
\]
Thus \(E(\cdot,\rho/2)\notin L^2\). Similarly, for the zero \(s_*=(1+\rho)/2\) of \(\phi\), the boundary unitarity condition
\[
|\phi(1/2+it)|=1
\]
does not forbid zeros of the scattering matrix inside the right half-plane. A Blaschke-type factor can have \(|B|=1\) on the boundary and a zero inside. Therefore self-adjointness and Maass–Selberg positivity do not exclude an off-line zero; the off-line zero manifests as a resonance pole at \(\rho/2\) or as a zero of the scattering matrix at \((1+\rho)/2\), not as an \(L^2\) eigenvalue.

**Hard arrows supplied/failed.** Mechanism 2A supplies unconditional positivity/conservation. It fails the non-null zero-state arrow: the off-axis zero gives a non-\(L^2\) resonance, and the Maass–Selberg norm diverges positively at the pole.

---

## Mechanism 2B: twisted Beurling–Nyman unitarity and the missing completeness arrow

In \(L^2(\mathbb R_+,dx)\), the scaling group
\[
(U(u)f)(x)=e^{-u/2}f(e^{-u}x)
\]
is unconditionally unitary. Its Mellin transform on the critical line is diagonal:
\[
\widehat{U(u)f}(1/2+it)=e^{iut}\widehat f(1/2+it).
\]
So positivity and conservation are free.

For a nonprincipal character \(\chi\bmod q\), define
\[
h_\chi(x):=\sum_{1\le n\le 1/x}\chi(n)
\]
(with \(h_\chi(x)=0\) for \(x>1\)). Since the partial sums of a nonprincipal Dirichlet character are bounded, \(h_\chi\in L^2(0,\infty)\). For \(\Re s>1\),
\[
\mathcal M h_\chi(s)
:=\int_0^\infty h_\chi(x)x^{s-1}\,dx
=\frac{L(s,\chi)}{s}.
\]
Hence
\[
\mathcal M\bigl(h_\chi(k\,\cdot)\bigr)(s)
=k^{-s}\frac{L(s,\chi)}{s}.
\]
The target test function \(\mathbf 1_{(0,1]}\) has Mellin transform \(1/s\). Thus the twisted Nyman criterion is
\[
\boxed{
d_\chi:= 
\inf_{\substack{K<\infty\\ a_1,\dots,a_K}}
\left\|
\mathbf 1_{(0,1]}(x)
-\sum_{k=1}^{K}a_k h_\chi(kx)
\right\|_{L^2(0,\infty)}
=0.
}
\]
Equivalently, on \(\Re s=1/2\),
\[
\sum_{k=1}^{K}a_k k^{-s}
\longrightarrow \frac{1}{L(s,\chi)}.
\]
For principal \(\chi_0\) one uses the classical Nyman–Beurling family \(\{1/(kx)\}\) and the classical \(\zeta\)-criterion; for \(q>1\), \(L(s,\chi_0)=\zeta(s)\prod_{p\mid q}(1-p^{-s})\), and the finite Euler factors have no zeros in \(\Re s>1/2\). Imprimitive nonprincipal characters reduce to their primitive conductor in the same way.

The exact failed line is the density statement itself:
\[
\boxed{
d_\chi=0
\iff
\mathbf 1_{(0,1]}\in
\overline{\operatorname{span}}\{h_\chi(k\,\cdot):k\ge1\}.
}
\]
If \(d_\chi=0\), then \(1/L(s,\chi)\) is obtained as an \(H^2(\Re s>1/2)\) limit of Dirichlet polynomials. Consequently, if \(L(\rho,\chi)=0\) with \(\rho=\beta+i\gamma\) and \(\beta>1/2\), then \(1/L(s,\chi)\) has a pole at \(\rho\) inside the right half-plane, impossible for a limit of entire Dirichlet polynomials in \(H^2(\Re s>1/2)\). Thus an off-line zero is precisely an obstruction to the orthogonal projection onto the closed Nyman span. The unconditional unitary scaling gives only \(d_\chi\ge0\); it does not prove \(d_\chi=0\).

**Hard arrows supplied/failed.** Mechanism 2B supplies unconditional unitary/positive Hilbert-space conservation. It fails the completeness/non-null zero-state arrow: proving \(d_\chi=0\) is exactly the missing Beurling–Nyman approximation theorem, and an off-line zero creates a pole of \(1/L\) that escapes the \(H^2\)-closure of Dirichlet polynomials.

---

## Summary of exact obstructions

- **Mechanism 1 exact failed line:**
  \[
  \Re s_{\text{principal pole}}=\frac12
  >
  \Re s_{\rho}=\beta-\frac12
  \quad(\beta<1),
  \]
  so the positive pole at \(s=1/2\) dominates every possible off-line zero contribution. Nonnegative trigonometric polynomial optimization cannot force any fixed \(\beta<1\) to be excluded.

- **Mechanism 2A exact failed line:**
  \[
  \|E^T(\cdot,\rho/2)\|^2
  \sim \frac{|r_\rho|^2}{1-\beta}T^{1-\beta}
  \to+\infty,
  \]
  and
  \[
  \phi\!\left(\frac{1+\rho}{2}\right)=0
  \quad\text{while}\quad
  |\phi(1/2+it)|=1.
  \]
  The zero is a resonance/Blaschke zero, not an \(L^2\) state.

- **Mechanism 2B exact failed line:**
  \[
  d_\chi=0
  \iff
  \frac1{L(s,\chi)}
  \in
  H^2(\Re s>1/2)
  \text{ as a limit of Dirichlet polynomials}.
  \]
  An off-line zero \(\rho\) is a pole of \(1/L\) in the right half-plane and therefore lies outside that closure. Proving the closure contains \(\mathbf 1_{(0,1]}\) is precisely the unresolved completeness step.

Thus both orthogonal mechanisms supply genuine unconditional positivity/conservation, but neither yields a non-circular proof of full Dirichlet GRH.