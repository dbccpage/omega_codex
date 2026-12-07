## Verdict

A concrete carrier exists: the **shifted automorphic Lax–Phillips carrier** on \(\Gamma_0(q)\backslash\mathbb H\) with nebentypus \(\chi\). It satisfies all four `PO-000` axioms after the mandatory residual-spectrum subtraction, and it keeps **both** \(\rho\) and \(1-\bar\rho\) inside a finite-norm positive-definite Hilbert space.

It does **not** force GRH. The exact decoupling is the inequality

\[
r(Z_\chi(t))\le e^{-t/4}\qquad(t>0,\;\forall\chi)
\]

which is equivalent to GRH for the relevant Dirichlet \(L\)-functions, while `PO-000` gives only

\[
\|Z_\chi(t)\|\le 1 \quad\Longrightarrow\quad r(Z_\chi(t))\le 1,
\]

which only encodes the unconditional zero-free line \(\Re\rho\le 1\). The missing input is exactly the spectral gap \(1/4\), not positivity, contraction, projection, or htrivial visibility.

---

# 1. Arithmetic setup

Let \(q\ge 1\), and let \(\chi\) be a Dirichlet character modulo \(q\). Put
\[
\Gamma=\Gamma_0(q),\qquad 
\chi(\gamma)=\chi(d),\qquad 
\gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix},\ c\equiv 0\pmod q .
\]
For \(q=1\), this is \(\mathrm{SL}_2(\mathbb Z)\) and \(\chi=\chi_0\) is the trivial character, giving \(\zeta(s)\).

Let
\[
\Delta_\chi=-y^2\left(\frac{\partial^2}{\partial x^2}
+\frac{\partial^2}{\partial y^2}\right)
\]
be the nonnegative hyperbolic Laplacian on \(L^2(\Gamma\backslash\mathbb H,\chi)\), with inner product
\[
\langle f,g\rangle_\chi
=\int_{\Gamma\backslash\mathbb H} f(z)\overline{g(z)}\,d\mu(z),
\qquad d\mu(z)=\frac{dx\,dy}{y^2}.
\]
For \(\chi\ne\bar\chi\) the space is complex and the conjugate space \(L^2(\Gamma\backslash\mathbb H,\bar\chi)\) is the complex conjugate carrier.

### Primitive vs imprimitive character

Let \(\chi^* \bmod q_\chi\) be the primitive character inducing \(\chi\), with \(q_\chi\mid q\). Then
\[
L(s,\chi)=L(s,\chi^*)\prod_{p\mid q,\ p\nmid q_\chi}
\left(1-\chi^*(p)p^{-s}\right)^{-1}.
\]
The finite Euler factors are holomorphic and nonzero on \(0<\Re s<1\). Thus in the open strip the nontrivial zeros of \(L(s,\chi)\) are exactly those of \(L(s,\chi^*)\), with multiplicity. For principal \(\chi_0\bmod q\),
\[
L(s,\chi_0)=\zeta(s)\prod_{p\mid q}(1-p^{-s}),
\]
so the strip zeros are exactly the zeros of \(\zeta(s)\).

For the automorphic space, \((\Gamma_0(q),\chi)\) is a finite-index cover of \((\Gamma_0(q_\chi),\chi^*)\). The carrier for the imprimitive pair is the finite direct sum / \(\chi\)-eigenspace of finitely many copies of the primitive carrier. Its norm is the restriction of the direct-sum energy norm, hence remains positive definite. The finite deflation factors contribute only poles on \(\Re s=\tfrac12\) or outside the strip, so they do not create off-line zeros.

### Scattering data

For \(q=1\), the scattering matrix is
\[
\phi(s)=\frac{\xi(2s-1)}{\xi(2s)},\qquad
\xi(s)=\frac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s).
\]
A nontrivial zero \(\rho\) of \(\zeta(s)\) gives a pole at
\[
s_0=\frac{\rho}{2}.
\]
For general \(q,\chi\), the scattering determinant is a finite product of complete Dirichlet \(L\)-factors of the form
\[
\frac{\Lambda(2s-1,\psi)}{\Lambda(2s,\psi)}
\]
over the finitely many characters \(\psi\) occurring at the cusps of \((\Gamma_0(q),\chi)\), times a finite analytic factor with no zeros in the strip except possibly on \(\Re s=\tfrac12\). In particular, for every nontrivial zero \(\rho\) of \(L(s,\chi)\) in \(0<\Re\rho<1\), the factor \(\Lambda(2s,\chi)\) gives a scattering pole
\[
s_0=\frac{\rho}{2}.
\]
Because the functional equation and complex conjugation give
\[
L(\rho,\chi)=0 \Longrightarrow L(1-\bar\rho,\chi)=0,
\]
the partner \(1-\bar\rho\) also gives a pole at
\[
s_1=\frac{1-\bar\rho}{2}.
\]

---

# 2. Construction 1: shifted Lax–Phillips automorphic carrier

## 2.1 Residual-spectrum subtraction

For \(\chi=\chi_0\), the constant function \(\mathbf 1\) is automorphic and
\[
\Delta_{\chi_0}\mathbf 1=0,
\qquad
(\Delta_{\chi_0}-\tfrac14)\mathbf 1=-\tfrac14\mathbf 1.
\]
So \(\mathbf 1\) is a negative-energy mode for \(\Delta_{\chi_0}-\tfrac14\). More generally, for \(\Gamma_0(q)\) there may be finitely many exceptional Maass eigenvalues
\[
0<\lambda_j\le \tfrac14.
\]
By Selberg’s \(3/16\) theorem for congruence subgroups, only
\[
\lambda_j\in[\tfrac{3}{16},\tfrac14]
\]
can occur. For \(q=1\), there are none below \(1/4\); for some \(q>1\) exceptional eigenvalues in \([\tfrac{3}{16},\tfrac14)\) may occur. They are automorphic data.

Define the finite-dimensional spectral subspace
\[
E_{\chi,\le 1/4}
=
\operatorname{span}\{u\in L^2(\Gamma\backslash\mathbb H,\chi):
\Delta_\chi u=\lambda u,\ 0\le\lambda\le\tfrac14\},
\]
where the span is completed in \(L^2\). It is finite-dimensional and invariant under the Hecke algebra. Put
\[
L^2_{\chi,0}
=
L^2(\Gamma\backslash\mathbb H,\chi)\ominus E_{\chi,\le 1/4},
\qquad
H^1_{\chi,0}
=
H^1(\Gamma\backslash\mathbb H,\chi)\cap L^2_{\chi,0}.
\]
On \(H^1_{\chi,0}\),
\[
\langle(\Delta_\chi-\tfrac14)u,u\rangle_\chi>0
\qquad(u\ne0).
\]
Thus the shifted energy form is positive definite.

## 2.2 The Hilbert space

Let
\[
\mathcal H_\chi
=
\overline{H^1_{\chi,0}\oplus L^2_{\chi,0}}
\]
with energy inner product
\[
\boxed{
\left\langle
\begin{pmatrix}u\\ v\end{pmatrix},
\begin{pmatrix}u'\\ v'\end{pmatrix}
\right\rangle_{\chi}
=
\langle(\Delta_\chi-\tfrac14)u,u'\rangle_\chi
+
\langle v,v'\rangle_\chi
}
\]
where \(v=u_t\) is the time derivative. This is a genuine positive-definite Hilbert norm
\[
\left\|
\begin{pmatrix}u\\ v\end{pmatrix}
\right\|_\chi^2
=
\|(\Delta_\chi-\tfrac14)^{1/2}u\|_\chi^2+\|v\|_\chi^2.
\]
It is built solely from \(\Delta_\chi\), hence from automorphic data.

The shifted automorphic wave equation is
\[
u_{tt}+(\Delta_\chi-\tfrac14)u=0.
\]
Its unitary evolution group is
\[
U_\chi(t):\mathcal H_\chi\to\mathcal H_\chi,
\qquad
U_\chi(t)(u,v)=(u(t),u_t(t)),
\]
with
\[
\|U_\chi(t)\|=1.
\]
The incoming and outgoing subspaces \(D_-,\,D_+\) are the standard Lax–Phillips cuspidal incoming/outgoing subspaces. Define
\[
\mathcal K_\chi
=
\mathcal H_\chi\ominus(D_+\oplus D_-),
\qquad
P_{\mathcal K_\chi}=P_\chi.
\]
Then \(P_\chi\) is an orthogonal projection, so
\[
P_\chi^2=P_\chi,
\qquad
\|P_\chi\|=1.
\]
The compressed semigroup is
\[
Z_\chi(t)
=
P_\chi U_\chi(t)P_\chi
\qquad(t\ge0).
\]
It is the standard Lax–Phillips semigroup. Since \(U_\chi(t)\) and \(P_\chi\) are contractions,
\[
\|Z_\chi(t)\|\le 1.
\]
Thus
\[
X_\chi=\mathcal K_\chi,
\qquad
\Pi_\chi=P_\chi,
\qquad
U_\chi^{\rm PO}(t)=Z_\chi(t)
\]
is the candidate `PO-000` carrier.

## 2.3 Exact eigenvalue formula

Let \(\rho=\beta+i\gamma\) be a nontrivial zero of \(L(s,\chi)\) in \(0<\beta<1\). The scattering pole is
\[
s_0=\frac{\rho}{2}.
\]
The Lax–Phillips frequency is shifted by \(1/2\):
\[
z_0=s_0-\frac12
=
\frac{\rho-1}{2}.
\]
The Lax–Phillips theorem gives a nonzero vector
\[
v_\rho\in\mathcal K_\chi,\qquad
\|v_\rho\|_\chi<+\infty,
\]
such that
\[
\boxed{
Z_\chi(t)v_\rho
=
e^{t(\rho-1)/2}v_\rho
\qquad(t\ge0).
}
\]
The sign is correct: for \(0<\beta<1\),
\[
\Re\frac{\rho-1}{2}
=
\frac{\beta-1}{2}<0,
\]
so
\[
|e^{t(\rho-1)/2}|
=
e^{t(\beta-1)/2}<1.
\]
The partner zero \(1-\bar\rho\) has real part \(1-\beta\) and gives
\[
z_1
=
\frac{(1-\bar\rho)-1}{2}
=
-\frac{\bar\rho}{2},
\]
hence
\[
\boxed{
Z_\chi(t)v_{1-\bar\rho}
=
e^{-t\bar\rho/2}v_{1-\bar\rho}.
}
\]
Its modulus is
\[
|e^{-t\bar\rho/2}|
=
e^{-t\beta/2}<1.
\]
Both \(v_\rho\) and \(v_{1-\bar\rho}\) lie in the same finite-norm positive-definite Hilbert space \(\mathcal K_\chi\). The Maass–Selberg Eisenstein series \(E(z,\rho/2)\) is only the analytic continuation used to locate the pole; the actual \(v_\rho\) is the Lax–Phillips resonant state in \(\mathcal K_\chi\), not \(E(\cdot,\rho/2)\) itself.

## 2.4 Observer visibility and htrivial

Let the observer index set contain a distinguished observer \(a_0\). For every \(e\), set
\[
E^{a_0}=E,\qquad
F_e=X_\chi,\qquad
V_{a_0,e}=X_\chi,\qquad
\mathrm{obs}_{a_0,e}=\operatorname{id}_{X_\chi}.
\]
This map is contractive:
\[
\|\mathrm{obs}_{a_0,e}v\|=\|v\|.
\]
If
\[
\forall e\ \forall a\ (e\in E^a\Rightarrow \mathrm{obs}_{a,e}v=0),
\]
then in particular \(a=a_0\) gives \(v=0\). Therefore
\[
\boxed{
htrivial\text{ holds.}
}
\]
One may optionally add the normalized Hecke observers
\[
T\mapsto \frac{T}{1+\|T\|}
\]
for the self-adjoint Hecke algebra; they are contractive and do not destroy htrivial because the identity observer is already present.

---

# 3. Check of the four criteria

## H1 — genuine automorphic construction

\(X_\chi=\mathcal K_\chi\) is built from:
- the hyperbolic Laplacian \(\Delta_\chi\) on \(\Gamma_0(q)\backslash\mathbb H\);
- the finite residual spectral projector onto eigenvalues \(\le 1/4\);
- the Lax–Phillips incoming/outgoing subspaces;
- the automorphic scattering matrix and its Dirichlet \(L\)-factors.

No spectral assumption such as RH is used.

## H2 — exact `PO-000` axioms

- Positive-definite norm:
  \[
  \left\|(u,v)\right\|_\chi^2
  =
  \langle(\Delta_\chi-\tfrac14)u,u\rangle_\chi+\|v\|_\chi^2>0.
  \]
- Contraction semigroup:
  \[
  \|Z_\chi(t)\|=\|P_\chi U_\chi(t)P_\chi\|\le1.
  \]
- Idempotent \(1\)-Lipschitz retraction:
  \[
  P_\chi^2=P_\chi,\qquad
  \|P_\chi x-P_\chi y\|_\chi\le\|x-y\|_\chi.
  \]
  Hence `transfer_of_lipschitz` holds:
  \[
  C\Pi_\chi x\ge C\Pi_\chi y-(1+1)\|x-y\|.
  \]
- \(htrivial\): as above, the identity observer forces injectivity.

## H3 — both \(\rho\) and \(1-\bar\rho\) strictly in-domain

For every nontrivial strip zero \(\rho=\beta+i\gamma\), \(0<\beta<1\),
\[
v_\rho\in\mathcal K_\chi,\qquad
0<\|v_\rho\|_\chi<+\infty,
\]
and
\[
Z_\chi(t)v_\rho=e^{t(\rho-1)/2}v_\rho.
\]
Also
\[
v_{1-\bar\rho}\in\mathcal K_\chi,\qquad
0<\|v_{1-\bar\rho}\|_\chi<+\infty,
\]
and
\[
Z_\chi(t)v_{1-\bar\rho}=e^{-t\bar\rho/2}v_{1-\bar\rho}.
\]
Both eigenvalues have modulus \(<1\). There is no domain exile: no \(\infty\)-norm, no non-\(L^2\) Eisenstein vector, no Beurling–Nyman loss of \(1-\bar\rho\) outside \(L^2(0,1]\).

## H4 — GRH decisive test

From the exact spectrum,
\[
r(Z_\chi(t))
=
\sup_{\rho\in Z(L_\chi)}
\max\left(
e^{t(\beta-1)/2},
e^{-t\beta/2}
\right).
\]
Equivalently,
\[
r(Z_\chi(t))
=
e^{-t/4}
\sup_{\rho}
e^{t|\beta-1/2|/2}.
\]
Thus
\[
\boxed{
r(e^{t/4}Z_\chi(t))
=
\sup_{\rho\in Z(L_\chi)}
e^{t|\beta-1/2|/2}.
}
\]
Therefore
\[
\boxed{
r(e^{t/4}Z_\chi(t))\le1
\quad(\forall t>0)
\iff
\Re\rho=\frac12
\quad(\forall\rho\in Z(L_\chi))
}
\]
i.e. GRH for \(L(s,\chi)\). Since this must hold for every Dirichlet character \(\chi\), the all-\(\chi\) statement is GRH.

What `PO-000` actually supplies is
\[
\|Z_\chi(t)\|\le1
\quad\Longrightarrow\quad
r(Z_\chi(t))\le1,
\]
which is equivalent only to
\[
\Re\rho\le1,
\]
an unconditional consequence of the zero-free line. The exact missing inequality is
\[
\boxed{
\|Z_\chi(t)\|\le e^{-t/4}
\qquad(t\ge0,\ \forall\chi).
}
\]
Or, in spectral-radius form,
\[
\boxed{
r(Z_\chi(t))\le e^{-t/4}
\qquad(t\ge0,\ \forall\chi).
}
\]
This is not implied by contraction, positivity, idempotence, or htrivial. It is precisely the extra spectral-gap input equivalent to GRH.

### Exact rational stress test

Take a hypothetical zero with
\[
\beta=\frac35.
\]
Then
\[
z_\rho=\frac{\rho-1}{2}=-\frac15,
\qquad
z_{1-\bar\rho}
=
\frac{(1-\bar\rho)-1}{2}
=
-\frac{3}{10}.
\]
At \(t=1\),
\[
|e^{z_\rho}|=e^{-1/5}<1,
\qquad
|e^{z_{1-\bar\rho}}|=e^{-3/10}<1.
\]
So both are allowed by \(\|Z(1)\|\le1\). But after rescaling,
\[
z_\rho+\frac14=-\frac15+\frac14=\frac1{20}>0,
\]
so
\[
r(e^{1/4}Z(1))\ge e^{1/20}>1.
\]
Equivalently,
\[
e^{-1/5} > e^{-1/4}
\quad\Longleftrightarrow\quad
e^{1/20}>1.
\]
Thus the contraction bound \(\|Z(1)\|\le1\) does not imply the GRH bound
\[
r(Z(1))\le e^{-1/4}.
\]

---

# 4. Construction 2: finite-dimensional Hermitian lattice audit

A finite-dimensional positive-definite Hermitian lattice
\[
X=\mathbb C^d,\qquad
\|v\|_G^2=v^*Gv,\qquad G=G^*>0
\]
can always be given the trivial `PO-000` structure
\[
U(t)=\operatorname{id},\qquad
\Pi=\operatorname{id},\qquad
\mathrm{obs}=\operatorname{id}.
\]
That is formally a `PO-000` carrier, but it is not an arithmetic carrier for infinitely many \(L\)-function zeros: it has only \(d\) eigenvalues. The three kernel-checked obstructions show why the finite lattice cannot replace the Lax–Phillips resonance space.

### 4.1 `QuotientShear` \(5^{n+1}\)

For every \(n\ge1\), the Hermitian matrix
\[
G_n=
\begin{pmatrix}
5^{-n}&0\\
0&5^n
\end{pmatrix}
\]
is positive definite and
\[
\det G_n=1.
\]
But the visible minor determinant is
\[
\det(G_n)_{11}=5^{-n},
\]
with \(5\)-adic valuation \(-n\), while the Schur quotient is
\[
\frac{\det G_n}{\det(G_n)_{11}}
=
5^n,
\]
with valuation \(+n\). Thus full determinant \(=1\) gives no uniform lower bound on visible norm or on the Schur quotient. A vector whose visible component is \(5^{-n}\) has visible norm \(5^{-n/2}\to0\). In any limiting arithmetic family this produces an invisible direction; `htrivial` would force it to be \(0\). Hence determinant-one positivity cannot certify “no domain exile” for off-line zeros.

### 4.2 `IsSpread` hyperplane saturation

In dimension \(d\), let the observers be
\[
L_1=e_1^*,\dots,L_{d-1}=e_{d-1}^*,\qquad L_d=0.
\]
The rank is \(d-1<d\). The vector
\[
v=e_d\ne0
\]
satisfies
\[
L_i(v)=0\qquad(i=1,\dots,d).
\]
The spread condition \(\eta\ge1/(2d)\) does not preclude this: it allows a saturated hyperplane of rank \(d-1\). Therefore `IsSpread` alone does not imply `htrivial`. One needs full rank \(d\), i.e. a genuine identity or separating observer.

### 4.3 `1/1025` shear projector coverage gap

If a projector \(P\) has coverage \(1-1/1025<1\), then its image is a proper subspace. Hence
\[
\ker P\ne\{0\}.
\]
Choosing \(0\ne v\in\ker P\) makes every observed projection vanish:
\[
\mathrm{obs}_{a,e}v=0\quad\text{for all }a,e.
\]
Then `htrivial` fails unless one explicitly adds a separating observer on \(\ker P\). The rational \(1/1025\) certifies a nonzero uncovered sector. Thus the shear projector cannot be the \(L=1\) idempotent retraction onto the full carrier.

Consequently, a fixed finite-dimensional Hermitian lattice cannot simultaneously satisfy the automorphic zero-carrying requirement and the three obstructions. It can only serve as a trivial formal carrier, not as a GRH carrier.

---

# 5. Final exact statement

The concrete arithmetic carrier is
\[
\boxed{
(X_\chi,\|\cdot\|_\chi,U_\chi,\Pi_\chi)
=
\left(
\mathcal K_\chi,
\ \|\cdot\|_{\mathrm{LP},\chi},
\ Z_\chi(t),
\ P_\chi
\right)
}
\]
with the Lax–Phillips energy norm after subtracting the finite residual spectrum \(E_{\chi,\le1/4}\). It satisfies:
\[
\|Z_\chi(t)\|\le1,\qquad
P_\chi^2=P_\chi,\qquad
\|P_\chi\|\le1,
\]
and `htrivial` via the identity observer.

For every nontrivial zero \(\rho=\beta+i\gamma\) of \(L(s,\chi)\), \(0<\beta<1\),
\[
v_\rho,\ v_{1-\bar\rho}\in\mathcal K_\chi,
\qquad
0<\|v_\rho\|_\chi,\|v_{1-\bar\rho}\|_\chi<\infty,
\]
and
\[
Z_\chi(t)v_\rho
=
e^{t(\rho-1)/2}v_\rho,
\qquad
Z_\chi(t)v_{1-\bar\rho}
=
e^{-t\bar\rho/2}v_{1-\bar\rho}.
\]
Both eigenvalues have modulus \(<1\). Hence off-line zeros are not exiled.

The precise GRH gap is
\[
\boxed{
\mathrm{GRH}
\Longleftrightarrow
r(Z_\chi(t))\le e^{-t/4}
\quad(t>0,\ \forall\chi)
\Longleftrightarrow
r(e^{t/4}Z_\chi(t))\le1
\quad(t>0,\ \forall\chi).
}
\]
`PO-000` gives only
\[
\|Z_\chi(t)\|\le1
\Longrightarrow
r(Z_\chi(t))\le1,
\]
which is equivalent to \(\Re\rho\le1\), not to GRH. The missing inequality is exactly
\[
\boxed{
\|Z_\chi(t)\|\le e^{-t/4}
\quad(t\ge0,\ \forall\chi),
}
\]
or its spectral-radius form. No positivity, retraction, htrivial, Hecke, or finite-lattice argument in the stated construction supplies that inequality.