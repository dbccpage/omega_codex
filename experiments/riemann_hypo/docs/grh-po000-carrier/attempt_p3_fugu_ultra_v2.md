## Verdict

The pure-Eisenstein construction works after two typing/normalization corrections:

1. The ambient unitary wave group and its compression must be distinguished:
   \[
   \mathcal U_\chi(t):\widehat{\mathcal H}_{\chi,\mathrm{Eis}}
   \to\widehat{\mathcal H}_{\chi,\mathrm{Eis}},
   \qquad
   Z_\chi(t)=P_{\mathcal K_\chi}\mathcal U_\chi(t)|_{\mathcal K_\chi}.
   \]
   If one literally takes \(X=\mathcal K_\chi\), \(U=Z_\chi(t)\), and
   \(\Pi=P_{\mathcal K_\chi}|_{\mathcal K_\chi}=I\), then the retraction defect is identically zero. The Pythagorean formula requires the ambient unitary \(\mathcal U_\chi(t)\).

2. For the principal character, the residual pole must be removed before the scattering function is an inner characteristic function.

With these corrections, all parities, complex characters, principal characters, primitive reduction, intrinsic resonant vectors, and the pointwise Pythagorean leakage formulas work.

The decisive obstruction is

\[
\boxed{
\|Z_{\chi,\mathrm{Eis}}(t)\|
=
r(Z_{\chi,\mathrm{Eis}}(t))
=
1
\qquad(t>0).
}
\]

Consequently,

\[
\boxed{
\inf_{\|x\|=1}
\|(I-P_{\mathcal K})\mathcal U_\chi(t)x\|^2=0
\qquad(t>0),
}
\]

even under GRH. Thus \(r(Z_\chi(t))\le e^{-t/4}\) is not the remaining conjectural gap for this carrier: it is false for the standard unmodified model-space semigroup.

---

# I. All-parity pure-Eisenstein carrier

## 1. Weight \(0\) and weight \(1\)

Let \(\psi=\chi^*\) be the primitive character inducing \(\chi\), of conductor \(f\), and put

\[
\psi(-1)=(-1)^\kappa,\qquad \kappa\in\{0,1\}.
\]

Use the unitary automorphy convention

\[
F(\gamma z)=
\psi(d)
\left(\frac{cz+d}{|cz+d|}\right)^\kappa F(z),
\qquad
\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}.
\]

For \(-I\), the multiplier is

\[
\psi(-1)(-1)^\kappa=1,
\]

so odd characters occur precisely in weight \(1\).

With this convention the hyperbolic Laplacian is

\[
\boxed{
\Delta_\kappa
=
-y^2(\partial_x^2+\partial_y^2)+i\kappa y\partial_x.
}
\]

In particular,

\[
\boxed{
\Delta_1
=
-y^2(\partial_x^2+\partial_y^2)+iy\partial_x.
}
\]

It is a Laplace-type operator on the corresponding unitary line bundle over the complete finite-volume orbifold
\(\Gamma_0(f)\backslash\mathbb H\). Its closure from compactly supported smooth sections is self-adjoint by essential self-adjointness of Laplace-type operators on complete orbifolds.

At a singular cusp,

\[
\Delta_\kappa y^s=s(1-s)y^s.
\]

Thus for \(s=\tfrac12+ir\),

\[
s(1-s)=\frac14+r^2.
\]

Hence the continuous spectrum starts at \(1/4\) in both weights:

\[
\sigma_{\mathrm{ac}}(\Delta_{\kappa,\psi})=[1/4,\infty).
\]

If \(g\) is a classical holomorphic form of weight \(k\), then
\(F=y^{k/2}g\) satisfies

\[
\Delta_kF=\frac{k}{2}\left(1-\frac{k}{2}\right)F.
\]

For \(k=1\), this is \(1/4\). Holomorphic weight-one cusp forms are therefore threshold discrete eigenfunctions. They are already part of the cuspidal point spectrum and must not be counted again in a separate orthogonal summand.

The clean definition is

\[
\boxed{
\mathcal H_{\psi,\mathrm{Eis}}
=
\mathcal H_{\psi,\mathrm{ac}}
=
\left(
\mathcal H_{\psi,\mathrm{cusp}}
\oplus
\mathcal H_{\psi,\mathrm{res}}
\right)^\perp,
}
\]

where \(\mathcal H_{\psi,\mathrm{res}}\) denotes the noncuspidal residual point spectrum. This removes all Maass cusp forms, including embedded and threshold cusp forms.

For Lax–Phillips theory one uses the wave-energy space over this absolutely continuous subspace. Its Eisenstein spectral transform identifies it with a two-sided translation space

\[
\widehat{\mathcal H}_{\psi,\mathrm{Eis}}
\simeq L^2(i\mathbb R,\mathbb C^\nu),
\]

where \(\nu\) is the number of channels in the selected Eisenstein block.

---

## 2. Primitive scattering factor

For primitive nonprincipal \(\psi\), define

\[
\Lambda(s,\psi)
=
\left(\frac f\pi\right)^{(s+\kappa)/2}
\Gamma\!\left(\frac{s+\kappa}{2}\right)L(s,\psi).
\]

It is entire and satisfies

\[
\Lambda(s,\psi)
=
\epsilon_\psi\Lambda(1-s,\overline\psi),
\qquad |\epsilon_\psi|=1.
\]

The completed scalar factor is

\[
\boxed{
R_\psi(s)
=
\frac{\Lambda(2s-1,\psi)}{\Lambda(2s,\psi)}.
}
\]

Equivalently,

\[
R_\psi(s)
=
\sqrt{\frac{\pi}{f}}\,
\frac{\Gamma(s+\frac{\kappa-1}{2})}
     {\Gamma(s+\frac{\kappa}{2})}
\frac{L(2s-1,\psi)}{L(2s,\psi)}.
\]

Thus

\[
R_\psi(s)=
\begin{cases}
\displaystyle
\sqrt{\frac{\pi}{f}}\,
\frac{\Gamma(s-\frac12)}{\Gamma(s)}
\frac{L(2s-1,\psi)}{L(2s,\psi)},
&\kappa=0,\\[1.2em]
\displaystyle
\sqrt{\frac{\pi}{f}}\,
\frac{\Gamma(s)}{\Gamma(s+\frac12)}
\frac{L(2s-1,\psi)}{L(2s,\psi)},
&\kappa=1.
\end{cases}
\]

The weight-one channel therefore contains exactly the required
\(L(2s-1,\psi)/L(2s,\psi)\).

If \(L(\rho,\psi)=0\), then \(R_\psi\) has a pole at \(s=\rho/2\). There is no numerator cancellation because

\[
\Lambda(\rho-1,\psi)
=
\epsilon_\psi\Lambda(2-\rho,\overline\psi),
\]

and \(\Re(2-\rho)>1\), where the Dirichlet \(L\)-function is nonzero. This also resolves the apparent issue caused by the trivial zeros of the uncompleted \(L\)-function: the completed numerator is nonzero.

On the critical boundary,

\[
R_\psi\!\left(\frac12+it\right)
=
\epsilon_\psi
\frac{\overline{\Lambda(1+2it,\psi)}}
     {\Lambda(1+2it,\psi)},
\]

so

\[
\left|R_\psi\!\left(\frac12+it\right)\right|=1.
\]

The poles \(s=\rho/2\) lie on the resonance side \(\Re s<1/2\). The corresponding zeros in the physical half-plane are

\[
s=\frac{1+\rho}{2}.
\]

---

## 3. Principal character and residual removal

For the conductor-one principal channel, put

\[
\Lambda_0(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s),
\qquad
\phi(s)=\frac{\Lambda_0(2s-1)}{\Lambda_0(2s)}.
\]

The pole at \(s=1\) represents the constant residual eigenfunction. Define

\[
\xi(z)=\frac12z(z-1)\Lambda_0(z).
\]

Then

\[
\boxed{
\widetilde\phi(s)
=
\frac{s-1}{s}\phi(s)
=
\frac{\xi(2s-1)}{\xi(2s)}.
}
\]

The factor \((s-1)/s\) is the right-half-plane Blaschke factor that removes the residual pole.

With \(w=s-\tfrac12\),

\[
\boxed{
\theta_0(w)
=
\widetilde\phi\!\left(w+\frac12\right)
=
\frac{\xi(2w)}{\xi(2w+1)}.
}
\]

It is analytic on \(\Re w>0\), satisfies

\[
|\theta_0(w)|\le1,\qquad \Re w>0,
\]

and has unimodular boundary values on \(i\mathbb R\).

In upper-half-plane coordinates \(w=-iz\),

\[
\boxed{
S_0(z)
=
\theta_0(-iz)
=
\frac{\xi(-2iz)}{\xi(1-2iz)},
\qquad \Im z>0.
}
\]

Its zeros are \(z=i\rho/2\).

### Singular inner factor

The reduced arithmetic function has no nonzero exponential singular factor. Indeed,

\[
\theta_0(x)\asymp \sqrt{\pi}\,x^{-1/2},
\qquad x\to+\infty,
\]

and hence

\[
-\lim_{x\to\infty}\frac{\log|\theta_0(x)|}{x}=0.
\]

It also extends meromorphically across every finite boundary point, since \(\zeta(1+it)\ne0\). Therefore there is no finite-boundary singular measure. Up to a constant phase, \(\theta_0\) is an infinite Blaschke product.

The same argument applies to

\[
\theta_\psi(w)
=
R_\psi\!\left(w+\frac12\right)
=
\frac{\Lambda(2w,\psi)}{\Lambda(2w+1,\psi)}
\]

for primitive nonprincipal \(\psi\). Here

\[
\theta_\psi(x)
\asymp
\sqrt{\frac{\pi}{f}}\,x^{-1/2},
\]

so its exponential mean type is also zero.

A raw cusp normalization at level \(f\) can contain a geometric delay
\(f^{-w}=e^{-(\log f)w}\), corresponding to \(e^{i(\log f)z}\) in the upper half-plane. This is a zero-free singular inner factor caused by the choice of channel origins, not by the Dirichlet zeros. The formulas below use the completed, no-delay normalization.

---

## 4. The \(q=5\) cusps and scattering matrix

Take

\[
\sigma_\infty=I,\qquad
\sigma_0=
\begin{pmatrix}
0&-1/\sqrt5\\
\sqrt5&0
\end{pmatrix}.
\]

The cusps are \(\infty\) and \(0\). Their parabolic generators are

\[
T^n=
\begin{pmatrix}1&n\\0&1\end{pmatrix},
\qquad
\sigma_0T^n\sigma_0^{-1}
=
\begin{pmatrix}1&0\\-5n&1\end{pmatrix}.
\]

Both have \(d=1\), so their character multipliers are trivial. The only additional stabilizer condition comes from \(-I\), and it is precisely

\[
\chi(-1)(-1)^\kappa=1.
\]

Thus both cusps are singular for both compatible cases:

- even \(\chi\), weight \(0\);
- odd \(\chi\), weight \(1\).

In the completed Eisenstein-newform, no-delay normalization, ordered by \((\infty,0)\),

\[
\boxed{
\Phi_{\psi,\kappa}^{\mathrm{nd}}(s)
=
\begin{pmatrix}
0&R_\psi(s)\\
R_{\overline\psi}(s)&0
\end{pmatrix}.
}
\]

The diagonal entries vanish for primitive nonprincipal characters because the corresponding zero-frequency character sums vanish.

With the common cusp-leading-term normalization, the same matrix carries the zero-free geometric delay

\[
\Phi_{\psi,\kappa}^{\mathrm{cusp}}(s)
=
5^{1/2-s}\,
D_1\Phi_{\psi,\kappa}^{\mathrm{nd}}(s)D_2,
\]

where \(D_1,D_2\) are fixed diagonal unitary phase matrices determined by the slash-operator convention. Channel phases can be chosen so \(D_1=D_2=I\). The factor \(5^{1/2-s}\) has modulus one on \(\Re s=1/2\) and changes neither zeros nor poles. All subsequent numerical values use the no-delay phase convention.

The functional equation is

\[
\Phi(s)\Phi(1-s)=I,
\]

because

\[
R_\psi(s)R_{\overline\psi}(1-s)=1.
\]

Also,

\[
\det\Phi^{\mathrm{nd}}(s)
=
-R_\psi(s)R_{\overline\psi}(s).
\]

At a zero \(\rho\) of \(L(s,\psi)\), the entry \(R_\psi(\rho/2)\) has a genuine pole. Its numerator is nonzero by the argument above. The other entry cannot cancel a pole of the matrix; in the determinant it is either finite nonzero or has another pole.

### Odd quartic character

Let

\[
\chi_5(1)=1,\quad
\chi_5(2)=i,\quad
\chi_5(3)=-i,\quad
\chi_5(4)=-1.
\]

Then \(\kappa=1\), and

\[
R_{\chi_5}(s)
=
\sqrt{\frac{\pi}{5}}
\frac{\Gamma(s)}{\Gamma(s+\frac12)}
\frac{L(2s-1,\chi_5)}{L(2s,\chi_5)}.
\]

Its Gauss sum and root number are

\[
\tau(\chi_5)
=
-\frac{\sqrt{10-2\sqrt5}}2
+
i\frac{\sqrt{10+2\sqrt5}}2,
\]

\[
\epsilon_{\chi_5}
=
\frac{\tau(\chi_5)}{i\sqrt5}
=
a+ib,
\]

where

\[
a=\frac{\sqrt{10+2\sqrt5}}{2\sqrt5},
\qquad
b=\frac{\sqrt{10-2\sqrt5}}{2\sqrt5}.
\]

At the explicitly chosen point \(s=1/2\),

\[
L(0,\chi_5)=\frac{3+i}{5},
\]

\[
L(1,\chi_5)
=
\frac{\pi i\,\tau(\chi_5)}{25}(-3+i).
\]

Consequently,

\[
R_{\chi_5}\!\left(\frac12\right)
=
\frac{4+3i}{5}\,\overline{\epsilon_{\chi_5}}
=A+iB,
\]

with

\[
A=\frac{4a+3b}{5}
=
0.995959313953112109360633849\ldots,
\]

\[
B=\frac{3a-4b}{5}
=
0.0898055953159170744883890304\ldots.
\]

Therefore

\[
\boxed{
\Phi_{\chi_5,1}^{\mathrm{nd}}\!\left(\frac12\right)
=
\begin{pmatrix}
0&
0.995959313953112109360633849
+0.0898055953159170744883890304\,i\\
0.995959313953112109360633849
-0.0898055953159170744883890304\,i&
0
\end{pmatrix}.
}
\]

The entries have modulus one exactly.

### Even quadratic character

For \(\chi_2=(\frac{\cdot}{5})\),

\[
R_{\chi_2}(s)
=
\sqrt{\frac{\pi}{5}}
\frac{\Gamma(s-\frac12)}{\Gamma(s)}
\frac{L(2s-1,\chi_2)}{L(2s,\chi_2)}.
\]

Its root number is \(1\). Analytic continuation through the removable endpoint gives

\[
R_{\chi_2}(1/2)=1,
\]

and hence

\[
\boxed{
\Phi_{\chi_2,0}^{\mathrm{nd}}\!\left(\frac12\right)
=
\begin{pmatrix}0&1\\1&0\end{pmatrix}.
}
\]

---

## 5. Imprimitive characters

If \(\chi\bmod q\) is induced by primitive \(\psi\bmod f\), then

\[
L(s,\chi)
=
L(s,\psi)
\prod_{\substack{p\mid q\\p\nmid f}}
\left(1-\psi(p)p^{-s}\right).
\]

Therefore

\[
\boxed{
\frac{L(2s-1,\psi)}{L(2s,\psi)}
=
\frac{L(2s-1,\chi)}{L(2s,\chi)}
\prod_{\substack{p\mid q\\p\nmid f}}
\frac{1-\psi(p)p^{-2s}}
     {1-\psi(p)p^{1-2s}}.
}
\]

The exponent on \(1-\psi(p)p^{-2s}\) is \(+1\).

At imprimitive level, the full cusp scattering matrix generally contains additional old Eisenstein channels and local factors. The clean construction uses the primitive Eisenstein-newform reducing block at conductor \(f\), embedded in level \(q\). For an induced principal character, this is the conductor-one modular block.

---

# II. Exact model-space carrier and `PO-000`

## 1. Characteristic inner function

Put \(w=s-\tfrac12\). Define

\[
\Theta_\psi(w)=
\begin{cases}
\displaystyle
\frac{\xi(2w)}{\xi(2w+1)},
&\psi\text{ principal},\\[1.2em]
\displaystyle
\begin{pmatrix}
0&\theta_\psi(w)\\
\theta_{\overline\psi}(w)&0
\end{pmatrix},
&\psi\text{ nonprincipal},
\end{cases}
\]

where

\[
\theta_\psi(w)=\frac{\Lambda(2w,\psi)}{\Lambda(2w+1,\psi)}.
\]

Each scalar factor is inner on \(\mathbb C_+=\{\Re w>0\}\), and therefore \(\Theta_\psi\) is matrix inner.

Define the Sz.-Nagy–Foias model space

\[
\boxed{
\mathcal K_\psi
=
H^2(\mathbb C_+,\mathbb C^\nu)
\ominus
\Theta_\psi H^2(\mathbb C_+,\mathbb C^\nu).
}
\]

For the off-diagonal \(2\times2\) block,

\[
\boxed{
\mathcal K_\psi
=
K_{\theta_\psi}\oplus K_{\theta_{\overline\psi}}.
}
\]

Indeed,

\[
\Theta_\psi
\binom{f_1}{f_2}
=
\binom{\theta_\psi f_2}{\theta_{\overline\psi}f_1}.
\]

The ambient translation decomposition is

\[
L^2(i\mathbb R,\mathbb C^\nu)
=
H^2_-
\oplus
\mathcal K_\psi
\oplus
\Theta_\psi H^2_+.
\]

Up to the Fourier-sign convention, the first and third summands are the incoming and outgoing Lax–Phillips subspaces.

---

## 2. Ambient unitary and compression

For boundary values \(w=iy\), define

\[
\mathcal U(t)F(iy)=e^{ity}F(iy).
\]

This is a unitary group on the ambient \(L^2\)-space. Let

\[
f_t(w)=e^{-tw}.
\]

Since \(\overline{f_t(iy)}=e^{ity}\),

\[
Z(t)
=
P_{\mathcal K}\mathcal U(t)|_{\mathcal K}
=
\left(P_{\mathcal K}M_{f_t}|_{\mathcal K}\right)^*.
\]

The space \(\mathcal K\) is invariant under \(M_{f_t}^*\), so

\[
Z(t+s)=Z(t)Z(s).
\]

The correctly typed `PO-000` data are therefore

\[
\boxed{
\left(
\widehat{\mathcal H}_{\psi,\mathrm{Eis}},
\mathcal K_\psi,
\mathcal U_\psi(t),
P_{\mathcal K_\psi},
Z_\psi(t)
\right),
\qquad
Z_\psi(t)=P_{\mathcal K_\psi}\mathcal U_\psi(t)|_{\mathcal K_\psi}.
}
\]

### `PO-000` checks

1. **Contraction**
   \[
   \|Z(t)x\|
   =
   \|P_{\mathcal K}\mathcal U(t)x\|
   \le\|x\|.
   \]

2. **Projection**
   \[
   P_{\mathcal K}^2=P_{\mathcal K}=P_{\mathcal K}^*.
   \]

3. **Lipschitz transfer**
   \[
   \|P_{\mathcal K}u-P_{\mathcal K}v\|
   \le\|u-v\|.
   \]
   Thus the sharp Lipschitz constant is \(1\).

4. **Metric separation**
   \[
   \|x\|=0\iff x=0.
   \]
   This verifies `htrivial` if that name denotes separation of the Hilbert metric. A different repository-specific definition would have to be supplied to check that exact formal predicate.

5. **No hand-tagging**

   The space is constructed from the scattering characteristic function. Its root vectors arise from zeros of \(\Theta_\psi\); no zero-indexed direct summands are appended.

---

## 3. Intrinsic resonant vectors

For a scalar inner function \(\theta\), if \(\theta(\lambda)=0\) with \(\Re\lambda>0\), then the reproducing kernel

\[
k_\lambda(w)=\frac{1}{w+\overline\lambda}
\]

belongs to \(K_\theta\), is nonzero, and satisfies

\[
Z(t)k_\lambda=e^{-t\overline\lambda}k_\lambda.
\]

If \(L(\rho,\psi)=0\), then the functional equation and conjugation give

\[
L(1-\overline\rho,\psi)=0.
\]

Thus both

\[
\lambda_1=\frac{\rho}{2},
\qquad
\lambda_2=\frac{1-\overline\rho}{2}
\]

are zeros of \(\theta_\psi\). Define

\[
v_{1-\overline\rho}=k_{\rho/2},
\qquad
v_\rho=k_{(1-\overline\rho)/2}.
\]

Then

\[
\boxed{
Z(t)v_\rho
=
e^{t(\rho-1)/2}v_\rho,
}
\]

and

\[
\boxed{
Z(t)v_{1-\overline\rho}
=
e^{-t\overline\rho/2}v_{1-\overline\rho}.
}
\]

These are intrinsic, nonzero Hilbert-space vectors. Multiple zeros produce generalized root chains, but the displayed reproducing kernel remains a nonzero geometric eigenvector.

---

# III. Pythagorean leakage and its obstruction

## 1. Exact finite-time identity

For \(x\in\mathcal K\),

\[
\mathcal U(t)x
=
P_{\mathcal K}\mathcal U(t)x
+
(I-P_{\mathcal K})\mathcal U(t)x
\]

is an orthogonal decomposition. Since \(\mathcal U(t)\) is unitary,

\[
\boxed{
\|Z(t)x\|^2
+
\|(I-P_{\mathcal K})\mathcal U(t)x\|^2
=
\|x\|^2.
}
\]

The complement is the total incoming/outgoing leakage. Under the standard future-time orientation it is the outgoing component; reversing the Fourier sign interchanges the labels.

---

## 2. Resonant leakage rates

Normalize

\[
x_\rho=\frac{v_\rho}{\|v_\rho\|}.
\]

Then

\[
\|Z(t)x_\rho\|^2
=
\left|e^{t(\rho-1)/2}\right|^2
=
e^{t(\Re\rho-1)}.
\]

Therefore

\[
\boxed{
\|(I-P_{\mathcal K})\mathcal U(t)x_\rho\|^2
=
1-e^{t(\Re\rho-1)}.
}
\]

Its right derivative at zero is

\[
\boxed{
\left.\frac{d}{dt}\right|_{0^+}
\|(I-P_{\mathcal K})\mathcal U(t)x_\rho\|^2
=
1-\Re\rho.
}
\]

For the partner,

\[
\boxed{
\|(I-P_{\mathcal K})\mathcal U(t)x_{1-\overline\rho}\|^2
=
1-e^{-t\Re\rho},
}
\]

whose initial rate is \(\Re\rho\).

Thus if \(\Re\rho>1/2\), the \(v_\rho\) mode leaks at rate
\(1-\Re\rho<1/2\), while its partner leaks at rate
\(\Re\rho>1/2\).

---

## 3. What a uniform defect would imply

For every \(t\),

\[
\begin{aligned}
\inf_{\|x\|=1}
\|(I-P_{\mathcal K})\mathcal U(t)x\|^2
&=
\inf_{\|x\|=1}\left(1-\|Z(t)x\|^2\right)\\
&=
1-\|Z(t)\|^2.
\end{aligned}
\]

Therefore, if for some \(t_0>0\),

\[
\inf_{\|x\|=1}
\|(I-P_{\mathcal K})\mathcal U(t_0)x\|^2
\ge\delta>0,
\]

then

\[
\|Z(t_0)\|\le\sqrt{1-\delta}<1.
\]

Applying this to \(v_\rho\) gives

\[
e^{t_0(\Re\rho-1)}
\le1-\delta,
\]

and hence

\[
\boxed{
\Re\rho
\le
1+\frac{\log(1-\delta)}{t_0}<1.
}
\]

Similarly, write

\[
d(t)=
\inf_{\|x\|=1}
\|(I-P_{\mathcal K})\mathcal U(t)x\|^2.
\]

Since

\[
1-d(t)=\|Z(t)\|^2,
\]

the hypothetical condition

\[
\liminf_{t\to\infty}
-\frac1t\log(1-d(t))
\ge\frac12
\]

would imply, using both resonant partners,

\[
1-\Re\rho\ge\frac12,
\qquad
\Re\rho\ge\frac12,
\]

and therefore \(\Re\rho=1/2\).

These implications are correct. Their hypotheses fail for this carrier.

---

## 4. Norm-one theorem

### Theorem

For every primitive Dirichlet channel, including the residual-reduced principal channel,

\[
\boxed{
\|Z_\psi(t)\|=1
\qquad(t>0).
}
\]

### Proof

It is enough to treat a scalar factor \(\theta\). Put

\[
A_t=P_{K_\theta}M_{e^{-tw}}|_{K_\theta}.
\]

Then \(Z(t)=A_t^*\), so \(\|Z(t)\|=\|A_t\|\).

The commutant-lifting theorem gives the quotient norm formula

\[
\|A_t\|
=
\inf_{h\in H^\infty(\mathbb C_+)}
\|e^{-tw}+\theta h\|_\infty.
\]

Assume \(\|A_t\|<1\). Choose \(c<1\) and \(F\in H^\infty(\mathbb C_+)\) such that

\[
\|F\|_\infty\le c,
\qquad
F-e^{-tw}\in\theta H^\infty.
\]

At every zero \(\lambda\) of \(\theta\), with multiplicity,

\[
F(\lambda)=e^{-t\lambda}.
\]

The zeros are \(\lambda=\rho/2\). The symmetry

\[
\rho\longmapsto1-\overline\rho
\]

preserves the ordinate and ensures that at least half of the zeros can be selected with

\[
\frac14\le\Re\lambda<\frac12.
\]

The Dirichlet zero-counting formula gives

\[
N_\psi(2T)-N_\psi(T)\asymp T\log T.
\]

Partitioning \([T,2T]\) into intervals of fixed length shows that some such interval contains a number \(N_j\to\infty\) of the selected zeros.

Choose vertical shifts \(Y_j\) so that, after translating by \(-iY_j\), these zeros lie in a single fixed compact rectangle in \(\Re w>0\). Set

\[
F_j(w)=e^{itY_j}F(w+iY_j).
\]

Then

\[
\|F_j\|_\infty\le c,
\]

and at every translated zero \(w\),

\[
F_j(w)=e^{-tw}.
\]

By Montel's theorem, a subsequence converges locally uniformly to a bounded analytic function \(F_\infty\), with

\[
\|F_\infty\|_\infty\le c.
\]

The functions

\[
G_j(w)=F_j(w)-e^{-tw}
\]

have \(N_j\to\infty\) zeros in one fixed compact subset. If
\(G_\infty=F_\infty-e^{-tw}\) were not identically zero, Rouché's theorem on a slightly larger contour would give a uniform finite bound on the number of zeros of \(G_j\) there. Hence

\[
F_\infty(w)=e^{-tw}
\]

identically.

But

\[
\sup_{\Re w>0}|e^{-tw}|=1,
\]

contradicting \(\|F_\infty\|_\infty\le c<1\). Therefore \(\|A_t\|=1\), and hence \(\|Z(t)\|=1\).

For the matrix block,

\[
K_{\Theta_\psi}
=
K_{\theta_\psi}\oplus K_{\theta_{\overline\psi}},
\]

so the conclusion follows componentwise. ∎

It follows immediately that

\[
\boxed{
\inf_{\|x\|=1}
\|(I-P_{\mathcal K})\mathcal U(t)x\|^2=0.
}
\]

Since \(Z(t)^n=Z(nt)\),

\[
r(Z(t))
=
\lim_{n\to\infty}\|Z(nt)\|^{1/n}
=
1.
\]

Thus

\[
\boxed{
r(Z(t))=1
}
\]

even when every nontrivial zero lies on the critical line.

There is no contradiction with pointwise escape. Under the inverse Laplace transform, \(M_{e^{-tw}}^*\) is left translation,

\[
g(u)\longmapsto g(u+t),
\]

so

\[
Z(t)x\longrightarrow0
\]

for every fixed \(x\). The convergence is strong but not uniform on the unit sphere. Increasingly high-frequency model-space vectors delay escape for any prescribed finite time.

The arithmetic zeros control genuine point eigenvalues, but the high-frequency approximate spectrum keeps the operator spectral radius equal to one.

---

# IV. Exact witnesses and numerical checks

## 1. Rational Pythagorean dilation

Let

\[
A=
\begin{pmatrix}
0&3/5\\
0&0
\end{pmatrix},
\qquad
P=\operatorname{diag}(1,1,0,0),
\]

and

\[
U=
\begin{pmatrix}
0&3/5&4/5&0\\
0&0&0&1\\
1&0&0&0\\
0&4/5&-3/5&0
\end{pmatrix}.
\]

Then

\[
U^TU=I_4,
\qquad
PUP|_{\mathbb R^2}=A.
\]

For \(x=(x_1,x_2,0,0)\),

\[
\|PUx\|^2=\frac9{25}x_2^2,
\]

\[
\|(I-P)Ux\|^2
=
x_1^2+\frac{16}{25}x_2^2,
\]

and therefore

\[
\boxed{
\|PUx\|^2+\|(I-P)Ux\|^2=x_1^2+x_2^2.
}
\]

The only nontrivial scalar relation is

\[
3^2+4^2=5^2.
\]

## 2. Nonnormal spectral pollution

Let \(J_m\) be the \(m\times m\) nilpotent unilateral shift. Then

\[
\sigma(J_m)=\{0\},
\qquad
\|J_m^n\|=1\quad(0\le n<m).
\]

For

\[
T=\bigoplus_{m\ge1}J_m,
\]

the only eigenvalue is \(0\), but

\[
\|T^n\|=1\quad(n\ge1),
\qquad
r(T)=1.
\]

Its full spectrum is the closed unit disk. This is the finite-block analogue of arbitrarily long model-space transients.

## 3. Corrected audit equations

The quotient shear is

\[
\boxed{
Q_t=
\begin{pmatrix}
t^2+1&-t\\
-t&1
\end{pmatrix},
\qquad
\det Q_t=(t^2+1)-t^2=1.
}
\]

It is not \(\operatorname{diag}(5^{-n},5^n)\).

Likewise, a lower bound of the form

\[
\|Ax\|\ge\frac1{1025}\|x\|
\]

implies \(Ax=0\Rightarrow x=0\). It is a full-rank injectivity/coverage statement, not evidence for a nonzero kernel.

---

## 4. Numerical values

A function has no unique numerical value without an evaluation point. At the explicitly selected point \(s=1\),

\[
\boxed{
\widetilde\phi(1)
=
\frac{\xi(1)}{\xi(2)}
=
\frac3\pi
=
0.954929658551372014613302580\ldots.
}
\]

The \(q=5\) value at \(s=1/2\) was given above.

Python verification:

```python
import mpmath as mp
from sympy import Matrix, Rational, eye

mp.mp.dps = 80

# Modular residual-reduced scattering value
phi_tilde_1 = 3 / mp.pi
print(mp.nstr(phi_tilde_1, 35))

# q = 5 odd quartic root number and central scattering value
a = mp.sqrt(10 + 2*mp.sqrt(5)) / (2*mp.sqrt(5))
b = mp.sqrt(10 - 2*mp.sqrt(5)) / (2*mp.sqrt(5))
eps = a + 1j*b

r = (mp.mpf(4) + 3j) / 5 * mp.conj(eps)

print(mp.nstr(eps, 35))
print(mp.nstr(r, 35))
print(mp.nstr(abs(r)**2, 35))

# Exact rational dilation
R = Rational
A = Matrix([[0, R(3,5)], [0, 0]])
P = Matrix.diag(1, 1, 0, 0)
U = Matrix([
    [0, R(3,5),  R(4,5), 0],
    [0, 0,       0,      1],
    [1, 0,       0,      0],
    [0, R(4,5), -R(3,5), 0],
])
E = Matrix([
    [1, 0],
    [0, 1],
    [0, 0],
    [0, 0],
])

assert U.T * U == eye(4)
assert P * U * E == E * A

Q5 = Matrix([[26, -5], [-5, 1]])
assert Q5.det() == 1
```

Expected transcendental output begins with

```text
0.954929658551372014613302580235...
(0.850650808352039932181540497... + 0.525731112119133606025669085...j)
(0.995959313953112109360633849... + 0.0898055953159170744883890304...j)
1.0
```

Core Lean can check the rational identities directly:

```lean
import Std

example :
    ((3 : Rat) / 5)^2 + ((4 : Rat) / 5)^2 = 1 := by
  native_decide

example :
    ((3 : Rat) / 5) * ((4 : Rat) / 5) +
    ((4 : Rat) / 5) * (-((3 : Rat) / 5)) = 0 := by
  native_decide

example :
    (26 : Rat) * 1 - (-5 : Rat) * (-5 : Rat) = 1 := by
  native_decide
```

Bare Core Lean does not contain certified implementations of \(\Gamma\), \(\zeta\), Dirichlet \(L\)-functions, \(\pi\), or complex interval arithmetic. Formal certification of the 25-digit transcendental values would require Mathlib analytic definitions together with interval certificates. The rational and finite-dimensional identities above do not have that limitation.

---

# Final conclusion

The repaired construction establishes unconditionally:

- both parities, including the exact weight-one Laplacian;
- removal of all cuspidal and residual point-spectrum pollution;
- primitive real and complex characters;
- the principal residual Blaschke correction;
- the correct imprimitive \(+1\) Euler-factor exponent;
- the exact Sz.-Nagy–Foias model-space identity;
- intrinsic nonzero resonant vectors in a positive Hilbert space;
- the exact Pythagorean leakage formulas.

It also establishes the structural obstruction

\[
\boxed{
\|Z_{\chi,\mathrm{Eis}}(t)\|
=
r(Z_{\chi,\mathrm{Eis}}(t))
=
1,
\qquad
\inf_{\|x\|=1}
\|(I-P_{\mathcal K})\mathcal U_\chi(t)x\|^2
=
0.
}
\]

Therefore the Pythagorean identity is an exact pointwise resonance diagnostic, but the standard pure-Eisenstein Lax–Phillips carrier supplies neither a uniform zero-free strip nor a GRH spectral-radius criterion. Any such criterion would require a genuinely modified carrier that removes or penalizes the high-frequency approximate modes; it is not an unresolved estimate for the carrier constructed here.