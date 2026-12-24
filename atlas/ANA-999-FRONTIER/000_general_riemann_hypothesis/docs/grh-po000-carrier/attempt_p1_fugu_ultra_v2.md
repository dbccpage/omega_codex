## Result

There is an explicit exponentially weighted Euler-product carrier satisfying every stated `PO-000` hypothesis. It keeps both members of every reflected strip pair in the norm domain.

The decisive conclusion is:

\[
\operatorname{AllGreen}(\Delta_{\chi,\rho})
\iff \Re \rho=\frac12,
\]

but `PO-000` does not prove the left-hand side for zero-generated defects. Contraction also does not force the critical line. Thus universal `AllGreen` for these defects is equivalent to Dirichlet GRH, not a consequence of the carrier axioms.

No off-line zero is asserted below. The construction is defined for every point in the open strip, so a hypothetical off-line zero would satisfy all domain and contraction requirements while having a finite, non-green defect.

---

# 1. Why the direct Gaussian shift is not used

For

\[
H_G=L^2(\mathbb R,e^{-2ct^2}dt)
\]

and \(T(u)h(t)=h(t+u)\), changing variables \(r=t+u\) gives the weight ratio

\[
\frac{e^{-2c(r-u)^2}}{e^{-2cr^2}}
=e^{4cur-2cu^2}.
\]

For every \(u>0\), this is unbounded as \(r\to+\infty\). Hence \(T(u)\) is unbounded. Multiplying it by any scalar depending only on \(u\) does not repair this.

Instead, take the bilateral exponential weight

\[
e^{-2|t|}.
\]

For this weight the unscaled shift has norm \(e^u\), and multiplying it by \(e^{-u}\) gives a contraction.

More generally, on \(L^2(\mathbb R,e^{-2c|t|}dt)\),

\[
\|T(u)\|=e^{cu},\qquad S_c(u)=e^{-cu}T(u),\qquad \|S_c(u)\|=1.
\]

The choice \(c=1\) below gives exact rational norm formulae.

---

# 2. Arithmetic input and prime-generated Hilbert space

Let \(\chi\bmod q\), and let \(\chi^*\) be the unique primitive character inducing it, of conductor \(f\mid q\).

Enumerate the unramified primes as

\[
p_1<p_2<\cdots,\qquad p_j\nmid f,
\]

and put

\[
\alpha_j=\chi^*(p_j),\qquad |\alpha_j|=1.
\]

The primitive Euler product is

\[
L(s,\chi^*)
=\prod_{j\ge1}(1-\alpha_jp_j^{-s})^{-1},
\]

with local coefficients \(\alpha_j^m\).

Define the prime-logarithmic group

\[
\Gamma_f
=
\left\{
\sum_j n_j\log p_j:
n_j\in\mathbb Z,\text{ finitely supported}
\right\}.
\]

This group is dense in \(\mathbb R\). Indeed, the logarithms of two distinct unramified primes have irrational ratio; otherwise \(p_i^m=p_j^n\) for some positive integers \(m,n\).

Let \(\mathscr S_f\) be the complex span, modulo almost-everywhere equality, of

\[
\mathbf 1_{[\lambda,\mu)},\qquad
\lambda,\mu\in\Gamma_f,\quad\lambda<\mu.
\]

Give it the genuine positive-definite norm

\[
\|h\|_H^2
=
\int_{\mathbb R}|h(t)|^2e^{-2|t|}\,dt.
\]

Let \(H_f\) be its Hilbert completion. Since \(\Gamma_f\) is dense,

\[
H_f\cong L^2(\mathbb R,e^{-2|t|}dt).
\]

This is an ordinary Hilbert space, not a Krein space or an indefinite Weil pairing.

The arithmetic core has exactly computable norms. For example, if \(1\le r<s\) and \(\log r,\log s\in\Gamma_f\), then

\[
\left\|\mathbf 1_{[\log r,\log s)}\right\|_H^2
=
\frac{r^{-2}-s^{-2}}2.
\]

If \(0<r<s\le1\), then

\[
\left\|\mathbf 1_{[\log r,\log s)}\right\|_H^2
=
\frac{s^2-r^2}{2}.
\]

Also,

\[
\|\mathbf1_{\mathbb R}\|_H^2=1.
\]

---

# 3. Euler-product carrier \(X_\chi\)

Let

\[
I=\mathbb N_{\ge1}\times\mathbb N_{\ge1},
\]

where \((j,m)\) labels the coefficient at \(p_j^m\).

Define the normalized all-Euler packet

\[
d_{\chi;j,m}
=
3\,2^{-(j+m)}\alpha_j^m.
\]

It has norm one because

\[
\sum_{j,m\ge1}|d_{\chi;j,m}|^2
=
9
\left(\sum_{j\ge1}4^{-j}\right)
\left(\sum_{m\ge1}4^{-m}\right)
=
9\left(\frac13\right)^2
=1.
\]

Set

\[
Y_\chi=\ell^2(I;H_f),
\qquad
X_\chi=Y_\chi\oplus_2Y_\chi.
\]

Thus \(F=(F^0,F^\perp)\in X_\chi\) has norm

\[
\|F\|_\chi^2
=
\sum_{j,m}\|F^0_{j,m}\|_H^2
+
\sum_{j,m}\|F^\perp_{j,m}\|_H^2.
\]

This is an explicitly constructed complex Hilbert space. A dense arithmetic core consists of finite prime-power support with entries in \(\mathscr S_f\).

Define an isometry

\[
J_\chi:H_f\longrightarrow Y_\chi,
\qquad
(J_\chi h)_{j,m}=d_{\chi;j,m}h.
\]

Its adjoint is

\[
J_\chi^*F
=
\sum_{j,m}\overline{d_{\chi;j,m}}F_{j,m},
\]

where the series converges in \(H_f\) by Cauchy–Schwarz. Hence

\[
P_\chi=J_\chi J_\chi^*
\]

is the orthogonal projection onto \(J_\chi H_f\).

The vector

\[
\mathcal D_\chi=J_\chi\mathbf1_{\mathbb R}
\]

is a genuine norm-one element containing every unramified prime-power coefficient \(\alpha_j^m\).

---

# 4. The \(C_0\) contraction semigroup

For \(u\ge0\), define

\[
(S(u)h)(t)=e^{-u}h(t+u).
\]

Extend it coordinatewise to \(X_\chi\):

\[
\bigl(U_\chi(u)F\bigr)^\epsilon_{j,m}(t)
=
e^{-u}F^\epsilon_{j,m}(t+u),
\qquad \epsilon\in\{0,\perp\}.
\]

## 4.1 Semigroup law

Direct calculation gives

\[
S(u)S(v)=S(u+v),\qquad S(0)=I,
\]

and therefore the same identities hold for \(U_\chi\).

## 4.2 Exact contraction estimate

With \(r=t+u\),

\[
\|S(u)h\|_H^2
=
e^{-2u}
\int_{\mathbb R}|h(r)|^2e^{-2|r-u|}\,dr.
\]

Since

\[
|r-u|\ge |r|-u,
\]

we have

\[
e^{-2u}e^{-2|r-u|}
\le e^{-2|r|}.
\]

Consequently,

\[
\boxed{\|S(u)h\|_H\le\|h\|_H},
\qquad
\boxed{\|U_\chi(u)F\|_\chi\le\|F\|_\chi}.
\]

In fact, \(\|S(u)\|=1\): equality holds for every nonzero \(h\) supported in \([u,\infty)\).

For comparison, the unscaled shift \(T(u)h(t)=h(t+u)\) satisfies

\[
\|T(u)\|=e^u.
\]

Thus the scalar \(e^{-u}\) is essential.

## 4.3 Strong continuity

Strong continuity holds on \(C_c(\mathbb R)\) by ordinary translation continuity and dominated convergence. Since \(C_c(\mathbb R)\) is dense in \(H_f\) and the operators are uniformly contractive, it extends to all of \(H_f\).

Coordinatewise extension to \(\ell^2(I;H_f)\), and hence to \(X_\chi\), is strongly continuous by finite-coordinate approximation. Thus \(U_\chi\) is a \(C_0\) contraction semigroup.

## 4.4 Prime shifts

For an arithmetic time \(u=\log r\ge0\), with \(\log r\in\Gamma_f\),

\[
S(\log r)h(t)=r^{-1}h(t+\log r).
\]

It preserves the prime-logarithmic core because the translated endpoints remain in \(\Gamma_f\). General \(u\ge0\) is the strongly continuous extension of these dense arithmetic shifts.

---

# 5. Critical-tag retraction and Lipschitz transfer

Define the closed subspace

\[
\mathcal M_\chi
=
\{(J_\chi h,0):h\in H_f\}
\subseteq X_\chi.
\]

Define

\[
\boxed{
\Pi_\chi(F^0,F^\perp)
=
(P_\chi F^0,0).
}
\]

Since \(P_\chi\) is an orthogonal projection,

\[
\Pi_\chi^2=\Pi_\chi,
\qquad
\operatorname{range}\Pi_\chi=\mathcal M_\chi.
\]

Moreover,

\[
\|\Pi_\chi F-\Pi_\chi G\|_\chi
\le \|F-G\|_\chi.
\]

Thus the exact Lipschitz constant is

\[
\boxed{L=1}.
\]

The semigroup and projection commute:

\[
U_\chi(u)\Pi_\chi=\Pi_\chi U_\chi(u),
\]

because \(P_\chi\) acts in the Euler-index coordinate and \(U_\chi\) acts in the \(t\)-coordinate.

Define

\[
C_{\Pi_\chi}(x)=\|x-\Pi_\chi x\|_\chi.
\]

For arbitrary \(x,y\),

\[
\begin{aligned}
C_{\Pi_\chi}(y)
&\le
\|y-x\|_\chi
+C_{\Pi_\chi}(x)
+\|\Pi_\chi x-\Pi_\chi y\|_\chi\\
&\le
C_{\Pi_\chi}(x)+2\|x-y\|_\chi.
\end{aligned}
\]

Therefore

\[
\boxed{
C_{\Pi_\chi}(x)
\ge
C_{\Pi_\chi}(y)-(1+L)\|x-y\|_\chi
}
\]

with \(L=1\), exactly as in `transfer_of_lipschitz`.

Since \(\Pi_\chi\) is orthogonal, the stronger estimate also holds:

\[
|C_{\Pi_\chi}(x)-C_{\Pi_\chi}(y)|
\le\|x-y\|_\chi.
\]

---

# 6. Observer carrier and `htrivial`

A singleton observer system suffices.

Take

\[
E=\{\star\},\qquad A=\{\star\},
\qquad E^\star=E,
\]

and

\[
F_\star=X_\chi,\qquad V_{\star,\star}=X_\chi,
\qquad
\operatorname{obs}_{\star,\star}
=\operatorname{id}_{X_\chi}.
\]

The observer is linear and contractive, with norm one.

For a defect family \(\Delta\), consisting here of one vector \(\Delta_\star\),

\[
\operatorname{rawNorm}(\Delta)
=\|\Delta_\star\|_\chi,
\]

and

\[
\operatorname{tally}(\star,\Delta)
=
\|\operatorname{obs}_{\star,\star}(\Delta_\star)\|_\chi
=
\|\Delta_\star\|_\chi.
\]

Consequently,

\[
\operatorname{AllGreen}(\Delta)
\iff \Delta_\star=0.
\]

The `htrivial` condition is immediate:

\[
\operatorname{obs}_{\star,\star}(v)=0
\Longrightarrow v=0.
\]

Hence

\[
\operatorname{AllGreen}(\Delta)
\Longrightarrow
\operatorname{rawNorm}(\Delta)=0
\]

holds unconditionally.

If a Fourier observer is desired, define

\[
Wh(t)=e^{-|t|}h(t),
\]

which is unitary from \(H_f\) to \(L^2(\mathbb R,dt)\), and compose \(W\) with the unitary Fourier transform. Its coordinatewise extension is also unitary and may replace the identity observer without changing any conclusion.

---

# 7. Both reflected strip points are in-domain

For real \(a,\gamma\), define

\[
m_{a,\gamma}(t)=e^{(a+i\gamma)t}.
\]

If \(|a|<1\), then

\[
\begin{aligned}
\|m_{a,\gamma}\|_H^2
&=
\int_{-\infty}^0e^{2(a+1)t}\,dt
+
\int_0^\infty e^{-2(1-a)t}\,dt\\
&=
\frac1{2(1+a)}+\frac1{2(1-a)}\\
&=
\boxed{\frac1{1-a^2}}.
\end{aligned}
\]

Let

\[
s=\frac12+a+i\gamma,
\qquad
s^\#=1-\overline s
=\frac12-a+i\gamma.
\]

For every open-strip point, \(|a|<\tfrac12\), so both \(m_{a,\gamma}\) and \(m_{-a,\gamma}\) lie strictly inside \(H_f\).

Define the tagged vectors

\[
\boxed{
v_{\chi,s}
=
\left(
J_\chi m_{0,\gamma},
J_\chi(m_{a,\gamma}-m_{0,\gamma})
\right)
}
\]

and

\[
\boxed{
v_{\chi,s^\#}
=
\left(
J_\chi m_{0,\gamma},
J_\chi(m_{-a,\gamma}-m_{0,\gamma})
\right).
}
\]

Their retractions are

\[
\Pi_\chi v_{\chi,s}
=
(J_\chi m_{0,\gamma},0)
=
v_{\chi,\frac12+i\gamma},
\]

and similarly for \(s^\#\).

The central component has norm one, so both vectors are nonzero. The identity observer, or the weighted Fourier observer, cannot annihilate either vector.

## 7.1 Exact finite norms

First,

\[
\langle m_{a,\gamma},m_{0,\gamma}\rangle_H
=
\int_{\mathbb R}e^{at}e^{-2|t|}\,dt
=
\frac1{2-a}+\frac1{2+a}
=
\frac4{4-a^2}.
\]

Hence

\[
\begin{aligned}
\|m_{a,\gamma}-m_{0,\gamma}\|_H^2
&=
\frac1{1-a^2}
+1
-\frac8{4-a^2}\\
&=
\frac{a^2(a^2+2)}
{(1-a^2)(4-a^2)}.
\end{aligned}
\]

Put

\[
B(a)=
\frac{a^2(a^2+2)}
{(1-a^2)(4-a^2)}.
\]

Then

\[
\boxed{
\|v_{\chi,s}\|_\chi^2
=
\|v_{\chi,s^\#}\|_\chi^2
=
1+B(a)<\infty.
}
\]

Also,

\[
\boxed{
\|v_{\chi,s}-v_{\chi,s^\#}\|_\chi^2
=
\frac{2a^2}{1-a^2}.
}
\]

Thus the two vectors are distinct exactly when \(a\ne0\).

---

# 8. Defects and the exact role of `AllGreen`

Associate to \(s\) the singleton defect

\[
\Delta_{\chi,s}
=
v_{\chi,s}-\Pi_\chi v_{\chi,s}
=
\left(
0,J_\chi(m_{a,\gamma}-m_{0,\gamma})
\right).
\]

Then

\[
\operatorname{rawNorm}(\Delta_{\chi,s})^2
=
C_{\Pi_\chi}(v_{\chi,s})^2
=
B(a).
\]

Since the observer is injective,

\[
\begin{aligned}
\operatorname{AllGreen}(\Delta_{\chi,s})
&\iff B(a)=0\\
&\iff a=0\\
&\iff \Re s=\frac12.
\end{aligned}
\]

Therefore

\[
\boxed{
\operatorname{AllGreen}(\Delta_{\chi,\rho})
\iff \Re\rho=\frac12.
}
\]

This is not a proof that zero-generated defects are green. Rather,

\[
\forall \rho\in Z_{\mathrm{nt}}(L(s,\chi^*)),
\quad
\operatorname{AllGreen}(\Delta_{\chi,\rho})
\]

is itself equivalent to GRH for \(L(s,\chi^*)\).

For \(a\ne0\), the defect has finite positive norm and is visibly non-green. Thus the antecedent of `htrivial` is false; `htrivial` does not exile the vector or create a contradiction.

The transfer inequality applied to the reflected pair is also nonrestrictive:

\[
C_{\Pi_\chi}(v_{\chi,s})
=
C_{\Pi_\chi}(v_{\chi,s^\#})
=
\sqrt{B(a)},
\]

so it becomes

\[
\sqrt{B(a)}
\ge
\sqrt{B(a)}
-
2\sqrt{\frac{2a^2}{1-a^2}},
\]

which is true for every \(|a|<\tfrac12\).

---

# 9. Decisive contraction test

The associated raw mode

\[
r_{\chi,s}=(0,J_\chi m_{a,\gamma})
\]

is a semigroup eigenvector:

\[
U_\chi(u)r_{\chi,s}
=
e^{(a-1+i\gamma)u}r_{\chi,s}.
\]

For the reflected partner,

\[
U_\chi(u)r_{\chi,s^\#}
=
e^{(-a-1+i\gamma)u}r_{\chi,s^\#}.
\]

Thus

\[
\boxed{
|\mu_s(u)|=e^{(a-1)u},
\qquad
|\mu_{s^\#}(u)|=e^{(-a-1)u}.
}
\]

For every open-strip point, \(|a|<\tfrac12\), and every \(u>0\),

\[
|\mu_s(u)|<1,
\qquad
|\mu_{s^\#}(u)|<1.
\]

The exact symbolic survival line is

\[
\left|e^{u(\rho-\frac12-1)}\right|
=e^{(a-1)u}<1,
\]

and

\[
\left|e^{u(1-\overline\rho-\frac12-1)}\right|
=e^{(-a-1)u}<1.
\]

Their modulus product is

\[
|\mu_s(u)\mu_{s^\#}(u)|=e^{-2u},
\]

not \(1\). Therefore no reciprocal-modulus argument forces \(a=0\).

The tagged vector \(v_{\chi,s}\) itself is not a single eigenvector because it contains two distinct modes. The stated `PO-000` hypotheses do not require tagged zero vectors to be eigenvectors. If such a requirement exists elsewhere, it is an additional hypothesis.

The semigroup is injective for each finite \(u\), so a nonzero off-line defect remains nonzero at every finite time, although its norm may decay.

---

# 10. Complex characters and reflected zeros

For a primitive character \(\psi=\chi^*\), let

\[
\Lambda(s,\psi)
=
\left(\frac f\pi\right)^{(s+\kappa)/2}
\Gamma\!\left(\frac{s+\kappa}{2}\right)
L(s,\psi),
\qquad
\psi(-1)=(-1)^\kappa.
\]

It satisfies

\[
\Lambda(s,\psi)
=
\varepsilon_\psi\Lambda(1-s,\overline\psi),
\qquad |\varepsilon_\psi|=1.
\]

If \(\Lambda(\rho,\psi)=0\), conjugation gives

\[
\Lambda(\overline\rho,\overline\psi)=0.
\]

Applying the functional equation for \(\overline\psi\),

\[
\Lambda(\overline\rho,\overline\psi)
=
\varepsilon_{\overline\psi}
\Lambda(1-\overline\rho,\psi),
\]

so

\[
\Lambda(1-\overline\rho,\psi)=0.
\]

The gamma and conductor factors are finite and nonzero in \(0<\Re s<1\). Therefore

\[
L(1-\overline\rho,\chi^*)=0.
\]

Thus the reflected pair used above consists of zeros of the same primitive \(L\)-function even when

\[
\chi^*\ne\overline{\chi^*}.
\]

---

# 11. Modulus \(1\), principal characters, and imprimitive deflation

## 11.1 Modulus \(1\)

For \(q=1\),

\[
f=1,\qquad \chi^*=1,\qquad \alpha_j=1,
\]

and

\[
L(s,\chi^*)=\zeta(s).
\]

The construction therefore includes the zeta case without alteration.

## 11.2 Principal characters

For the principal character \(\chi_0\bmod q\),

\[
L(s,\chi_0)
=
\zeta(s)\prod_{p\mid q}(1-p^{-s}).
\]

If \(s=\sigma+it\) with \(\sigma>0\), then

\[
|p^{-s}|=p^{-\sigma}<1.
\]

Hence \(1-p^{-s}\ne0\) on \(\Re s>0\). The nontrivial zeros in the critical strip are exactly the zeta zeros, with multiplicity.

## 11.3 General imprimitive characters

If \(\chi\bmod q\) is induced by \(\chi^*\bmod f\), then

\[
L(s,\chi)
=
L(s,\chi^*)
\prod_{\substack{p\mid q\\p\nmid f}}
\left(1-\chi^*(p)p^{-s}\right).
\]

For \(\sigma>0\),

\[
|\chi^*(p)p^{-s}|=p^{-\sigma}<1,
\]

so every deflation factor is nonzero. Thus

\[
\boxed{
Z(L(s,\chi))\cap\{\Re s>0\}
=
Z(L(s,\chi^*))\cap\{\Re s>0\},
}
\]

including multiplicity. The possible pole at \(s=1\) for principal characters is not a zero and does not affect this statement.

---

# 12. Exact rational and finite-coordinate witnesses

Take the formal off-line strip point

\[
s=\frac34,\qquad
s^\#=\frac14,\qquad
a=\frac14,\qquad\gamma=0.
\]

This is not asserted to be an \(L\)-zero. It is an exact witness that the functional-analytic axioms admit an off-line parameter.

The norms are

\[
\|m_{\pm1/4,0}\|_H^2=\frac{16}{15},
\]

\[
B\!\left(\frac14\right)=\frac{11}{315},
\]

\[
\|v_{\chi,3/4}\|_\chi^2
=
\|v_{\chi,1/4}\|_\chi^2
=
\frac{326}{315},
\]

and

\[
\|v_{\chi,3/4}-v_{\chi,1/4}\|_\chi^2
=
\frac2{15}.
\]

At time \(u=\log16\), the three mode moduli are

\[
16^{-3/4}=\frac18,\qquad
16^{-1}=\frac1{16},\qquad
16^{-5/4}=\frac1{32}.
\]

Both off-line modes are strict contractions.

For \(q=1\), the \(2\times2\) rectangular truncation of the Euler packet is

\[
\left(\frac34,\frac38,\frac38,\frac3{16}\right),
\]

with squared norm

\[
\frac{225}{256}.
\]

After normalization it is

\[
z=\left(\frac45,\frac25,\frac25,\frac15\right),
\qquad z^Tz=1.
\]

The corresponding exact Euler-coordinate projection is

\[
P=zz^T
=
\frac1{25}
\begin{pmatrix}
16&8&8&4\\
8&4&4&2\\
8&4&4&2\\
4&2&2&1
\end{pmatrix},
\qquad
P^2=P.
\]

Replacing the all-Euler packet \(d_\chi\) by this normalized four-coordinate packet gives a literal semilocal variant of the construction; every proof above is unchanged.

For a sharp semigroup witness in the \(q=1\) core, take

\[
h=\mathbf1_{[\log16,\log32]}.
\]

Then

\[
\|h\|_H^2=\frac3{2048},
\]

while

\[
S(\log16)h
=
\frac1{16}\mathbf1_{[0,\log2]},
\]

and

\[
\|S(\log16)h\|_H^2
=
\frac1{256}\cdot\frac38
=
\frac3{2048}.
\]

Thus \(\|S(u)\|=1\) is attained.

---

# 13. Python exact checks

```python
from fractions import Fraction as Q

a = Q(1, 4)
x = a * a

mode_norm2 = Q(1) / (Q(1) - x)
B = x * (x + 2) / ((1 - x) * (4 - x))
tag_norm2 = 1 + B
pair_distance2 = 2 * x / (1 - x)

assert mode_norm2 == Q(16, 15)
assert B == Q(11, 315)
assert tag_norm2 == Q(326, 315)
assert pair_distance2 == Q(2, 15)

# Eigenvalue moduli at u = log(16)
mu_plus = Q(1, 8)
mu_center = Q(1, 16)
mu_minus = Q(1, 32)

assert mu_plus < 1
assert mu_center < 1
assert mu_minus < 1
assert mu_plus * mu_minus == Q(1, 256)  # e^{-2u}

# N x N rectangular all-Euler packet truncations:
# norm^2 = (1 - 4^{-N})^2
for N in range(1, 8):
    geom = sum((Q(1, 4**j) for j in range(1, N + 1)), Q(0))
    assert 9 * geom * geom == (1 - Q(1, 4**N))**2

raw = [Q(3, 4), Q(3, 8), Q(3, 8), Q(3, 16)]
assert sum((t*t for t in raw), Q(0)) == Q(225, 256)

z = [Q(4, 5), Q(2, 5), Q(2, 5), Q(1, 5)]
assert sum((t*t for t in z), Q(0)) == 1

P = [[z[i] * z[j] for j in range(4)] for i in range(4)]

def mm(A, B):
    return [
        [
            sum((A[i][k] * B[k][j] for k in range(len(B))), Q(0))
            for j in range(len(B[0]))
        ]
        for i in range(len(A))
    ]

assert mm(P, P) == P
assert P == [list(row) for row in zip(*P)]  # symmetric

# Sharp weighted-shift witness
before = Q(3, 2048)
after = Q(1, 256) * Q(3, 8)
assert before == after
```

---

# 14. Lean/Mathlib rational checks

```lean
import Mathlib

example :
    (1 / (1 - (1 / 4 : ℚ)^2)) = (16 / 15 : ℚ) := by
  norm_num

example :
    ((1 / 4 : ℚ)^2 * ((1 / 4 : ℚ)^2 + 2) /
      ((1 - (1 / 4 : ℚ)^2) * (4 - (1 / 4 : ℚ)^2)))
      = (11 / 315 : ℚ) := by
  norm_num

example :
    (1 + (11 / 315 : ℚ)) = (326 / 315 : ℚ) := by
  norm_num

example :
    (2 * (1 / 4 : ℚ)^2 / (1 - (1 / 4 : ℚ)^2))
      = (2 / 15 : ℚ) := by
  norm_num

example :
    ((3 / 4 : ℚ)^2
      + (3 / 8)^2
      + (3 / 8)^2
      + (3 / 16)^2)
      = (225 / 256 : ℚ) := by
  norm_num

example :
    ((4 / 5 : ℚ)^2
      + (2 / 5)^2
      + (2 / 5)^2
      + (1 / 5)^2)
      = 1 := by
  norm_num

example :
    (1 / 256 : ℚ) * (3 / 8) = 3 / 2048 := by
  norm_num

structure V4 where
  x0 : ℚ
  x1 : ℚ
  x2 : ℚ
  x3 : ℚ

def proj4 (x : V4) : V4 :=
  let t : ℚ := (4*x.x0 + 2*x.x1 + 2*x.x2 + x.x3) / 5
  ⟨4*t/5, 2*t/5, 2*t/5, t/5⟩

example (x : V4) : proj4 (proj4 x) = proj4 x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  apply V4.ext <;> simp [proj4] <;> ring
```

---

# 15. Final hypothesis audit

| `PO-000` requirement | Verification |
|---|---|
| Genuine normed carrier | \(X_\chi=\ell^2(I;H_f)\oplus_2\ell^2(I;H_f)\), a positive-definite Hilbert space |
| Arithmetic construction | Prime-logarithmic dense core, prime-power labels, and all Euler coefficients \(\chi^*(p_j)^m\) |
| \(C_0\) contraction semigroup | \(U_\chi(u)F(t)=e^{-u}F(t+u)\), with exact norm \(1\) |
| Explicit retraction | \(\Pi_\chi(F^0,F^\perp)=(P_\chi F^0,0)\) |
| Idempotence | \(\Pi_\chi^2=\Pi_\chi\) |
| Lipschitz constant | \(L=1\) |
| `transfer_of_lipschitz` | Holds unconditionally; a stronger residual estimate also holds |
| Concrete observer system | Singleton identity observer; weighted Fourier observer is an isometric alternative |
| Observer contractivity | Equality of norms |
| `htrivial` | Holds unconditionally |
| Both reflected partners in-domain | Exact norm \(1+B(a)<\infty\) |
| Partners nonzero and observed | Central component and its observed norm equal \(1\) |
| Complex-character reflection | Conjugation plus the functional equation gives \(1-\bar\rho\) for the same \(\chi^*\) |
| Modulus \(1\) | Gives the zeta carrier |
| Principal characters | Finite omitted Euler factors are nonzero on \(\Re s>0\) |
| Imprimitive deflation | Primitive and imprimitive zeros agree on \(\Re s>0\) |
| Contraction forces GRH | No; both reflected modes are strict contractions |
| `htrivial` forces GRH | No; it applies only after `AllGreen` is known |
| Universal zero-defect `AllGreen` | Equivalent to GRH, not supplied by `PO-000` |

Hence the requested unconditional statement is the **Carrier Existence and Decoupling Theorem**: every formal `PO-000` hypothesis holds, both members of every reflected zero pair remain finite, nonzero, and observable, and the missing arithmetic implication is precisely that zero-generated defects are `AllGreen`.