**Status.** I do not obtain a proof of full Dirichlet GRH, and I do not claim a literature-new theorem. The strongest unconditional result reached is a no-loss arithmetic transfer criterion: the primes determine a scalar transfer function in which every zero appears as a genuine pole, and an off-line zero necessarily creates exponential coefficient growth. What remains missing is an independently proved positive conservation law preventing that growth.

## 1. Unconditional no-loss prime transfer theorem

Let \(\chi\) be a Dirichlet character and \(\chi^\ast\) its inducing primitive character, of conductor \(f\). Set
\[
a=\frac{1-\chi^\ast(-1)}2,\qquad
\delta=
\begin{cases}
1,&\chi^\ast=\mathbf 1\text{ of conductor }1,\\
0,&\text{otherwise}.
\end{cases}
\]
Define
\[
\xi_{\chi^\ast}(s)
=[s(s-1)]^\delta
\left(\frac f\pi\right)^{(s+a)/2}
\Gamma\!\left(\frac{s+a}{2}\right)L(s,\chi^\ast).
\]
This is entire and its zeros are precisely the nontrivial zeros of \(L(s,\chi^\ast)\).

Fix \(x>1\), put \(c=2x-1\), and define
\[
s_x(z)=\frac{x+(x-1)z}{1-z}
=x+\frac{cz}{1-z},
\qquad
z_x(s)=\frac{s-x}{s+x-1}.
\]
Then \(s_x\) maps \(|z|<1\) conformally onto \(\Re s>\tfrac12\).

Define the transfer germ
\[
F_{\chi,x}(z)
=s_x'(z)\frac{\xi_{\chi^\ast}'}{\xi_{\chi^\ast}}(s_x(z))
=\sum_{n\ge0}B_{n,\chi}(x)z^n.
\]

### Theorem

For every \(n\ge0\),
\[
B_{n,\chi}(x)
=A_{n,\chi}(x)
-c\sum_{m\ge2}
\frac{\Lambda(m)\chi^\ast(m)}{m^x}
L_n^{(1)}(c\log m),
\tag{1}
\]
where the prime sum is absolutely convergent,
\[
\begin{aligned}
A_{n,\chi}(x)
=[z^n]\frac{c}{(1-z)^2}\bigg[
&\delta\left(\frac1{s_x(z)}+\frac1{s_x(z)-1}\right)
+\frac12\log\frac f\pi\\
&+\frac12\psi\!\left(\frac{s_x(z)+a}{2}\right)
\bigg],
\end{aligned}
\tag{2}
\]
and \(L_n^{(1)}\) is a generalized Laguerre polynomial.

If \(\rho\) is a zero of multiplicity \(m_\rho\), then \(F_{\chi,x}\) has a pole at
\[
z_\rho=\frac{\rho-x}{\rho+x-1}
\]
with
\[
\operatorname*{Res}_{z=z_\rho}F_{\chi,x}(z)=m_\rho\ne0.
\tag{3}
\]
Moreover,
\[
1-|z_\rho|^2
=\frac{(2x-1)(2\Re\rho-1)}
       {|\rho+x-1|^2}.
\tag{4}
\]
Consequently,
\[
\boxed{
\operatorname{GRH}(\chi^\ast)
\iff
\limsup_{n\to\infty}|B_{n,\chi}(x)|^{1/n}\le1.
}
\tag{5}
\]
In particular, every zero with \(\Re\rho>\tfrac12\) forces
\[
\limsup_{n\to\infty}|B_{n,\chi}(x)|^{1/n}
\ge
\left|\frac{\rho+x-1}{\rho-x}\right|>1.
\tag{6}
\]

### Proof

For \(\Re s>1\),
\[
\frac{L'}{L}(s,\chi^\ast)
=-\sum_{m\ge2}\frac{\Lambda(m)\chi^\ast(m)}{m^s},
\]
absolutely and locally uniformly. Therefore
\[
\frac{\xi_{\chi^\ast}'}{\xi_{\chi^\ast}}(s)
=
\delta\left(\frac1s+\frac1{s-1}\right)
+\frac12\log\frac f\pi
+\frac12\psi\!\left(\frac{s+a}{2}\right)
-\sum_{m\ge2}\frac{\Lambda(m)\chi^\ast(m)}{m^s}.
\tag{7}
\]
Since
\[
s_x'(z)=\frac{c}{(1-z)^2},
\]
substitution into (7) gives the archimedean contribution (2). For the prime contribution,
\[
m^{-s_x(z)}
=m^{-x}\exp\!\left(-c\log m\,\frac{z}{1-z}\right).
\]
The generating identity
\[
\frac1{(1-z)^2}
\exp\!\left(-y\frac z{1-z}\right)
=\sum_{n\ge0}L_n^{(1)}(y)z^n
\]
then gives (1). For fixed \(n\), \(L_n^{(1)}(c\log m)\) is a polynomial in \(\log m\), so the sum converges absolutely when \(x>1\).

If
\[
\xi_{\chi^\ast}(s)=(s-\rho)^{m_\rho}u(s),
\qquad u(\rho)\ne0,
\]
then near \(z_\rho\),
\[
F_{\chi,x}(z)
=\frac{m_\rho s_x'(z)}{s_x(z)-\rho}+O(1)
=\frac{m_\rho}{z-z_\rho}+O(1).
\]
This proves (3). In particular, the pole contributes
\[
-\frac{m_\rho}{z_\rho}
\sum_{n\ge0}\left(\frac z{z_\rho}\right)^n,
\]
so it cannot be canceled locally or projected to zero by this scalar transfer.

A direct calculation gives
\[
\Re s_x(z)-\frac12
=\frac{2x-1}{2}\frac{1-|z|^2}{|1-z|^2},
\]
which proves the mapping assertion and, on substituting \(z=z_\rho\), equation (4).

The functional equation and conjugation are
\[
\xi_{\chi^\ast}(s)
=\varepsilon_{\chi^\ast}\xi_{\bar\chi^\ast}(1-s),
\qquad
\overline{\xi_{\chi^\ast}(\bar s)}
=\xi_{\bar\chi^\ast}(s).
\]
Thus the zero set of \(\xi_{\chi^\ast}\) is stable under
\[
\rho\longmapsto1-\bar\rho,
\]
and
\[
z_x(1-\bar\rho)
=\frac1{\overline{z_x(\rho)}}.
\tag{8}
\]
Hence every off-line pair has one member strictly inside the unit disk.

Let \(R\) be the Taylor radius of \(F_{\chi,x}\). Cauchy–Hadamard gives
\[
R^{-1}=\limsup_{n\to\infty}|B_{n,\chi}(x)|^{1/n}.
\]
A zero with \(\Re\rho>\tfrac12\) gives a genuine pole with
\(|z_\rho|<1\), so \(R\le |z_\rho|\), proving (6). Conversely, if
\(R\ge1\), there is no zero with real part \(>\tfrac12\); symmetry under
\(\rho\mapsto1-\bar\rho\) then rules out zeros with real part
\(<\tfrac12\). This proves (5). ∎

This theorem supplies the **observability/non-annihilation portion of the second hard arrow**: every zero is visible with nonzero residue. It does not turn that pole into a vector of positive Hilbert norm, and it supplies no positive conservation law.

---

## 2. Where the information is lost

For an off-line pair
\[
\rho,\qquad \rho'=1-\bar\rho,
\]
the full transfer object retains the two separate poles
\[
(z_\rho,z_{\rho'}).
\]
The functional-equation projection retains only
\[
z_{\rho'}=\frac1{\bar z_\rho},
\qquad
z_\rho\overline{z_{\rho'}}=1.
\tag{9}
\]
Equation (9) holds for every possible value of \(|z_\rho|\). It therefore erases the distinction between
\[
|z_\rho|<1,\qquad |z_\rho|=1,\qquad |z_\rho|>1.
\]
By (4), that is exactly the sign of \(2\Re\rho-1\).

The smallest successful lift is therefore to retain an individual pole radius, or equivalently the coefficient-growth coordinate
\[
\limsup |B_{n,\chi}(x)|^{1/n}.
\]
Formula (1) shows that arithmetic determines this coordinate. However, arithmetic has not supplied the inequality forcing it to be at most \(1\).

---

## 3. The exact conditional shirt equation

Suppose the transfer function admitted a minimal state realization in which each pole produced a nonzero eigenvector
\[
A_\chi v_{\chi,\rho}
=\lambda_\rho v_{\chi,\rho},
\qquad
\lambda_\rho=\frac1{z_\rho}
=\frac{\rho+x-1}{\rho-x},
\]
and suppose there were a positive metric \(P_\chi>0\), defined on all these states, satisfying
\[
A_\chi^\ast P_\chi A_\chi=P_\chi.
\]
Then
\[
0=(|\lambda_\rho|^2-1)
   \langle P_\chi v_{\chi,\rho},v_{\chi,\rho}\rangle.
\]
But
\[
|\lambda_\rho|^2-1
=\frac{(2x-1)(2\Re\rho-1)}{|\rho-x|^2}.
\]
Thus one would obtain
\[
\boxed{
(2\Re\rho-1)\mathcal E_{\chi,\rho}=0,
\qquad
\mathcal E_{\chi,\rho}
=
\frac{2x-1}{|\rho-x|^2}
\langle P_\chi v_{\chi,\rho},v_{\chi,\rho}\rangle>0.
}
\tag{10}
\]

This is the requested shirt equation, but only conditionally. The residue theorem proves that a genuine minimal transfer realization cannot cancel the pole. It does not construct the eigenvector and positive metric in an admissible infinite-dimensional Hilbert space.

---

## 4. First failed inference

The first attempted inference was to use \(\Lambda(m)\ge0\) in (1) to prove
\[
\boxed{
\limsup_{n\to\infty}
\left|
A_{n,\chi}(x)
-c\sum_{m\ge2}
\frac{\Lambda(m)\chi^\ast(m)}{m^x}
L_n^{(1)}(c\log m)
\right|^{1/n}
\stackrel{?}{\le}1.
}
\tag{11}
\]
It fails for three concrete reasons:

1. For complex characters, \(\chi^\ast(m)\) has nontrivial phases.
2. Even for \(\zeta\), \(L_n^{(1)}(y)\) changes sign.
3. The archimedean and prime terms undergo essential cancellation; they are not separate positive Gram terms.

More decisively, (5) says that (11) is itself equivalent to GRH. Calling it a “prime-growth estimate” would only rename the conjecture. This failure rules out naive coefficientwise positivity based solely on the one-point coefficients \(\Lambda(m)\chi^\ast(m)\).

### Li coefficients show the same obstruction

At \(x=1\),
\[
s_1(z)=\frac1{1-z},
\qquad
\frac d{dz}\log\xi_{\chi^\ast}\!\left(\frac1{1-z}\right)
=\sum_{n\ge1}\lambda_n(\chi^\ast)z^{n-1},
\]
where
\[
\lambda_n(\chi^\ast)
=
\frac1{(n-1)!}
\left.
\frac{d^n}{ds^n}
\bigl[s^{n-1}\log\xi_{\chi^\ast}(s)\bigr]
\right|_{s=1}.
\]
Equivalently,
\[
\lambda_n(\chi^\ast)
=\sum_\rho^\ast
\left[1-\left(1-\frac1\rho\right)^n\right].
\]
For complex characters the correct criterion is
\[
\boxed{
\operatorname{GRH}(\chi^\ast)
\iff
\Re\lambda_n(\chi^\ast)\ge0
\quad\text{for every }n\ge1.
}
\tag{12}
\]
Also,
\[
\lambda_n(\bar\chi^\ast)
=\overline{\lambda_n(\chi^\ast)}.
\]
The equality
\[
\lambda_{n+1}(\chi^\ast)=\lim_{x\downarrow1}B_{n,\chi}(x)
\]
is an Abel limit of the complete expression (1); its prime and pole terms must not be separated at \(x=1\).

For a paired zero, let
\[
w=1-\frac1\rho=re^{i\theta}.
\]
The partner \(1-\bar\rho\) gives \(1/\bar w\), so the pair contributes to
\(\Re\lambda_n\)
\[
2-(r^n+r^{-n})\cos(n\theta).
\tag{13}
\]
This may be positive for many individual \(n\) despite \(r\ne1\). The full Li converse uses all \(n\), phase approximation, and exponential dominance. Proving all inequalities in (12) from primes is exactly the missing step.

---

## 5. Non-even autocorrelation: the explicit-formula obstruction

Let \(g\in C_c^\infty(\mathbb R)\) be complex, with no evenness restriction, and set
\[
\widetilde g(u)=\overline{g(-u)},\qquad h=g*\widetilde g.
\]
Thus
\[
h(u)=\int_{\mathbb R}g(v)\overline{g(v-u)}\,dv,
\qquad h(-u)=\overline{h(u)}.
\]
Define
\[
G(s)=\int_{\mathbb R}g(u)e^{(s-1/2)u}\,du,
\qquad
H(s)=\int_{\mathbb R}h(u)e^{(s-1/2)u}\,du.
\]
Then
\[
H(s)=G(s)\overline{G(1-\bar s)}
\]
and, on the critical line,
\[
H\!\left(\frac12+it\right)
=\left|G\!\left(\frac12+it\right)\right|^2.
\]

The characterwise explicit formula is
\[
\begin{aligned}
Q_\chi(g)
:=\sum_{\rho_{\chi^\ast}}H(\rho_{\chi^\ast})
={}&
\delta[H(0)+H(1)]
+\log\frac f\pi\,h(0)\\
&+\frac1{2\pi}\int_{-\infty}^{\infty}
\left|G\!\left(\frac12+it\right)\right|^2
\Re\psi\!\left(\frac{1/2+a+it}{2}\right)\,dt\\
&-\sum_{m\ge2}\frac{\Lambda(m)}{\sqrt m}
\left[
\chi^\ast(m)h(\log m)
+\bar\chi^\ast(m)h(-\log m)
\right].
\end{aligned}
\tag{14}
\]
The prime sum is finite because \(h\) has compact support. Formula (14) follows by integrating the logarithmic derivative on \(\Re s>1\), shifting the contour, applying the functional equation on the second vertical line, and using Mellin inversion. Rapid vertical decay of \(G\) removes the horizontal integrals.

The characterwise Weil criterion is
\[
\boxed{
\operatorname{GRH}(\chi^\ast)
\iff
Q_\chi(g)\ge0
\quad\text{for every complex }g\in C_c^\infty(\mathbb R).
}
\tag{15}
\]
Thus the exact unproved arithmetic inequality is
\[
\begin{aligned}
&\delta[H(0)+H(1)]
+\log\frac f\pi\,h(0)
+\frac1{2\pi}\int
|G(1/2+it)|^2
\Re\psi\!\left(\frac{1/2+a+it}{2}\right)\,dt\\
&\hspace{15mm}\stackrel{?}{\ge}
2\Re\sum_{m\ge2}
\frac{\Lambda(m)\chi^\ast(m)}{\sqrt m}h(\log m)
\qquad\text{for every }g.
\end{aligned}
\tag{16}
\]
Proving (16) is equivalent to GRH, so it cannot be imported as “explicit-formula positivity.”

Indeed, for an off-line pair
\[
\rho'=1-\bar\rho,
\]
the zero-side contribution is
\[
G(\rho)\overline{G(\rho')}
+
G(\rho')\overline{G(\rho)}
=
2\Re\!\left(G(\rho)\overline{G(\rho')}\right).
\tag{17}
\]
This is a hyperbolic Hermitian plane, not
\[
|G(\rho)|^2+|G(\rho')|^2.
\]
Non-even autocorrelation exposes the two coordinates separately, but arithmetic still supplies only an indefinite pairing.

Although this construction is quadratic in \(g\), its prime side still uses only the same one-point coefficients \(\Lambda(m)\chi^\ast(m)\). It is therefore a diagnostic lift, not genuinely new two-prime arithmetic.

---

## 6. A genuinely distinct second route and its failure

The next unused information is quadratic prime-pair data. For any finitely supported sequence \(a_n\), character orthogonality gives the exact positive identity
\[
\begin{aligned}
\sum_{\chi\bmod q}
\left|
\sum_n a_n\Lambda(n)\chi(n)
\right|^2
&=
\varphi(q)
\sum_{\substack{m\equiv n\pmod q\\(mn,q)=1}}
a_m\overline{a_n}\Lambda(m)\Lambda(n)\\
&\ge0.
\end{aligned}
\tag{18}
\]
This really does contain two-point arithmetic discarded by the logarithmic-derivative route.

However, (18) has no established spectral identity whose states are the individual zeros of \(L(s,\chi)\). The simplest multiplicative quadratic lift is Rankin–Selberg:
\[
L(s,\chi\times\bar\chi)
=
\prod_{p\nmid q}(1-p^{-s})^{-1},
\]
which is just a principal \(L\)-function with local factors removed. It loses the phase of \(\chi\) and has no known injection
\[
\rho\in Z(L(s,\chi))
\longmapsto
\text{nonzero Rankin--Selberg state}.
\]
Thus this route obtains positivity but fails the second hard arrow.

A successful use of genuinely new two-point arithmetic would have to prove, character by character, a factorization such as
\[
Q_\chi(g)=\sum_j|\ell_{\chi,j}(g)|^2,
\tag{19}
\]
including the conductor, gamma, and pole terms, together with a proof that no quotient or null space kills evaluation at any actual zero. Equivalently, a cohomological construction would need:

- a class \(c_{\chi,\rho}\) for every zero;
- an injection proving \(c_{\chi,\rho}\ne0\);
- a positive Hodge pairing;
- an arithmetic evolution preserving that pairing.

No such factorization or injection is presently obtained from known prime-pair identities.

---

## 7. Mandatory character cases

### Complex characters

If \(\chi^\ast\ne\bar\chi^\ast\) and \(\rho\) is a zero of \(L(s,\chi^\ast)\), then
\[
\begin{array}{c|c}
L(s,\chi^\ast)&L(s,\bar\chi^\ast)\\ \hline
\rho,\;1-\bar\rho&
\bar\rho,\;1-\rho.
\end{array}
\]
Thus \(1-\rho\) belongs to the conjugate character, while
\(1-\bar\rho\) belongs to the original character. Moreover,
\[
B_{n,\bar\chi}(x)=\overline{B_{n,\chi}(x)},
\qquad
\lambda_n(\bar\chi^\ast)
=\overline{\lambda_n(\chi^\ast)}.
\]
This is why the complex-character Li criterion is
\(\Re\lambda_n(\chi^\ast)\ge0\), not \(\lambda_n(\chi^\ast)\ge0\).

### Principal character and modulus one

For the unique character modulo \(1\),
\[
\xi_{\mathbf1}(s)
=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s).
\]
At \(s=0\),
\[
s(s-1)\sim-s,\qquad
\Gamma(s/2)\sim\frac2s,\qquad
\zeta(0)=-\frac12,
\]
so
\[
\xi_{\mathbf1}(0)=1.
\]
At \(s=1\),
\[
(s-1)\zeta(s)\to1,\qquad
\pi^{-1/2}\Gamma(1/2)=1,
\]
so
\[
\xi_{\mathbf1}(1)=1.
\]
Thus the poles at \(0\) and \(1\) are canceled without inserting zeros.

For the principal character modulo \(q\),
\[
L(s,\chi_0)=\zeta(s)\prod_{p\mid q}(1-p^{-s}).
\]
The added factors vanish only when \(|p^{-s}|=1\), hence only on
\(\Re s=0\). They add no zeros in the open critical strip.

### Primitive-to-imprimitive deflation

If \(\chi\) is induced by \(\chi^\ast\), then
\[
L(s,\chi)
=
L(s,\chi^\ast)
\prod_{p\mid q}
\left(1-\chi^\ast(p)p^{-s}\right),
\]
where factors with \(\chi^\ast(p)=0\) equal \(1\). If a nontrivial extra factor vanishes, then
\[
p^{-s}=\chi^\ast(p)^{-1}.
\]
Since \(|\chi^\ast(p)|=1\),
\[
p^{-\Re s}=1,
\]
so \(\Re s=0\). Therefore, with multiplicities,
\[
Z(L(s,\chi))\cap\{\Re s>0\}
=
Z(L(s,\chi^\ast))\cap\{\Re s>0\},
\]
apart from the standard pole at \(s=1\) in the principal case. Hence the primitive analysis covers every imprimitive character.

---

## 8. Circularity audit and conclusion

- The transfer theorem uses only the Euler product in \(\Re s>1\), the standard completion and functional equation, and elementary complex analysis.
- The residue \(m_\rho\ne0\) is an observable multiplicity, not a positive Hilbert norm.
- The coefficient bound (11), Li positivity (12), and Weil positivity (15) were identified explicitly as equivalents of GRH and were not assumed.
- No unweighted unitary space was used in which off-line modes leave the domain.
- No exponential weight was used to trade conservation for a strip bound.
- Complex, principal, modulus-one, and imprimitive characters were treated separately.
- Two-point arithmetic gives genuine positivity, but no established zero-to-state correspondence.

Thus the honest outcome is
\[
\boxed{\text{The primes determine every radial zero mode, and an off-line zero forces exponential growth.}}
\]
What the established arithmetic conserves is the reciprocal pairing (9), or equivalently an indefinite hyperbolic form. No positive conserved arithmetic energy containing every zero state has been constructed. Producing that energy—and proving that every zero has nonzero size in it—is exactly the unresolved content of full Dirichlet GRH.