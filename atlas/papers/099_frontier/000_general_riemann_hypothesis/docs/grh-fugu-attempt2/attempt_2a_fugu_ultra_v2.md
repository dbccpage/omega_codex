## Unconditional output of Attempt 2A

Let \(\chi\bmod q\) be induced by the primitive character \(\chi^*\bmod f\), and put
\[
a_\chi:=\Theta_{\chi^*}-\frac12,
\qquad
\Theta_{\chi^*}:=\sup_{\rho}\Re\rho,
\]
where \(\rho\) ranges over the nontrivial zeros of \(L(s,\chi^*)\).

Neither the corrected Vaughan decomposition nor the standard amplified multiplicative-large-sieve argument proves
\[
D_\chi(u)\ll e^{\alpha u}\qquad(\alpha<\tfrac12).
\]
Consequently, neither proves the per-zero shirt equation
\[
(2\Re\rho-1)\mathscr E_{\chi,\rho}=0.
\]

The strongest unconditional conclusions are:

\[
\boxed{
\inf\{\alpha:D_\chi(u)=O(e^{\alpha u})\}
=\Theta_{\chi^*}-\frac12,
\qquad
\operatorname{GRH}(\chi)\iff D_\chi(u)=O_\chi(1).
}
\tag{1}
\]

\[
\boxed{
\inf\{\sigma:\mathcal E_\chi(\sigma)<\infty\}
=\Theta_{\chi^*}-\frac12.
}
\tag{2}
\]

If \(a_\chi\) is attained, then
\[
\boxed{
\lim_{\varepsilon\downarrow0}
2\varepsilon\,\mathcal E_\chi(a_\chi+\varepsilon)
=
\sum_{\substack{\rho\\
\Re\rho=1/2+a_\chi}}
m_\rho^2
e^{\,2(a_\chi^2-(\Im\rho)^2)}.
}
\tag{3}
\]

Finally, for \(u\ge0\) and \(Q\ge2\),
\[
\boxed{
\sum_{q\le Q}\sideset{}{^*}\sum_{\chi\bmod q}
|D_\chi(u)|^2
\ll (Q^2+e^u)(1+u).
}
\tag{4}
\]
Thus, with \(Q\asymp e^{u/2}\), the root-mean-square size over primitive characters of conductor at most \(Q\) is \(O(\sqrt{u})\).

Equations (1)–(3) provide the analytic zero-detection arrow and a strictly positive modal energy. Equation (4) provides the arithmetic family-average arrow. The missing arrow is fixed-character cancellation.

---

# I. Complete Dirichlet theory

## 1. Imprimitive correction and its local zeros

The Euler-factor relation is
\[
L(s,\chi)=L(s,\chi^*)
\prod_{\substack{p\mid q\\p\nmid f}}
\left(1-\chi^*(p)p^{-s}\right).
\tag{5}
\]
The principal indicators for \(\chi\) and \(\chi^*\) agree. Hence
\[
\boxed{
D_\chi(u)-D_{\chi^*}(u)
=
-\sum_{\substack{p\mid q\\p\nmid f}}
\sum_{k\ge1}
\frac{\chi^*(p)^k\log p}{p^{k/2}}
G(u-k\log p).
}
\tag{6}
\]

For \(h=\log p\), set
\[
H(v):=e^{v/2}|G(v)|.
\]
Then
\[
p^{-k/2}|G(u-kh)|
=e^{-u/2}H(u-kh).
\]
Since \(H\) has Gaussian decay,
\[
\sup_{u\in\mathbb R}\sum_{k\ge1}H(u-kh)<\infty.
\]
There are only finitely many omitted primes, so
\[
\boxed{
D_\chi(u)-D_{\chi^*}(u)=O_q(e^{-u/2}),
\qquad u\ge0.
}
\tag{7}
\]

These terms exactly encode the zeros of the omitted Euler factors. If
\[
\chi^*(p)=e^{i\theta_p},
\]
then
\[
1-\chi^*(p)p^{-s}=0
\]
at
\[
s_{p,j}=\frac{i(\theta_p-2\pi j)}{\log p},
\qquad j\in\mathbb Z.
\tag{8}
\]
All lie on \(\Re s=0\), or \(\Re(s-\tfrac12)=-\tfrac12\). If coincident local factors have total order \(r\), the transformed discrepancy has residue
\[
-r\,e^{(s_{p,j}-1/2)^2}\ne0.
\tag{9}
\]
Thus the local modes are genuine, but their time-domain size is \(e^{-u/2}\); they do not change the right growth abscissa.

## 2. Exact growth abscissa

For a complex primitive character, the functional equation followed by conjugation maps
\[
\rho\longmapsto1-\overline{\rho}
\]
inside the zero set of the same \(L(s,\chi^*)\). Therefore \(a_\chi\ge0\).

For every \(\eta>a_\chi\), shift the inverse Laplace contour to \(\Re z=\eta\). There are no nontrivial-zero poles on or to the right of that line. Moreover,
\[
|e^{(\eta+it)^2}|=e^{\eta^2-t^2},
\]
so the Gaussian suppresses the standard logarithmic-derivative growth on vertical lines and the horizontal contour pieces vanish. Hence
\[
D_{\chi^*}(u)=O_{\chi,\eta}(e^{\eta u}).
\tag{10}
\]
Equation (7) gives the same estimate for \(D_\chi\).

Conversely, suppose
\[
D_\chi(u)=O(e^{\alpha u})
\qquad(u\to+\infty).
\]
The positive-half-line Laplace transform is then holomorphic for \(\Re z>\alpha\); the negative-half-line contribution is entire because \(D_\chi(u)\) has Gaussian decay as \(u\to-\infty\). It therefore continues the supplied logarithmic-derivative expression into \(\Re z>\alpha\). A nontrivial zero with
\[
\Re(\rho-\tfrac12)>\alpha
\]
would produce the nonzero residue
\[
-m_\rho e^{(\rho-1/2)^2},
\]
which is impossible in a holomorphic half-plane. Thus \(a_\chi\le\alpha\). Together with (10), this proves (1).

If GRH holds, moving the contour to \(\Re z=-c\), \(0<c<1/2\), gives
\[
D_{\chi^*}(u)
=
-\sum_\rho m_\rho
e^{(\rho-1/2)^2+u(\rho-1/2)}
+O_{\chi,c}(e^{-cu}).
\tag{11}
\]
On GRH,
\[
\sum_\rho m_\rho
\left|e^{(\rho-1/2)^2}\right|
=
\sum_\rho m_\rho e^{-(\Im\rho)^2}<\infty,
\]
so the zero sum is bounded. Equation (7) handles imprimitive characters. Conversely, boundedness gives \(a_\chi=0\), and the symmetry \(\rho\mapsto1-\bar\rho\) then places every nontrivial zero on \(\Re s=1/2\).

The principal pole causes no exception: in
\[
-\frac{L'}{L}\left(\frac12+z,\chi_0\right)
-\frac1{z-1/2},
\]
the two singularities at \(z=1/2\) cancel and the bracket is evaluated by its removable continuation.

---

# II. Exact weighted Plancherel energy

Define
\[
\mathcal E_\chi(\sigma)
=
\int_{\mathbb R}e^{-2\sigma u}|D_\chi(u)|^2\,du.
\]

For \(\sigma>a_\chi\), choose \(a_\chi<\eta<\sigma\). Equation (10) makes \(e^{-\sigma u}D_\chi(u)\) integrable and square-integrable at \(+\infty\), while Gaussian decay handles \(-\infty\). Plancherel therefore yields
\[
\boxed{
\begin{aligned}
\mathcal E_\chi(\sigma)
&=\frac1{2\pi}\int_{\mathbb R}
e^{2(\sigma^2-t^2)}
\\
&\quad\times
\left|
-\frac{L'}{L}\left(\frac12+\sigma+it,\chi\right)
-\frac{\delta_{\chi=\chi_0}}
{\sigma-\frac12+it}
\right|^2dt .
\end{aligned}
}
\tag{12}
\]
For a principal character, the bracket at \((\sigma,t)=(1/2,0)\) is understood after the removable cancellation.

If \(\mathcal E_\chi(\sigma)<\infty\), Cauchy–Schwarz shows that
\[
\int_0^\infty e^{-zu}D_\chi(u)\,du
\]
is holomorphic for \(\Re z>\sigma\). Adding the entire negative-half-line contribution again excludes every nontrivial-zero pole with \(\Re(\rho-\tfrac12)>\sigma\). Hence \(\sigma\ge a_\chi\). This proves (2).

## Exact boundary blowup

Put
\[
z_\rho=\rho-\frac12=a_\rho+i\gamma_\rho,
\qquad
r_\rho=-m_\rho e^{z_\rho^2}.
\]
A contour shift to a line \(\Re z=-c\) with \(1/2<c<3/2\), avoiding trivial zeros, gives for \(u\ge0\)
\[
D_\chi(u)
=
\sum_{\rho\ \mathrm{nontrivial}}r_\rho e^{z_\rho u}
+R_\chi(u),
\tag{13}
\]
where
\[
R_\chi(u)=O_q(e^{-u/2}).
\]
Here \(R_\chi\) includes the local Euler-factor modes and any zero at \(s=0\). The residue series is absolutely convergent because
\[
\sum_\rho |r_\rho|
\ll\sum_\rho e^{-(\Im\rho)^2}<\infty.
\]

Assume \(a=a_\chi\) is attained. For \(\sigma=a+\varepsilon\), termwise integration gives
\[
\begin{aligned}
&2\varepsilon
\int_0^\infty e^{-2(a+\varepsilon)u}
\left|\sum_\rho r_\rho e^{z_\rho u}\right|^2du
\\
&\quad=
\sum_{\rho,\rho'}
r_\rho\overline{r_{\rho'}}
\frac{2\varepsilon}
{2\varepsilon+(a-a_\rho)+(a-a_{\rho'})
-i(\gamma_\rho-\gamma_{\rho'})}.
\end{aligned}
\tag{14}
\]
The fraction has modulus at most \(1\), so absolute summability permits dominated convergence. Its limit is nonzero exactly when
\[
a_\rho=a_{\rho'}=a,
\qquad
\gamma_\rho=\gamma_{\rho'}.
\]
Coincident zeros are already combined into their total multiplicity. The negative half-line and \(R_\chi\) contribute \(o(1)\) after multiplication by \(2\varepsilon\). Therefore
\[
\lim_{\varepsilon\downarrow0}
2\varepsilon\,\mathcal E_\chi(a+\varepsilon)
=
\sum_{\substack{\rho\\\Re\rho=1/2+a}}
|r_\rho|^2,
\]
which is (3). Equivalently,
\[
\mathcal E_\chi(a+\varepsilon)
=
\frac1{2\varepsilon}
\sum_{\substack{\rho\\\Re\rho=1/2+a}}
m_\rho^2e^{2(a^2-(\Im\rho)^2)}
+o(\varepsilon^{-1}).
\tag{15}
\]

Thus the natural per-mode energy is
\[
\boxed{
\mathscr E_{\chi,\rho}
:=
m_\rho^2
e^{2((\Re\rho-1/2)^2-(\Im\rho)^2)}
>0.
}
\tag{16}
\]
Multiplicity \(m_\rho\) enters as \(m_\rho^2\), because \(L'/L\) still has a simple pole with residue \(m_\rho\).

Plancherel proves positivity, but it does not prove
\[
(2\Re\rho-1)\mathscr E_{\chi,\rho}=0.
\]

---

# III. Unconditional family large-sieve conservation

Put
\[
a_n(u):=\frac{\Lambda(n)}{\sqrt n}G(u-\log n),
\qquad
P_\chi(u):=\sum_{n\ge2}a_n(u)\chi(n).
\]
Except for the primitive conductor-one principal character, \(D_\chi=P_\chi\).

Partition the \(n\)-sum into \(e^r<n\le e^{r+1}\). Elementary Chebyshev bounds give
\[
\sum_{e^r<n\le e^{r+1}}\frac{\Lambda(n)^2}{n}
\ll r+1.
\]
Consequently, if
\[
E_r(u):=
\sum_{e^r<n\le e^{r+1}}|a_n(u)|^2,
\]
then
\[
E_r(u)
\ll
(r+1)
\exp\!\left(
-\frac12\operatorname{dist}(u,[r,r+1])^2
\right).
\tag{17}
\]

The multiplicative large sieve gives
\[
\sum_{q\le Q}\frac q{\varphi(q)}
\sideset{}{^*}\sum_{\chi\bmod q}
\left|
\sum_{e^r<n\le e^{r+1}}a_n(u)\chi(n)
\right|^2
\ll
(Q^2+e^{r+1})E_r(u).
\tag{18}
\]
Minkowski's inequality in the character-indexed Hilbert space now gives
\[
\begin{aligned}
\left(
\sum_{q\le Q}\sideset{}{^*}\sum_\chi
|P_\chi(u)|^2
\right)^{1/2}
&\ll
\sum_{r\ge0}
\sqrt{r+1}\left(Q+e^{r/2}\right)
e^{-\operatorname{dist}(u,[r,r+1])^2/4}\\
&\ll
\sqrt{u+1}\left(Q+e^{u/2}\right).
\end{aligned}
\tag{19}
\]
Squaring proves the required \(Q^2+e^u\) dependence.

For the conductor-one character,
\[
\int_1^\infty x^{-1/2}G(u-\log x)\,dx
\le
\int_0^\infty x^{-1/2}G(u-\log x)\,dx
=e^{u/2+1/4},
\]
so its continuous term is absorbed. Hence (4) follows.

Integrating (4) from \(0\) to \(U\) gives
\[
\boxed{
\int_0^U
\sum_{q\le Q}\sideset{}{^*}\sum_{\chi\bmod q}
|D_\chi(u)|^2\,du
\ll
Q^2(U^2+U)+Ue^U.
}
\tag{20}
\]

Let
\[
\mathfrak N(Q)
=
\sum_{q\le Q}\sideset{}{^*}\sum_{\chi\bmod q}1
\asymp Q^2.
\]
Then
\[
\frac1{\mathfrak N(Q)}
\sum_{q\le Q}\sideset{}{^*}\sum_\chi|D_\chi(u)|^2
\ll
(1+u)\left(1+\frac{e^u}{Q^2}\right).
\tag{21}
\]
For \(Q\asymp e^{u/2}\),
\[
\boxed{
\left(
\frac1{\mathfrak N(Q)}
\sum_{q\le Q}\sideset{}{^*}\sum_\chi|D_\chi(u)|^2
\right)^{1/2}
\ll\sqrt{u+1}.
}
\tag{22}
\]

This is an unconditional family discrepancy bound at the requested average-GRH scale. It is not an individual-character estimate or a zero-density theorem.

---

# IV. Attack A: exact Vaughan identity and its failed lines

Let
\[
W_u(x):=x^{-1/2}G(u-\log x),
\qquad N=e^u.
\]

## 1. Exact identity

Define
\[
\mu_{\le V}(n)=\mu(n)1_{n\le V},
\qquad
\Lambda_{\le U}(n)=\Lambda(n)1_{n\le U}.
\]
The exact Vaughan identity is
\[
\boxed{
\Lambda
=
\Lambda_{\le U}
+\mu_{\le V}*\log
-\mu_{\le V}*\Lambda_{\le U}*{\bf1}
+\mu_{>V}*\Lambda_{>U}*{\bf1}.
}
\tag{23}
\]
Indeed,
\[
\mu_{\le V}*\log-\mu_{\le V}*\Lambda_{\le U}*{\bf1}
=
\mu_{\le V}*\Lambda_{>U}*{\bf1},
\]
and adding the last term gives
\[
\mu*\Lambda_{>U}*{\bf1}
=\Lambda_{>U},
\]
because \(\mu*{\bf1}\) is the convolution identity.

The third term is
\[
-\sum_{\substack{dm\mid n\\d\le V,\ m\le U}}
\mu(d)\Lambda(m),
\tag{24}
\]
not a sum restricted by \(dm=n\).

Define
\[
b_V(k):=\sum_{\substack{d\mid k\\d\le V}}\mu(d).
\]
For \(k>V\ge1\),
\[
\sum_{\substack{d\mid k\\d>V}}\mu(d)=-b_V(k),
\]
so the last term becomes
\[
-\sum_{\substack{mk=n\\m>U,\ k>V}}
\Lambda(m)b_V(k).
\tag{25}
\]

### Edge check: \(n=2p\)

Let \(p\) be prime and \(2\le U,V<p\). Then:

* \(\Lambda_{\le U}(2p)=0\);
* \((\mu_{\le V}*\log)(2p)=\log(2p)-\log p=\log2\);
* in (24), \(d=1,m=2\) contributes \(-\log2\), although \(dm=2\ne2p\);
* the Type-II term vanishes: \(m=p,k=2\) fails \(k>V\), while \(m=2,k=p\) fails \(m>U\).

Thus the right-hand side is \(0=\Lambda(2p)\). Replacing \(dm\mid n\) by \(dm=n\) gives the false value \(\log2\).

## 2. Exact Poisson bookkeeping

Set
\[
J_0(u):=\int_0^\infty W_u(x)\,dx,
\qquad
J_1(u):=\int_0^\infty \log x\,W_u(x)\,dx.
\]
Gaussian evaluation gives
\[
J_0(u)=e^{u/2+1/4},
\qquad
J_1(u)=(u+1)e^{u/2+1/4}.
\tag{26}
\]

The zero extension of \(W_u(ax)\) to \(x\le0\) is Schwartz. Poisson summation gives
\[
\sum_{r\ge1}W_u(ar)
=
\frac{J_0(u)}a+\mathcal R_0(a),
\tag{27}
\]
and
\[
\sum_{r\ge1}\log r\,W_u(ar)
=
\frac{J_1(u)-(\log a)J_0(u)}a+\mathcal R_1(a),
\tag{28}
\]
where
\[
\mathcal R_j(a)
=
\sum_{h\ne0}
\int_0^\infty
(\log x)^jW_u(ax)e^{-2\pi ihx}\,dx.
\tag{29}
\]

Writing \(X=N/a\) and scaling \(x=Xy\), repeated integration by parts yields, for every integer \(A\ge2\),
\[
\mathcal R_j(a)
\ll_{A,j}
N^{-1/2}X^{1-A}(1+|\log X|)^j,
\qquad X\ge1.
\tag{30}
\]

Define
\[
A_V:=\sum_{d\le V}\frac{\mu(d)}d,
\quad
C_V:=\sum_{d\le V}\frac{\mu(d)\log d}{d},
\quad
L_U:=\sum_{m\le U}\frac{\Lambda(m)}m,
\tag{31}
\]
and
\[
T_{II}(u;U,V)
:=
\sum_{\substack{m>U\\k>V}}
\Lambda(m)b_V(k)W_u(mk).
\tag{32}
\]
Applying (27)–(28) to (23) gives the exact identity
\[
\boxed{
\begin{aligned}
D(u)
={}&
\sum_{n\le U}\Lambda(n)W_u(n)
+\mathcal R_I(u;U,V)
-T_{II}(u;U,V)\\
&+J_0(u)
\left[(u+1-L_U)A_V-C_V-1\right]\\
&+\left[
J_0(u)-\int_1^\infty W_u(x)\,dx
\right],
\end{aligned}
}
\tag{33}
\]
where
\[
\mathcal R_I
=
\sum_{d\le V}\mu(d)\mathcal R_1(d)
-
\sum_{\substack{d\le V\\m\le U}}
\mu(d)\Lambda(m)\mathcal R_0(dm).
\tag{34}
\]

Thus the finite Type-I sum does not by itself equal the continuous main term. Its exact surviving main coefficient is
\[
B_{U,V}(u):=(u+1-L_U)A_V-C_V-1.
\tag{35}
\]

If
\[
U,V,UV\le N^{1-\varepsilon},
\]
then (30), Gaussian decay of the \(n\le U\) term, and
\[
J_0(u)-\int_1^\infty W_u(x)\,dx=O_H(N^{-H})
\]
give, for every fixed \(H\),
\[
\boxed{
D(u)
=
e^{1/4}N^{1/2}B_{U,V}(u)
-T_{II}(u;U,V)
+O_{\varepsilon,H}(N^{-H}).
}
\tag{36}
\]

Equation (36) is the exact symbolic line that must be beaten.

## 3. Type-I failed line

Elementary absolute estimates give
\[
A_V\ll1+\log V,\qquad
C_V\ll(1+\log V)^2,\qquad
L_U\ll1+\log U.
\]
For \(U,V\le N\),
\[
e^{1/4}N^{1/2}|B_{U,V}(u)|
\ll N^{1/2}(1+u)^2.
\tag{37}
\]
No fixed saving in the exponent results.

To prove \(D(u)\ll N^{1/2-\delta}\) by separate estimation would require
\[
B_{U,V}(u)\ll N^{-\delta}
\tag{38}
\]
and
\[
T_{II}(u;U,V)\ll N^{1/2-\delta}.
\tag{39}
\]
More generally, a joint argument must prove the new correlation
\[
T_{II}(u;U,V)
=
e^{1/4}N^{1/2}B_{U,V}(u)
+O(N^{1/2-\delta}).
\tag{40}
\]
The identity itself supplies no such estimate.

## 4. Type-II failed line

Since
\[
|b_V(k)|\le\tau(k),
\]
one obtains
\[
\begin{aligned}
|T_{II}|
&\le
\sum_nW_u(n)
\sum_{m\mid n}\Lambda(m)\tau(n/m)\\
&\le
\sum_nW_u(n)\tau(n)\log n\\
&\ll N^{1/2}(1+u)^2.
\end{aligned}
\tag{41}
\]
The last estimate follows from
\[
\sum_{n\le x}\tau(n)\ll x\log(2x)
\]
and logarithmic block summation.

On a block \(m\asymp M\), \(k\asymp K\), \(MK\asymp N\),
\[
\sum_{m\asymp M}\Lambda(m)^2\ll M\log(2M),
\]
and
\[
\sum_{k\asymp K}|b_V(k)|^2
\le\sum_{k\asymp K}\tau(k)^2
\ll K(\log(2K))^3.
\]
Cauchy–Schwarz therefore gives
\[
\boxed{
|T_{M,K}|
\ll
N^{1/2}
(\log(2M))^{1/2}
(\log(2K))^{3/2}.
}
\tag{42}
\]
The Gaussian localizes \(mk\) near \(N\), but it supplies no oscillatory phase in \(m\) or \(k\).

Taking \(UV>N\) merely transfers the same scale into the Poisson remainders. When \(dm\asymp N\), (30) gives
\[
\mathcal R_0(dm)\ll N^{-1/2},
\]
and the triangle estimate gives
\[
\begin{aligned}
\sum_{\substack{d\le V,\ m\le U\\dm\asymp N}}
\Lambda(m)|\mathcal R_0(dm)|
&\ll
N^{-1/2}
\sum_d\sum_{m\asymp N/d}\Lambda(m)\\
&\ll
N^{1/2}\log(2V).
\end{aligned}
\tag{43}
\]
Thus the separate Poisson, triangle, and Cauchy estimates retain the exact exponent \(N^{1/2}=e^{u/2}\).

This does not rule out a new correlation estimate between the Type-I and Type-II pieces. It shows precisely where such new arithmetic would be required.

---

# V. Attack B: amplification and support/gain invariance

Fix a primitive nonprincipal target \(\chi_1\bmod q_1\), let \(Q\ge q_1\), and set
\[
A(\chi)=\sum_{\ell\le L}c_\ell\chi(\ell).
\]
Then
\[
A(\chi)P_\chi(u)=\sum_r b_r\chi(r),
\qquad
b_r=\sum_{\ell n=r}c_\ell a_n(u).
\tag{44}
\]

Let \(R=\max\{\ell:c_\ell\ne0\}\). The \(n\)-variable is concentrated at \(n\asymp N=e^u\), so the product polynomial has effective support of length \(NR\). A divisor-bound estimate gives, for every \(\varepsilon>0\),
\[
\sum_r|b_r|^2
\ll_\varepsilon
(NR)^\varepsilon(1+u)\sum_{\ell\le R}|c_\ell|^2.
\tag{45}
\]
After truncating the Gaussian tails at subpower cost and applying the multiplicative large sieve,
\[
\boxed{
\sum_{q\le Q}\sideset{}{^*}\sum_{\chi\bmod q}
|A(\chi)P_\chi(u)|^2
\ll_\varepsilon
(Q^2+NR)(NR)^\varepsilon(1+u)
\sum_{\ell\le R}|c_\ell|^2.
}
\tag{46}
\]

Isolating \(\chi_1\) gives
\[
|D_{\chi_1}(u)|^2
\ll_\varepsilon
(Q^2+NR)(NR)^\varepsilon(1+u)
\frac{\sum|c_\ell|^2}{|A(\chi_1)|^2}.
\tag{47}
\]

Let \(K\) be the number of effective amplifier coefficients, after discarding \(\ell\) with \(\chi_1(\ell)=0\). Cauchy–Schwarz gives
\[
|A(\chi_1)|^2
\le K\sum|c_\ell|^2,
\qquad K\le R.
\tag{48}
\]
Therefore the leading expression furnished by the generic large-sieve argument cannot be optimized below
\[
(Q^2+NR)\frac1K
=
\frac{Q^2}{K}+N\frac RK
\ge N.
\tag{49}
\]
For a dense amplifier \(K\asymp R=L\), this is
\[
\boxed{
\frac{Q^2+NL}{L}=\frac{Q^2}{L}+N.
}
\tag{50}
\]
The maximal gain \(L\) is exactly canceled by support inflation \(N\mapsto NL\). Taking square roots leaves \(N^{1/2}=e^{u/2}\).

For example, with
\[
c_\ell=\overline{\chi_1(\ell)}
\]
on integers coprime to \(q_1\),
\[
|A(\chi_1)|\asymp L,
\qquad
\sum|c_\ell|^2\asymp L,
\]
and (47) gives only
\[
|D_{\chi_1}(u)|
\ll_\varepsilon
N^{1/2}(NL)^\varepsilon\sqrt{1+u}
\]
after optimizing \(L\).

## No hidden coefficient-norm collapse in the useful range

Suppose \(R<N\). Choose a fixed sufficiently large \(C>1\). Elementary Chebyshev bounds give \(\gg N/\log N\) primes in \([N,CN]\). For such a prime \(p>R\),
\[
b_{\ell p}=c_\ell a_p.
\tag{51}
\]
Indeed, if another \(d\le R\) contributed, then \((\ell p)/d\) would have to be a prime power. Since \(p>R\) occurs to the first power, this forces \(d=\ell\). Distinct pairs \((\ell,p)\) give distinct products. Therefore
\[
\begin{aligned}
\sum_r|b_r|^2
&\ge
\sum_{\ell\le R}|c_\ell|^2
\sum_{\substack{N\le p\le CN\\p\ \mathrm{prime}}}
\frac{(\log p)^2}{p}G(u-\log p)^2\\
&\gg
u\sum_{\ell\le R}|c_\ell|^2.
\end{aligned}
\tag{52}
\]
Thus convolution cancellation does not reduce the coefficient norm in the standard range \(R<N\).

The conclusion is method-specific: every argument using only the generic support length and \(\ell^2\)-coefficient norm of the standard multiplicative large sieve retains the \(N\) term after squaring. A more structured amplified correlation estimate is not ruled out, but it would be genuinely new input.

## Conductor-one principal character

For the modulus-one character,
\[
I(u):=\int_1^\infty W_u(x)\,dx
=e^{1/4}N^{1/2}+O_H(N^{-H}).
\tag{53}
\]
Amplification multiplies this term by \(A(1)\). Triangle estimation contributes
\[
|A(1)|^2I(u)^2\asymp |A(1)|^2N,
\]
which remains \(N\) after division by the amplifier gain. Retaining the cross term rather than bounding it would require proving the original prime-versus-continuous cancellation.

---

# VI. Why an off-line zero survives every estimate above

Suppose
\[
\rho=\frac12+a+i\gamma,
\qquad 0<a<\frac12.
\]
Its modal size is \(e^{au}=N^a\), along suitable values of \(u\), and its squared size is \(N^{2a}\).

1. The Vaughan estimates (37), (41), and (42) allow
   \[
   N^{1/2}\operatorname{polylog}N,
   \]
   so they allow \(N^a\).

2. At \(Q=N^{1/2}\), the family budget from (4) is
   \[
   O(Nu).
   \]
   One fixed-character contribution \(N^{2a}=o(N)\) fits inside this budget.

3. The amplified estimate retains \(N\) after squaring, so it also allows \(N^{2a}\).

Thus no off-line mode is contradicted by the family estimate, the separate Vaughan estimates, or standard amplification.

There is also a structural limitation on any globally summed shirt identity. The functional-equation partner \(1-\bar\rho\) has the same positive energy:
\[
\mathscr E_{\chi,\rho}
=
\mathscr E_{\chi,1-\bar\rho}.
\]
Hence
\[
(2\Re\rho-1)\mathscr E_{\chi,\rho}
+
(2\Re(1-\bar\rho)-1)
\mathscr E_{\chi,1-\bar\rho}
=0
\]
holds automatically, even when \(a\ne0\). A signed conservation law summed over functional-equation pairs is therefore tautological. What is needed is the per-mode relation
\[
(2\Re\rho-1)\mathscr E_{\chi,\rho}=0.
\]

---

# VII. Exact remaining arithmetic obstruction

After Attempts 1 and 2A, the missing statement is a fixed-character off-diagonal cancellation estimate beating the diagonal \(N=e^u\) scale in squared norm.

Equivalently, one needs at least one of:

* a direct estimate
  \[
  D_\chi(u)\ll N^{1/2-\delta};
  \]

* a Vaughan correlation of the form
  \[
  T_{II}(u;U,V)
  =
  e^{1/4}N^{1/2}B_{U,V}(u)
  +O(N^{1/2-\delta});
  \]

* an amplified moment estimate that improves the standard \(NL\) support term by a fixed power;

* or a genuinely per-mode signed localization law, not one already canceled by functional-equation pairing.

Character orthogonality distributes prime coefficient energy across approximately \(Q^2\) characters when \(Q^2\asymp N\), but it does not prevent one prescribed low-conductor character from being exceptional. Vaughan decomposition reallocates the same \(N^{1/2}\) scale among a truncated Möbius expression, a Type-II divisor sum, and Poisson discretization errors. Standard amplification reallocates it between amplifier gain and product-support inflation.

## Circularity audit

The arguments above use only:

* the supplied Laplace transform and standard meromorphic continuation and functional equations of Dirichlet \(L\)-functions;
* standard zero counting and logarithmic-derivative bounds needed for Gaussian contour shifts;
* elementary Chebyshev and divisor-sum estimates;
* Poisson summation;
* the multiplicative large sieve;
* Cauchy–Schwarz, Minkowski, and Plancherel.

No fixed zero-free power strip, square-root prime-number-theorem error, Mertens cancellation estimate, or GRH-strength input is used. The negative conclusion is also limited precisely: it establishes failure of the displayed separate Vaughan estimates and of the standard support-and-\(\ell^2\)-norm amplification mechanism, not impossibility of every future correlation argument.