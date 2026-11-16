## Proposal and scope

The brief leaves “sector abs-circulation” and “profile” undefined. Two quantities must be distinguished:

- **Absolute circulation:** \(q_i=\left|\sum_{e\in C_i}a_e\right|\), which is invariant under potentials.
- **Sector cost:** \(F_i(p)=\sum_{e\in C_i}w_e|a_e+\Delta p_e|\), whose attainable minimum can change when vertices are identified.

I give the complete result for both interpretations. Assume finite cycles, finite **nonnegative** prices, unrestricted internal potentials, and no identifications beyond the stated root \(r\) and comparison vertex \(s\). Potentials may be real or integer; the integer answer is the stated interval intersected with \(\mathbb Z\).

Choose a traversal of each cycle. If an edge is declared oppositely oriented, negate its claim when expressing it in that traversal. Set
\[
p(r)=0,\qquad x=p(s)-p(r).
\]

## 1. General proof: exact arc reduction

Consider an arc \(P:u\leadsto v\), with signed claim sum \(A\), minimum edge price \(\mu\), and fixed endpoint difference \(d=p(v)-p(u)\). Its residuals \(z_e\) satisfy
\[
\sum_{e\in P}z_e=A+d.
\]
Therefore
\[
\sum_{e\in P}w_e|z_e|
\ge \mu\sum_{e\in P}|z_e|
\ge \mu|A+d|.
\]

This bound is attained: put all residual \(A+d\) on one minimum-price edge and zero residual on every other edge. Reconstructing the internal potentials realizes that assignment. If claims and endpoints are integral, the construction is integral.

Thus
\[
\boxed{\min_{p\text{ internal}}\sum_{e\in P}w_e|a_e+\Delta p_e|
=\mu|A+d|.}
\]

This includes \(\mu=0\): arbitrary endpoint discrepancy can be absorbed at zero cost.

**Virtual-closing-edge interpretation.** Add a virtual edge \(v\to u\) with claim \(-A\). Its residual is \(-(A+d)\). Giving it price \(\mu\) makes its cost equal to the optimized original-arc cost. This is a replacement representation, not an additional cost; adding both would double-count.

The reduction relies on freedom at internal vertices. Extra identifications or constraints can invalidate attainability of the bound.

## 2. Entire interval for one cycle, then both cycles

For cycle \(i\), let:

- \(A_i\): claim sum on its \(r\leadsto s\) arc;
- \(B_i\): claim sum on its \(s\leadsto r\) arc;
- \(\alpha_i,\beta_i\): respective minimum edge prices.

After optimizing its internal potentials,
\[
f_i(x)=\alpha_i|A_i+x|+\beta_i|B_i-x|.
\]
Write
\[
a_i=-A_i,\qquad b_i=B_i,\qquad C_i=A_i+B_i.
\]
Then
\[
f_i(x)=\alpha_i|x-a_i|+\beta_i|x-b_i|.
\]

Its separate minimum is
\[
\boxed{m_i=\min(\alpha_i,\beta_i)|C_i|,}
\]
and its **complete minimizing interval** is
\[
\boxed{
I_i=
\begin{cases}
\{a_i\},&\alpha_i>\beta_i,\\[2mm]
\{b_i\},&\beta_i>\alpha_i,\\[2mm]
[\min(a_i,b_i),\max(a_i,b_i)],&\alpha_i=\beta_i>0,\\[2mm]
\mathbb R,&\alpha_i=\beta_i=0.
\end{cases}}
\]

In particular, one zero price and one positive price give a singleton, not all of \(\mathbb R\).

Because the cycles have no other shared positions, their internal minimizing constructions are independent once \(x\) is fixed. Consequently,
\[
\boxed{\text{shared relative potentials attaining both separate minima}=I_1\cap I_2.}
\]

If \(I_i=[L_i,U_i]\), allowing infinite endpoints, this is
\[
\boxed{[\max(L_1,L_2),\,\min(U_1,U_2)]}
\]
when the lower endpoint does not exceed the upper endpoint, and is empty otherwise.

For integer potentials, intersect with \(\mathbb Z\). All finite endpoints are integers, so a nonempty real intersection contains an integer.

## 3. Stable normalized profiles: exact premises

### Jointly attainable sector costs

Define the cost profile by
\[
\pi_i=\frac{F_i}{\sum_j F_j}.
\]

If \(I_1\cap I_2\ne\varnothing\), the jointly attained cost vector is
\[
m=(m_1,m_2).
\]
It has a well-defined normalized profile precisely when
\[
\boxed{M=m_1+m_2>0.}
\]
Equivalently, at least one sector has both nonzero circulation and strictly positive minimum edge price.

Now suppose joint reoptimization minimizes
\[
G=\lambda_1F_1+\lambda_2F_2,\qquad \boxed{\lambda_1,\lambda_2>0}.
\]
Joint attainability gives minimum value \(\lambda_1m_1+\lambda_2m_2\). Every optimizer must attain each separate minimum, since
\[
\lambda_1(F_1-m_1)+\lambda_2(F_2-m_2)=0
\]
is a sum of nonnegative terms with positive coefficients.

Hence, under these premises, **every joint optimizer has the same normalized cost profile**
\[
\boxed{\pi=m/M.}
\]

Zero edge prices are allowed. Zero aggregate coefficients \(\lambda_i\), however, do not enforce minimization of their sectors.

### When identification makes the separate minima incompatible

If \(I_1\cap I_2=\varnothing\), identifying the comparison vertices removes all separately optimal combinations. Necessarily,
\[
\min_x G(x)>\lambda_1m_1+\lambda_2m_2.
\]

The reoptimized comparison potentials are exactly the weighted medians of the four points
\[
a_1,b_1,a_2,b_2
\]
with respective masses
\[
\lambda_1\alpha_1,\ \lambda_1\beta_1,\ 
\lambda_2\alpha_2,\ \lambda_2\beta_2.
\]
Explicitly, if the total mass is \(W>0\), the minimizing set \(J\) consists of those \(x\) for which the mass strictly left of \(x\) and the mass strictly right of \(x\) are each at most \(W/2\).

At positive optimum, the normalized cost profile is constant on \(J\) **if and only if** \((f_1(x),f_2(x))\) is constant on \(J\). Indeed, equal normalized vectors lie on the same positive ray, while the fixed positive value of \(\lambda_1f_1+\lambda_2f_2\) fixes their scale.

For these arc-reduced costs, this gives a sharper dichotomy:

- If separate minima are compatible and \(M>0\), the profile is stable.
- If separate minima are incompatible, the reoptimized profile is stable **exactly when \(J\) is a singleton**.
- If they are incompatible and \(J\) contains multiple allowed values, the profile varies.

For the last claim, constant sector costs throughout a nontrivial minimizing interval would make each convex \(f_i\) constant there, hence minimal there—contradicting incompatibility.

Thus incompatibility destroys the guarantee, but does **not** imply that every reoptimized profile is unstable.

### Absolute circulations are a different invariant

For the fixed declared cycles,
\[
q_i=|C_i|
\]
does not depend on any potential. Identifying vertices does not change those declared edge sums. Therefore the normalized **absolute-circulation** profile
\[
\frac{q_i}{q_1+q_2}
\]
remains unchanged whenever \(q_1+q_2>0\).

What can change is:

1. the attainable residual-cost vector;
2. the list of cycles or sectors, if new cycles in the identified graph are included.

These are not failures of circulation invariance.

## 4. Exact positive-total and scalar premises

For finite nonnegative vectors \(u,v\), both having positive total,
\[
\boxed{
\frac{u}{\sum_i u_i}=\frac{v}{\sum_i v_i}
\quad\Longleftrightarrow\quad
v=\kappa u\text{ for one }\kappa>0.
}
\]

Thus:

- zero total makes the normalization undefined;
- a common positive scale preserves normalization;
- coordinate-dependent scaling generally does not;
- a common nonzero signed scale of signed circulations becomes a common positive scale after absolute values.

Here, writing
\[
\mu_i=\min_{e\in C_i}w_e,
\qquad m_i=\mu_iq_i,
\]
the normalized minimum-cost and absolute-circulation profiles agree exactly when
\[
\boxed{\mu_i=\kappa>0\quad\text{for every }i\text{ with }q_i>0.}
\]
Prices on zero-circulation sectors impose no condition. Merely having positive totals on both sides is insufficient.

## 5. Exact test cases and falsification audit

These are tests of the general proof and of tempting stronger claims, not substitutes for the proof.

The cycle examples below use two-edge directed cycles, the smallest cycles with distinct \(r,s\) when such cycles are allowed. Two sectors then require four edge occurrences. If cycles must have length at least three, subdivide an edge, giving the two replacement edges the original price and splitting its claim sum.

### A. Tied prices do not force a unique relative potential

One cycle:
\[
A=0,\quad B=1,\quad \alpha=\beta=1.
\]
Then
\[
f(x)=|x|+|1-x|,\qquad I=[0,1],\qquad m=1.
\]

This refutes uniqueness, including for integer potentials: both \(0\) and \(1\) minimize.

### B. Zero minimum cost does not imply zero circulation—or unrestricted \(x\)

With the same claims but \((\alpha,\beta)=(0,1)\),
\[
f(x)=|1-x|,\qquad I=\{1\},\qquad m=0,
\]
although \(C=1\).

With \((\alpha,\beta)=(0,0)\), instead \(I=\mathbb R\).

### C. Positive separate totals do not guarantee a stable profile after identification

Take
\[
f_1(x)=2|x|+|1-x|,\qquad
f_2(x)=|x|+2|1-x|.
\]
Their separate minima are \(m=(1,1)\), attained only at \(x=0\) and \(x=1\), respectively.

After identification,
\[
f_1+f_2=3(|x|+|1-x|),
\]
so every \(x\in[0,1]\) is jointly optimal. On that interval,
\[
(f_1,f_2)=(1+x,\,2-x).
\]
The endpoint normalized profiles are
\[
(1/3,2/3)\quad\text{and}\quad(2/3,1/3).
\]

All prices are positive, and the separate total is positive. The failure is incompatible shared potentials.

### D. Incompatibility does not necessarily imply instability

Take
\[
f_1(x)=3|x|+|1-x|,\qquad
f_2(x)=|x|+2|1-x|.
\]
The separate minimizing sets remain \(\{0\}\) and \(\{1\}\). But
\[
f_1+f_2=4|x|+3|1-x|
\]
has the unique minimizer \(x=0\).

The reoptimized profile is stable, namely \((1/3,2/3)\), although it differs from the separate-minimum profile \((1/2,1/2)\).

### E. A zero aggregate coefficient breaks the “every optimizer” guarantee

Let
\[
f_1(x)=|x|+|1-x|,\qquad f_2(x)=2|x|.
\]
Their minima are jointly attainable at \(x=0\), with vector \((1,0)\).

If the joint objective is only \(f_1\), every \(x\in[0,1]\) is optimal. The normalized sector-cost profile changes from \((1,0)\) at \(0\) to \((1/3,2/3)\) at \(1\).

### F. Joint attainment does not identify weighted costs with absolute circulations

Use identical claims \(A=0,B=1\), with all prices \(1\) on the first cycle and \(2\) on the second. Then
\[
q=(1,1),\qquad m=(1,2),
\]
and both minima are jointly attainable throughout \([0,1]\).

The normalized profiles are nevertheless \((1/2,1/2)\) and \((1/3,2/3)\). A common scalar on the positive support is essential.

### G. Identification can create new obstructing cycles without changing declared circulations

Take unit prices and
\[
(A_1,B_1)=(0,0),\qquad (A_2,B_2)=(-1,1).
\]
Both declared circulations and separate minima are zero, but their required relative potentials are \(0\) and \(1\).

After identification,
\[
f_1+f_2=2|x|+2|x-1|\ge2.
\]
A new mixed cycle has circulation \(A_1+B_2=1\). The old declared circulations remain zero; the identified graph has additional cycle information.

### H. Extra internal constraints invalidate arc attainability

A two-edge path has claims \((0,1)\), prices \((1,2)\), and endpoint potentials zero. The arc formula gives minimum \(1\), attained when the internal potential is \(1\).

If an extra constraint fixes that internal potential to zero, its cost is \(2\). Two edges are the smallest path permitting this internal-constraint failure.

Finally, nonnegative prices are substantive. A two-edge cycle with zero claims and prices \((-1,0)\) has cost \(-|x|\), unbounded below.

## Uncertainty and surviving conclusion

Under the stated interpretation, the interval formula and compatibility criterion are exact, including ties and zero prices.

The unresolved terminology matters: a **declared absolute-circulation profile** is potential-invariant, whereas a **normalized optimized residual-cost profile** needs compatibility, positive total, and the stated scalar or aggregation premises. Identification can break the latter without breaking the former. No broader invariance claim follows from the brief alone.