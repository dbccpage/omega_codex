Let \(\|p\|_1\) denote the sum of the absolute values of the coefficients. Set
\[
R=9^{156},\qquad H=10^{11000R}.
\]
For \(F\in\mathbb Z[x_1,\ldots,x_{156}]\) of total degree at most \(8\) with \(\|F\|_1\le 10^9\), the cube minimum \(\mu\) is a root of a nonzero integer polynomial of degree at most \(R\) and coefficient sum at most \(H\). In particular, the requested strictly positive polynomial bound is
\[
\boxed{\quad F>0\text{ on }[-1,1]^{156}\quad\Longrightarrow\quad \mu>H^{-1}.\quad}
\]

### Face algebra and height bound

On a face with \(m\) free coordinates and \(k=156-m\) fixed coordinates, the restriction of \(F_t\) is
\[
p=f+t h,\qquad h=k+\sum_{i=1}^m x_i^{10}.
\]
Substituting fixed signs gives \(\deg f\le 8\) and \(\|f\|_1\le 10^9\). Write \(f_i=\partial_i f\), so \(\deg f_i\le 7\) and \(\|f_i\|_1\le 8\cdot 10^9\).

Over \(\mathbb Q(t)\), the free-coordinate critical equations give the reductions
\[
x_i^9\ \longmapsto\ a_i=-f_i/(10t).
\]
The quotient by these equations has basis \(\mathcal B=\{x^\beta:0\le\beta_i\le 8\}\). Indeed, reductions decrease total \(x\)-degree by at least two. If a monomial is \(M x_i^9x_j^9\) for distinct \(i,j\), the two choices of first reduction can both be continued to \(M a_i a_j\). Induction on degree thus gives a unique linear normal form: on the lower-degree terms after either first reduction, one is free to choose the other indicated reduction. This normal form kills every monomial multiple of \(x_i^9-a_i\) and fixes \(\mathcal B\), proving independence as well as spanning. Write \(r=9^m\); at a vertex this gives \(r=1\) and basis \(\{1\}\).

Let \(M(t)\) be the matrix of multiplication by \(p\) in this basis. To bound one column, start with \(p b\), \(b\in\mathcal B\). Its \(x\)-degree is at most \(8m+10\le1258\), its \(t\)-degree at most \(1\), and its coefficient sum at most \(10^9+156\). Use \(S=1000\) rounds. Each round represents multiplication by \(10t\), using the following replacement on each monomial, carrying its coefficient along:
\[
x^\alpha\ \longmapsto\
\begin{cases}
10t x^\alpha, & x^\alpha\in\mathcal B,\\
-x^{\alpha-9e_i} f_i, & \alpha_i\ge 9\text{ for a chosen }i .
\end{cases}
\]
Once standard, a term stays standard in \(x\); any branch staying nonstandard loses at least two in \(x\)-degree per round. Since \(2S>1258\), only standard terms remain after \(S\) rounds. Each round increases \(t\)-degree by at most one and multiplies coefficient sum by at most \(\max(10,8\cdot10^9)<10^{10}\). Consequently, for \(D(t)=(10t)^S\),
\[
B(t)=D(t)M(t)\in\mathbb Z[t]^{r\times r},\qquad
\deg_t B_{ij}\le1001,\qquad \|B_{ij}\|_1\le 10^{10010}.
\]

The cleared characteristic polynomial is
\[
P(t,Y)=\det(D(t)Y I_r-B(t)).
\]
Its \(Y\)-degree is exactly \(r\), with leading coefficient \(D(t)^r\), and its \(t\)-degree is at most \(1001r\). Each determinant entry has coefficient sum at most \(10^{1000}+10^{10010}<10^{10011}\). By submultiplicativity of coefficient sum and \(r\le R<10^{156}\),
\[
\|P\|_1\le r!\,10^{10011r}\le 10^{10167r}\le H.
\]

For **every** specialization \(t=s>0\) and every free-coordinate critical point \(w\), the reductions give
\[
v^\top B(s)=D(s)p(s,w)v^\top,\qquad v=(b(w))_{b\in\mathcal B}.
\]
Since \(1\in\mathcal B\), \(v\ne0\), and \(P(s,p(s,w))=0\). This evaluation uses neither a nonsingular Hessian nor a reduced critical-point ideal. At a vertex it holds with \(v=(1)\) and no critical equations.

### Specialization at the minimum

Let \(\mu_s=\min F_s\) on the cube. Then
\[
\mu\le\mu_s\le\mu+156s.
\]
Choose minimizers along \(s=1/j\) and pass to a subsequence on which they belong to one fixed relatively open face. Their free-coordinate derivatives vanish, so the polynomial \(P\) of that face satisfies \(P(s,\mu_s)=0\) along the subsequence.

Take the greatest \(a\) such that \(t^a\) divides \(P\) in \(\mathbb Z[t,Y]\). Then
\[
q(Y)=(t^{-a}P)(0,Y)\ne0,\qquad
\deg q\le R,\qquad \|q\|_1\le H .
\]
Division by \(t^a\) preserves the vanishing along the positive subsequence. Since \(\mu_s\to\mu\), continuity gives \(q(\mu)=0\).

If \(F\) is strictly positive, compactness gives \(\mu>0\). Remove any power of \(Y\) from \(q\), leaving \(\sum_i c_iY^i\) with \(|c_0|\ge1\) and still having root \(\mu\). If \(\mu\le1\), then
\[
1\le |c_0|\le\mu\sum_{i\ge1}|c_i|\le\mu(H-1).
\]
Thus \(\mu\ge 1/(H-1)>1/H\); the case \(\mu>1\) already has strict slack.

The absolute-value convention for coefficient sum matters. With only a *signed* sum bound, \((N(1-x_1)-1)^2+(1-x_1)^2\) is strictly positive with signed coefficient sum \(1\), yet takes value \(1/N^2\) at \(x_1=1-1/N\).

### Exact remaining lemma for the bases

To specify where positivity is still needed, use fifteen columns \(z_{aj}\in\mathbb C^6\), \(1\le a\le3,\ 1\le j\le5\), each having first entry \(1\). The other entries use \(150\) real variables; append six unused variables. Write \(s_{aj,b\ell}=z_{aj}^*z_{b\ell}\) and set
\[
G=\sum_{a,j,d>1} (|z_{aj,d}|^2-1)^2
  +\sum_{a,\ j<\ell}|s_{aj,a\ell}|^2
  +\sum_{a<b,\ j,\ell} (|s_{aj,b\ell}|^2-6)^2 .
\]
This is a nonnegative integer polynomial of degree at most \(8\). The real and imaginary parts of \(s\) have coefficient sums at most \(11\) and \(10\), respectively, so
\[
\|G\|_1\le75\cdot9+30\cdot221+75\cdot227^2<10^9.
\]

A zero gives three groups of five orthonormal columns \(z_{aj}/\sqrt6\), flat relative to the standard basis. Complete each group by a sixth unit column. For each pair of completed groups the squared overlap matrix has row and column sums \(1\); its \(5\times5\) prescribed block of \(1/6\)'s forces the entire matrix to be \(1/6\)'s. The row sums against the standard basis likewise force the sixth columns to be flat. Conversely, an exact quartet gives a zero by taking the first basis as standard, retaining five columns from each other basis, and scaling and rephasing them to have first entry \(1\).

For general exactly unitary inputs, let \(\delta\) be the maximum of the 216 absolute deviations. Again take the first basis as standard. Rephase each retained column \(u\) to make its first entry nonnegative and replace all entry magnitudes by \(1/\sqrt6\), obtaining \(v=z_{aj}/\sqrt6\) (use phase \(1\) at zeros). Since
\[
\big||u_d|-1/\sqrt6\big|
=\frac{\big||u_d|^2-1/6\big|}{|u_d|+1/\sqrt6}
\le\sqrt6\,\delta,
\qquad \|u-v\|_2\le6\delta,
\]
an inner product changes by at most \(12\delta\), by the triangle inequality and unit norms. Its squared magnitude changes by at most \(24\delta\). Thus within a group \(|s|\le72\delta\), and between groups \(\big||s|^2-6\big|\le36(24+1)\delta=900\delta\). The resulting cube point satisfies
\[
G\le (30\cdot72^2+75\cdot900^2)\delta^2\le10^8\delta^2 .
\]
In particular, \(\delta\le H^{-1}\) forces \(\min G=0\), since \(10^8H^{-2}<H^{-1}\) and a strictly positive \(G\) obeys the proved bound.

Hence for the explicit candidate \(\eta=10^{-11000\cdot9^{156}}\), the **remaining lemma** is that the 75 unit phases in the columns above cannot satisfy simultaneously \(s_{aj,a\ell}=0\) for \(j<\
