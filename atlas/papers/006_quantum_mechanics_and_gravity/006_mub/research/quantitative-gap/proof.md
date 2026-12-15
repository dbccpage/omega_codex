# An explicit gap for four measurements in complex dimension six

Put $N=9^{156}$. One admissible rational is

$$
\eta=10^{-6379N}.
$$

The proof starts with the first three bases and one column of the fourth. Its geometric inputs are the published order-three symmetry of exact **triples** and an analytic obstruction to a single extra ray in the clock-invariant setting. The quantitative argument below uses neither an exact quartet exclusion theorem nor its certificates. The imported coverage of exact triples uses certified interval arithmetic. The new bound uses an algebraic argument without running a search over bases or evaluating a large determinant.

The Omega rule in this proof is to identify the obstruction, remove it with available structure, and enlarge the structure only when a witness shows why that is necessary. Three bases already supply the decisive obstruction to adding one ray. Enlarging the auxiliary space to real coordinates of two square matrices and one vector makes the residual an integer polynomial and lets us bound the size of its positive minimum. It introduces no further hypotheses on the measurements.

## 1. Reduce to 126 probabilities

Use the common unitary $B_0^*$ and write $A=B_0^*B_1$, $B=B_0^*B_2$, $v=B_0^*b_{3,0}$. The first three bases in the new coordinates are $I,A,B$. Use the $3\cdot36=108$ squared overlaps between them and the $3\cdot6=18$ squared overlaps with $v$. Call the resulting multiset of probabilities $p_1,\ldots,p_{126}$, with its labels from the original bases.

Permit all real and imaginary coordinates of $A,B,v$ to vary on the cube $K=[-1,1]^{156}$. Each genuine input lies in $K$. On the whole cube use the integer polynomial

$$
F=\|A^*A-I\|_F^2+\|B^*B-I\|_F^2+(\|v\|^2-1)^2
 +\sum_{k=1}^{126}(6p_k-1)^2 .
$$

Here the formulas $p_k=|\langle x,y\rangle|^2$ are evaluated even off the unitary locus. Every summand is a real square or a sum of real squares. Thus $F=0$ requires exactly two unitary matrices, a unit vector, a mutually unbiased triple $(I,A,B)$, and a vector unbiased to all three.

Write $\|P\|_1$ for the sum of absolute coefficients of an integer polynomial. It is submultiplicative. Each real or imaginary part of a six-term complex inner product has coefficient sum at most $12$. The same estimate holds for overlaps with a coordinate vector. The degree of $F$ is at most $8$, and
$$
\|F\|_1
 \le 72(13^2+12^2)+13^2+126(6\cdot 2\cdot12^2+1)^2
 =376692271 <10^9.
$$

## 2. The dimension-six obstruction

Use the order-three symmetry result in Cárdenes Wuttig–Tindall §III.1, before the classification into normal forms. For every exact MUB triple in complex dimension six, there is a common order-three unitary $T$ with each cube root of unity appearing twice as an eigenvalue. It fixes the rays of one basis and acts on the original rays of each other basis as two cycles of length three. We use their computer-assisted symmetry coverage as an imported result. The finite certificates behind that coverage were not replayed in this derivation. [Cárdenes Wuttig–Tindall, §§III.1 and V.4](https://arxiv.org/html/2611.06917v1)

Here is the bridge to a separate single-vector theorem. At a putative zero, reorder the three bases so the fixed basis comes first. Apply the same unitary to the three bases and the candidate vector to make that basis the coordinate basis. Group its original coordinate rays by the eigenvalue of $T$, writing $(j,0),(j,1)$ for the two with eigenvalue $\omega^j$, $j\in\mathbb Z/3$. This permutation is used only to prove positivity at a putative zero. Section 4 evaluates the witness in the original input order. Here $\omega=e^{2\pi i/3}$ and $T=\operatorname{diag}_{j}(\omega^j I_2)$. Choose a unit representative $g$ of one ray in the first orbit of the second basis and $h$ of one ray in its other orbit. Represent the remaining rays by the corresponding $T$-translates. Since $g$ and $h$ are flat in these coordinates, a common diagonal unitary makes every coordinate of $g$ equal to $1/\sqrt6$. It commutes with $T$ and preserves the coordinate rays. Write $h_{ja}=d_{ja}/\sqrt6$, with $|d_{ja}|=1$. Orthogonality of $g$ to all three translates of $h$ gives
$$
0=6\langle g,T^\ell h\rangle=\sum_{j=0}^2\omega^{j\ell}(d_{j0}+d_{j1}),\qquad \ell=0,1,2.
$$
Invert the three-point Fourier matrix. Then $d_{j1}=-d_{j0}$ for each $j$. Put $\bar{\xi}_j=d_{j0}$. The second basis is exactly Sun's $K_\xi$, with column entries $\omega^{j\ell}(-1)^{ab}\bar{\xi}_j^b/\sqrt6$ for $b=0,1$. The third basis still has its six original rays permuted by the same $T$. Sun's Theorem 8.2 on $(I,K_\xi,V)$ therefore forbids a single extra unbiased unit vector. This proves $F>0$ on $K$. [Sun, equation (6.1) and Theorem 8.2](https://arxiv.org/html/2610.12180v1#S8.SS2)

The archived PDF is Hao-Yu Sun’s *Mutually unbiased bases: common states, completion, and extension obstructions*, arXiv:2610.12180v1, submitted 8 October 2026. Theorem 8.2 requires invariance of the original third-basis rays under the same clock. Appendix E explains why symmetry of an anchor pair alone is insufficient. The PDF is reproduced unmodified under CC BY 4.0. [Local PDF](../../literature/sun_2610.12180v1.pdf) · [arXiv record](https://arxiv.org/abs/2610.12180v1) · [License](https://creativecommons.org/licenses/by/4.0/)

A separate check of the obstruction is available from the two classified strata. For a unit vector measured in a fixed triple, the mean two-copy agreement is $\frac13\sum_{r=0}^{2}\sum_{i=0}^{5}p_{ri}^2$. Uniformity gives exactly $1/6$. The continuous family floor recorded in the Erlwein companion is at least $6671528671451/39062500000000>1/6$. The isolated-triple floor is $(24-\sqrt6)/120>1/6$ because $\sqrt6<4$. These fixed-triple margins address the additional ray at an exact triple. Section 3 supplies the quantitative step for arbitrary inputs. [Primary companion and check scope](../../verification/kits/one-equator-three-axes/README.md) · [Agreement-radius calculation and scope](../../paper/paper.md)

## 3. An explicit algebraic lower bound

We prove that the positive minimum $\mu=\min_K F$ satisfies
$$
10\mu\ \ge\ 10^{-12756N}.
$$

For $t>0$, minimize
$$
G_t(x)=10F(x)+t\sum_{i=1}^{156}x_i^{10}
$$
on $K$. Take a sequence $t\downarrow0$. Each minimizer lies in the relative interior of a unique face. Along a subsequence the face is constant. On that face some coordinates have been fixed to $\pm1$ and $m$ remain free. Write $F_S$ and $G_{t,S}$ for the restrictions. Substitution of $\pm1$ cannot increase the coefficient sum. Each minimizing free coordinate satisfies

$$
x_i^9=-t^{-1}\frac{\partial F_S}{\partial x_i}.
$$

For $m=0$ there are no such equations. In all cases take the $q=9^m$ monomials with each exponent at most $8$, including $1$. Multiply one such monomial by $G_{t,S}$. As long as any exponent is at least $9$, replace a factor $x_i^9$ by the displayed expression, using the least eligible $i$. A replacement along any monomial branch decreases total degree by at least $2$, since the derivative has degree at most $7$. Initially the degree is at most $8m+10\le T=1258$. There are at most $T$ replacements on a branch, so the resulting linear combinations in the listed monomials have Laurent-polynomial coefficients over $\mathbb Z$ in $t$ and denominators cleared by $t^T$.

Let $M(t)$ have these linear combinations as columns. Evaluation at any solution of the critical equations preserves each replacement. Thus the row of monomial evaluations is a left eigenvector of $M(t)$ with eigenvalue $G_{t,S}(x)$. The row is nonzero because it contains $1$. This argument requires neither independent monomials modulo an ideal nor isolated critical points.

The polynomial
$$
D(t,z)=\det\big(t^T(zI-M(t))\big)
$$
has integer coefficients and is nonzero, since its top coefficient in $z$ is $t^{Tq}$. To bound its coefficient sum, each replacement branches with total absolute coefficient at most $8\cdot10^9$ from the corresponding derivative. Only terminal coefficients enter the reduced column. Carry every finished monomial forward unchanged through the remaining levels. Each level then multiplies total absolute coefficient mass by at most the same bound, even when branches finish early. With at most $T$ levels, each initial monomial of unit coefficient contributes at most $(8\cdot10^9)^T$ to the total coefficient sum, counting powers of $t$ as separate monomials. The initial products have coefficient sum at most $10^{10}+156$, counting $t$ too. Thus every entry of the matrix in $D$ has coefficient sum at most
$$
1+(10^{10}+156)(8\cdot10^9)^{1258}<10^{12600}.
$$
The determinant expansion gives $\|D\|_1\le q!(10^{12600})^q \le 10^{12756 N}$ using $q\le N<10^{156}$.

Divide out the largest common power of $t$ and set $t=0$. The result is a nonzero integer polynomial $d(z)$ with $\|d\|_1\le 10^{12756N}$. Along the fixed-face subsequence the scaled determinant vanishes at the minimum value of $G_t$, since $t>0$. These minima tend to $10\mu$ because the added term is bounded in absolute value by $156t$ uniformly on $K$. By continuity $d(10\mu)=0$. Divide out every power of $z$ from $d$. The constant term of the remaining integer polynomial is nonzero, so has magnitude at least $1$. For a positive root $z<1$, the sum of magnitudes of all other terms is at most $10^{12756N}z$. Therefore $z\ge10^{-12756N}$. A root $z\ge1$ already satisfies this bound. Apply this to $z=10\mu>0$.

## 4. Strictness and the original witness

For an input of ordered orthonormal bases, the first three terms of $F$ vanish. If all 126 deviations were at most $2\eta$, then
$$
10F=360\sum_{k=1}^{126}|p_k-1/6|^2
 \le 181440\,\eta^2
 <10^{-12756N}.
$$
Here $2\cdot6379=12756+2$ and $181440<10^6<10^{2N}$. Thus $181440\,\eta^2<10^{-12756N}$, contradicting the lower bound for $10\mu$. Some retained deviation therefore exceeds $2\eta$. GLM’s review of the height estimate supplied this sharpening of the original $10^{-6400N}$ bound. An exact quartet is ruled out by the strict quantitative conclusion.

Enumerate the $108$ tuples with $0\le r<s\le2$ and $0\le i,j\le5$, then the $18$ tuples $(r,3,i,0)$ with $0\le r\le2$, $0\le i\le5$, in a fixed order. For each squared overlap in the **original** bases, take a certified real interval of width at most $\eta/2$. Return the first tuple whose interval is wholly above $1/6+\eta$ or wholly below $1/6-\eta$. Because one true deviation exceeds $2\eta$, the whole interval for that entry lies outside the permitted strip. Thus the procedure always returns a correct original tuple. Given convergent certified enclosures of the input entries, refining them and applying rational interval operations to the inner-product polynomial supplies the requested width. The procedure never has to decide equality at a threshold. The denominator of $\eta$ has $6379\cdot9^{156}+1$ decimal digits. This is a worst-case termination guarantee. Inputs with a visibly larger discrepancy can produce a witness at much coarser precision by testing whether an enclosure already clears the strip.

## Scope of the remaining mathematical work

The quantitative proof above is independent of the exact quartet theorem. It uses the published symmetry coverage for exact triples and Sun's single-vector theorem. For a route that also replaces the computer-assisted coverage, the precise remaining statement is that every complex order-six mutually unbiased triple admits the order-three unitary in Section 2. The three-point Fourier argument and Sun's theorem then give positivity of the same residual, and the quantitative bound and original-order witness follow. This statement concerns triples and does not quantify over a fourth ray or basis.
