You are working on Jeremy H. Carroll's Omega Codex proof programme. Give mathematical reasoning, with explicit hypotheses, inequalities, and exact constants. An unverified computation, numerical fit, claim about an exact quartet, or model confidence does not prove the requested bound.

Target: exhibit one explicit rational eta > 0 for all four ordered orthonormal bases of C^6. Among their 216 squared inner products across bases, at least one must differ from 1/6 by strictly more than eta. Inputs are exactly unitary, but need not be flat or mutually unbiased. The proof may use separately proved lemmas if their roles and scope are identified. The assertion N(6)=3 or nonexistence of an exact quartet is unavailable as a premise.

Respond with a proof or the exact remaining lemma. Prefer a short algebraic or geometric proof to sweeping computational search.

Review the complete proposed proof chain independently after reading the following mathematical scaffold: put B0=I, A=B0*B1, B=B0*B2, v=B0*b_{3,0}. F>=0 is the integer sum of squares with 126 unbiasedness terms and the 2 Gram errors + the v unit norm error. Exact triple classification (CWT §III.1, only the classification of triples) and separate all-state agreement bounds or strong unextendibility in its two strata imply F>0 on the full coordinate cube. The certificate step is a characteristic determinant over Q(t) on critical points on cube faces for F+t sum x_i^10, discard a common t power and take t=0. A positive root bound yields an explicit gamma, and F=36 sum of deviations squared on the input forces a violation among the retained 126 positions. Audit each arrow, strictness and proof independence. Check if a stronger assertion is being imported implicitly. If a fully source-free route is still open, say precisely which structural part is needed; do not promote the alternative local cover.

Omega rule throughout: identify the obstruction, remove it with the available structure, and enlarge the structure only when a witness shows why that is necessary.

Audit the actual draft below. Return a concrete fault if you find one.

# An explicit gap for four measurements in complex dimension six

Put $N=9^{156}$. One admissible rational is

$$
\eta=10^{-6400N}.
$$

The proof starts with the first three bases and one column of the fourth. It uses the published classification of exact **triples** and the single-vector obstructions for the two classified types. The quantitative argument below uses neither an exact quartet exclusion theorem nor its certificates. The imported classification itself uses certified interval arithmetic. The new bound uses an algebraic argument without running a search over bases or evaluating a large determinant.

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

The classification part of Cárdenes Wuttig–Tindall, §III.1 leading to Theorem 3(3), says that every exact MUB triple in complex dimension six is equivalent to a triple in the continuous two-parameter family or to the isolated Fourier triple. No assertion about sets of four is needed for this classification. Their supplement §.10 identifies the continuous normal form with the terms of Sun’s Fourier-localized companion result, Corollary 9.1. The isolated Fourier triple is equivalent to a product triple and satisfies McNulty–Weigert’s Theorem 1. These two results each forbid one extra unbiased unit vector on the indicated stratum. A common unitary, column rephasing or permutation, and a permutation of the three bases preserve the single-vector test. Hence $F$ is strictly positive on $K$. [Exact triple classification and single-vector crosswalk](https://arxiv.org/html/2611.06917v1) · [Sun, Corollary 9.1](https://arxiv.org/html/2610.12180v1#S9.SS2) · [McNulty–Weigert, Theorem 1](https://arxiv.org/abs/1203.6887)

The source collection also gives a quantitative way to see the two stratum obstructions. For a unit vector measured in a fixed triple, the mean two-copy agreement is $\frac13\sum_{r=0}^{2}\sum_{i=0}^{5}p_{ri}^2$. Uniformity gives exactly $1/6$. The continuous family floor recorded in the Erlwein companion is at least $6671528671451/39062500000000>1/6$. The isolated-triple floor is $(24-\sqrt6)/120>1/6$ because $\sqrt6<4$. These fixed-triple margins alone give no bound on an *approximately* unbiased first triple. That is the quantitative step proved next. [Primary companion and check scope](../kits/one-equator-three-axes/README.md) · [Agreement-radius calculation and scope](../paper.md)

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
has integer coefficients and is nonzero, since its top coefficient in $z$ is $t^{Tq}$. To bound its coefficient sum, each replacement branches with total absolute coefficient at most $8\cdot10^9$ from the corresponding derivative. With at most $T$ levels, each initial monomial contributes at most $(8\cdot10^9)^T$ to the total coefficient sum, counting powers of $t$ as separate monomials. The initial products have coefficient sum at most $10^{10}+156$, counting $t$ too. Thus every entry of the matrix in $D$ has coefficient sum at most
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
 <10^{-12756N},
$$
where the strict inequality follows from $181440<10^6$ and $44N>6$. This contradicts the lower bound for $10\mu$. In particular some deviation exceeds $\eta$. An exact quartet is ruled out by the strict quantitative conclusion.

Enumerate the $108$ tuples with $0\le r<s\le2$ and $0\le i,j\le5$, then the $18$ tuples $(r,3,i,0)$ with $0\le r\le2$, $0\le i\le5$, in a fixed order. For each squared overlap in the **original** bases, take a certified real interval of width at most $\eta/2$. Return the first tuple whose interval is wholly above $1/6+\eta$ or wholly below $1/6-\eta$. Because one true deviation exceeds $2\eta$, the whole interval for that entry lies outside the permitted strip. Thus the procedure always returns a correct original tuple. Given convergent certified enclosures of the input entries, refining them and applying rational interval operations to the inner-product polynomial supplies the requested width. The procedure never has to decide equality at a threshold.

## Scope of the remaining mathematical work

The quantitative proof above is independent of the exact quartet theorem. Its dimension-six input is the known classification of exact **triples**, together with the two single-vector results. The local programme still has an open route if the goal is also to replace the published computer-assisted classification. One precise replacement is to prove that every complex order-six mutually unbiased triple admits an order-three common unitary symmetry with multiplicities $(2,2,2)$, diagonal up to phases on one basis and acting on each of the other two as two cycles of length three on their original rays. The already published normal-form recognition for triples with that symmetry, in Cárdenes Wuttig–Tindall §III.1 and supplement §.8.5, reduces it to the same two strata. This symmetry statement refers only to triples and has no auxiliary fourth ray. [Normal-form recognition](https://arxiv.org/html/2611.06917v1)
