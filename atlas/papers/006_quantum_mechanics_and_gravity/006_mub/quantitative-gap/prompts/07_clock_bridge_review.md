You are working on Jeremy H. Carroll's Omega Codex proof programme. Give mathematical reasoning, with explicit hypotheses, inequalities, and exact constants. An unverified computation, numerical fit, claim about an exact quartet, or model confidence does not prove the requested bound.

Target: exhibit one explicit rational eta > 0 for all four ordered orthonormal bases of C^6. Among their 216 squared inner products across bases, at least one must differ from 1/6 by strictly more than eta. Inputs are exactly unitary, but need not be flat or mutually unbiased. The proof may use separately proved lemmas if their roles and scope are identified. The assertion N(6)=3 or nonexistence of an exact quartet is unavailable as a premise.

Respond with a proof or the exact remaining lemma. Prefer a short algebraic or geometric proof to sweeping computational search.

User rule: identify the obstruction, remove it with the available structure, and enlarge the structure only when a witness shows why that is necessary.

Check precisely the Fourier step from a common order-three unitary to Sun's K_xi, including the row phases, simultaneous conjugation, cyclic orbit labels and what is held fixed for the third basis. Do not reprove or claim to verify the published CWT cover. If you find a failure give a mathematical counterexample.


Use the order-three symmetry result in Cárdenes Wuttig–Tindall §III.1, before the classification into normal forms. For every exact MUB triple in complex dimension six, there is a common order-three unitary $T$ with each cube root of unity appearing twice as an eigenvalue. It fixes the rays of one basis and acts on the original rays of each other basis as two cycles of length three. The result is the part of their cover that concerns triples and uses certified arithmetic. [Cárdenes Wuttig–Tindall, §§III.1 and V.4](https://arxiv.org/html/2611.06917v1)

Here is the bridge to a separate single-vector theorem. Take the fixed basis to be the coordinate basis and index its coordinates $(j,a)$, with $j\in\mathbb Z/3$ and $a\in\{0,1\}$. Set $\omega=e^{2\pi i/3}$ so $T=\operatorname{diag}_{j}(\omega^j I_2)$. Choose one representative $g$ and $h$ from each orbit of the second basis. Choose the other representatives to be the corresponding $T$-translates. Since $g$ and $h$ are flat in these coordinates, a common diagonal unitary makes every coordinate of $g$ equal to $1/\sqrt6$. It commutes with $T$ and preserves the coordinate rays. Write $h_{ja}=d_{ja}/\sqrt6$, with $|d_{ja}|=1$. Orthogonality of $g$ to all three translates of $h$ gives
$$
0=6\langle g,T^\ell h\rangle=\sum_{j=0}^2\omega^{j\ell}(d_{j0}+d_{j1}),\qquad \ell=0,1,2.
$$
Invert the three-point Fourier matrix. Then $d_{j1}=-d_{j0}$ for each $j$. Put $\bar{\xi}_j=d_{j0}$. The second basis is exactly Sun's $K_\xi$, with column entries $\omega^{j\ell}(-1)^{ab}\bar{\xi}_j^b/\sqrt6$ for $b=0,1$. The third basis still has its six original rays permuted by the same $T$. Sun's Theorem 8.2 on $(I,K_\xi,V)$ therefore forbids a single extra unbiased unit vector. This proves $F>0$ on $K$. [Sun, equation (6.1) and Theorem 8.2](https://arxiv.org/html/2610.12180v1#S8.SS2)

A separate check of the obstruction is available from the two classified strata. For a unit vector measured in a fixed triple, the mean two-copy agreement is $\frac13\sum_{r=0}^{2}\sum_{i=0}^{5}p_{ri}^2$. Uniformity gives exactly $1/6$. The continuous family floor recorded in the Erlwein companion is at least $6671528671451/39062500000000>1/6$. The isolated-triple floor is $(24-\sqrt6)/120>1/6$ because $\sqrt6<4$. These fixed-triple margins address the additional ray at an exact triple. Section 3 supplies the quantitative step for arbitrary inputs. [Primary companion and check scope](../kits/one-equator-three-axes/README.md) · [Agreement-radius calculation and scope](../paper.md)

