**Source status.** The cited repository revision was not inspected here, so repository-specific alignment is **unverified**. The result below is self-contained finite arithmetic.

## Terms and provenance

Let
\[
\mathbb T=\mathbb R/\mathbb Z,\qquad
d_{\mathbb T}([x],[y])=\min_{\ell\in\mathbb Z}|x-y-\ell|.
\]

- **Original terms:** integer state \(m\), answers
  \[
  v_j(m)=\left[\frac{m}{2^j}\right],\qquad 1\le j\le H,
  \]
  weights \(0<w_j\le1\), and loss
  \[
  L(V(m),V(m'))=\max_{1\le j\le H}
  w_jd_{\mathbb T}\bigl(v_j(m),v_j(m')\bigr).
  \]
- **Derived terms:** for an observed residue \(a\bmod 2^n\),
  \[
  F_a=\{m\in\mathbb Z:m\equiv a\pmod{2^n}\},
  \quad
  W_n=\max_{n<j\le H}w_j,
  \quad K=H-n.
  \]
- **New choices:** an integer representative \(a\), a maximizing level
  \[
  j_\ast\in\operatorname*{arg\,max}_{n<j\le H}w_j,
  \]
  the three test weight systems, and the admissible output class for a decoder.

Because \(V(m)\) depends only on \(m\bmod 2^H\), each fibre has only \(2^{H-n}\) distinct answer lists; all maxima below are attained.

## 1. Sharp pairwise ambiguity

### Precise claim

For every residue \(a\bmod2^n\),
\[
\boxed{
D_n:=\max_{m,m'\in F_a}L(V(m),V(m'))
=\frac12\max_{n<j\le H}w_j
=\frac{W_n}{2}.
}
\]

The value is independent of \(a\).

### Upper proof

If \(m,m'\in F_a\), then
\[
m'-m=2^nt
\]
for some integer \(t\). At coordinate \(j\),
\[
d_{\mathbb T}\bigl(v_j(m),v_j(m')\bigr)
=
\left\|\frac{2^nt}{2^j}\right\|_{\mathbb T}.
\]

- If \(j\le n\), the quotient is an integer, so the distance is \(0\).
- If \(j>n\), every shorter-arc distance is at most \(1/2\).

Therefore
\[
L(V(m),V(m'))
\le\max_{n<j\le H}\frac{w_j}{2}
=\frac{W_n}{2}.
\]

### Two integers attaining the bound

Choose \(j_\ast\) as above and set
\[
\boxed{m_0=a,\qquad m_1=a+2^{j_\ast-1}.}
\]
Since \(j_\ast-1\ge n\), both integers lie in \(F_a\). At coordinate \(j_\ast\),
\[
d_{\mathbb T}\bigl(v_{j_\ast}(m_0),v_{j_\ast}(m_1)\bigr)
=
\left\|\frac{2^{j_\ast-1}}{2^{j_\ast}}\right\|_{\mathbb T}
=\frac12.
\]
Thus their loss is at least \(w_{j_\ast}/2=W_n/2\), matching the upper bound.

## 2. Optimal unrestricted decoder error

Pairwise ambiguity is a diameter. A decoder error is a radius and must be computed separately.

Suppose a decoder may output any list
\[
\widehat V=(\widehat v_1,\ldots,\widehat v_H)\in\mathbb T^H.
\]
Define
\[
R_n=\min_{\widehat V\in\mathbb T^H}
\max_{m\in F_a}L(V(m),\widehat V).
\]

### Precise claim

\[
\boxed{
R_n=
\max_{1\le r\le K}
w_{n+r}\left(\frac12-\frac1{2^{r+1}}\right)
=
\frac12\max_{1\le r\le K}w_{n+r}(1-2^{-r}).
}
\]

### Proof

For \(j\le n\), the fibre has only the answer \([a/2^j]\), so its coordinate radius is zero.

At level \(j=n+r\), the possible answers are
\[
\left[\frac a{2^{n+r}}\right]
+
\left\{\left[\frac{t}{2^r}\right]:0\le t<2^r\right\}.
\]
These are \(N=2^r\) equally spaced circle points.

Their smallest enclosing radius is
\[
\rho_r=\frac{N-1}{2N}
=\frac12-\frac1{2^{r+1}}.
\]

- **Lower proof:** a circle ball of radius \(\rho\) leaves a complementary point-free arc of length \(1-2\rho\). The largest gap between these points has length \(1/N\), so
  \[
  1-2\rho\le\frac1N.
  \]
- **Upper proof:** delete one gap and take the midpoint of the remaining arc of length \(1-1/N\). Every point is then within \((N-1)/(2N)\).

Because the loss is a coordinatewise maximum and decoder coordinates can be chosen independently, the total minimax radius is the maximum weighted coordinate radius. One attaining decoder is
\[
\widehat v_j=\left[\frac a{2^j}\right]\quad(j\le n),
\]
and, for \(j=n+r\),
\[
\widehat v_{n+r}
=
\left[
\frac a{2^{n+r}}+\frac{2^r-1}{2^{r+1}}
\right].
\]
These centers are dyadic turns, so allowing the whole circle rather than only dyadic turns does not improve this optimum.

The diameter-radius comparison is
\[
\boxed{\frac{D_n}{2}\le R_n<D_n.}
\]
The lower bound follows from the triangle inequality applied to a diameter-attaining pair. Equality \(R_n=D_n/2\) is not automatic.

## 3. Weight tests

Let \(K=H-n\).

| New weight choice | Pairwise ambiguity \(D_n\) | Unrestricted decoder error \(R_n\) | Attaining pair |
|---|---:|---:|---|
| \(w_j=c\), \(0<c\le1\) | \(\frac c2\) | \(\frac c2(1-2^{-K})\) | \(a,\ a+2^n\) |
| \(w_j=2^{1-j}\) | \(2^{-n-1}\) | \(2^{-n-2}\) | \(a,\ a+2^n\) |

For a nonmonotone test, choose
\[
H=5,\quad n=2,\quad
(w_1,w_2,w_3,w_4,w_5)
=
\left(\frac12,\frac12,1,\frac12,\frac34\right).
\]
Then
\[
D_2=\frac12,
\]
attained by \(a\) and \(a+4\), because level \(3\) is antipodal. But the coordinate decoder radii are
\[
1\cdot\frac14=\frac14,\qquad
\frac12\cdot\frac38=\frac3{16},\qquad
\frac34\cdot\frac7{16}=\frac{21}{64}.
\]
Therefore
\[
\boxed{R_2=\frac{21}{64}},
\]
whereas
\[
\frac{D_2}{2}=\frac14.
\]
This is a counterexample to “optimal decoder error is always half the pairwise ambiguity.” Here the diameter is controlled by level \(3\), while the decoder radius is controlled by level \(5\).

## 4. If the decoder must return a state consistent with the observation

This is an additional decoder contract. Define
\[
R_n^{\mathrm{fib}}
=
\min_{\widehat m\in F_a}
\max_{m\in F_a}L(V(m),V(\widehat m)).
\]

### Precise claim

\[
\boxed{R_n^{\mathrm{fib}}=D_n.}
\]

### Proof

For any chosen \(\widehat m\in F_a\), the state
\[
m=\widehat m+2^{j_\ast-1}
\]
is also in \(F_a\) and is antipodal to \(\widehat m\) at coordinate \(j_\ast\). Hence its loss from the decoder output is \(D_n\). The diameter upper bound shows it cannot exceed \(D_n\).

Thus:

- **Pairwise ambiguity:** \(D_n=W_n/2\).
- **Arbitrary product-list decoder:** radius \(R_n\) given by the regular-polygon formula.
- **Decoder forced to select a state in the observed fibre:** error \(D_n\).

If “realizable” only means \(V(\widehat m)\) for some integer \(\widehat m\), without requiring \(\widehat m\equiv a\pmod{2^n}\), that is a third optimization problem; it should not be conflated with the same-fibre result.

## What survives the tests

The sharp finite-stage diameter formula and both decoder formulas survive. What is refuted is any unconditional identification of pairwise ambiguity with decoder error, or of decoder error with half the diameter; the admissible decoder outputs must be specified.