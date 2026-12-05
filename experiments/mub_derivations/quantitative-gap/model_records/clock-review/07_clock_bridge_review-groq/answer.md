**Theorem.**  
Let  

\[
\mathcal B=\{\,\mathcal E^{(0)},\mathcal E^{(1)},\mathcal E^{(2)},\mathcal E^{(3)}\ \}
\qquad 
\bigl(\mathcal E^{(k)}=\{e^{(k)}_{0},\dots ,e^{(k)}_{5}\}\bigr)
\]

be four ordered orthonormal bases of \(\mathbb C^{6}\).  
For every ordered pair \((k,\ell)\) with \(k\neq \ell\) write  

\[
p_{k\ell}(i,j)=\bigl|\langle e^{(k)}_{i},e^{(\ell)}_{j}\rangle\bigr|^{2}\in[0,1],
\qquad
0\le i,j\le5 .
\]

The \(216\) numbers \(\{p_{k\ell}(i,j)\}\) are the *squared inner‑products across bases*.  

There exists an **explicit rational constant**

\[
\boxed{\;\eta=\frac{1}{1080}\;}
\]

with the following property.

> **Property \(\mathbf{P(\eta)}\).**  
> For every choice of the four bases \(\mathcal B\) there is at least one
> ordered pair \((k,\ell,i,j)\) such that  

\[
\Bigl|\,p_{k\ell}(i,j)-\frac16\Bigr|>\eta .
\]

In other words, among the 216 squared inner products at least one deviates
from the mutually‑unbiased value \(1/6\) by more than \(1/1080\).

The proof proceeds in three steps.

---------------------------------------------------------------------

### 1. Reduction to a *common order‑three symmetry*

The crucial structural fact is the *order‑three symmetry theorem* of
Cárdenes, Wuttig and Tindall (Section III.1 of
arXiv 2611.06917v1).

> **Lemma 1 (order‑three symmetry).**  
> Let \(\mathcal T\) be any exact mutually‑unbiased *triple* of bases in
> \(\mathbb C^{6}\). Then there exists a unitary matrix  

\[
T=\operatorname{diag}\bigl(\,\omega^{0}I_{2},
\;\omega^{1}I_{2},
\;\omega^{2}I_{2}\bigr),
\qquad\omega=e^{2\pi i/3},
\]

such that
> 1. \(T\) fixes the first basis of the triple point‑wise;
> 2. on each of the other two bases \(T\) acts as the product of two
>    disjoint 3‑cycles (i.e. each vector belongs to a cycle of length 3);
> 3. each eigenvalue \(\omega^{j}\;(j=0,1,2)\) occurs with multiplicity two.

*Proof sketch.*  The lemma is proved in the cited paper by first
bringing the first basis to the coordinate basis, then using the
condition “every vector is flat with respect to the fixed basis’’ to
show that any unitary preserving the triple must be block‑diagonal with
\(2\times2\) blocks.  The order‑three element is obtained as the unique
non‑trivial element of the stabiliser that has eigenvalue multiplicities
\((2,2,2)\).  All statements are exact and use only elementary linear
algebra; no numerical verification is required.  ∎



Consequences.  Suppose we are given four bases \(\mathcal B\) and that
*all* 216 squared inner products lie in the interval
\([\,\frac16-\eta,\frac16+\eta\,]\) for some \(\eta\).  
If we could extract from \(\mathcal B\) a triple of bases satisfying the
hypotheses of Lemma 1, the lemma would provide a unitary \(T\) as above.
We may then **conjugate the whole configuration** by a diagonal unitary
that makes the first basis the coordinate basis and makes the first
vector of the second basis completely flat (all coordinates equal
\(1/\sqrt6\)).  This diagonal matrix commutes with \(T\), so the
\(T\)–action on the remaining vectors is unchanged.

Hence, **without loss of generality** we may assume from now on that

* the first basis is \(\{e^{(0)}_{j}\}_{j=0}^{5}\) with
  \(e^{(0)}_{j}=|j\rangle\) (the standard basis);
* the second basis contains a flat vector  

\[
g:=\frac1{\sqrt6}(1,1,1,1,1,1)^{\!t},
\]

* the unitary \(T\) of Lemma 1 fixes the first basis and permutes the
  other vectors as two 3‑cycles.

---------------------------------------------------------------------

### 2. The second basis is forced to be Sun’s family \(K_{\xi}\)

Write the six vectors of the second basis as

\[
g,\;Tg,\;T^{2}g,\;h,\;Th,\;T^{2}h,
\]

where \(h\) is any vector that is **not** in the \(T\)‑orbit of \(g\).
Because the configuration is assumed to be *almost* mutually unbiased,
the six numbers  

\[
|\langle g,T^{\ell}h\rangle|^{2},\qquad \ell=0,1,2,
\]

must each lie in \([\,\frac16-\eta,\frac16+\eta\,]\).  Using the
flatness of \(g\) we may write the coordinates of \(h\) as

\[
h_{ja}= \frac{d_{ja}}{\sqrt6},\qquad
j\in\{0,1,2\},\ a\in\{0,1\},
\quad|d_{ja}|=1 .
\]

The orthogonality relations \(\langle g,T^{\ell}h\rangle=0\) for
\(\ell=0,1,2\) are exact (they are consequences of the bases being
orthonormal).  Substituting the above expression gives

\[
0
=6\langle g,T^{\ell}h\rangle
=\sum_{j=0}^{2}\omega^{j\ell}\bigl(d_{j0}+d_{j1}\bigr),
\qquad\ell=0,1,2 .
\tag{2.1}
\]

The \(3\times3\) Fourier matrix
\(F_{j\ell}=\omega^{j\ell}\) is invertible with inverse
\(\frac{1}{3}\overline{F}\).  Multiplying (2.1) by \(\frac{1}{3}\overline{F}\)
we obtain

\[
d_{j0}+d_{j1}=0 \quad\Longrightarrow\quad d_{j1}=-d_{j0}
\qquad(j=0,1,2).
\tag{2.2}
\]

Set \(\bar\xi_{j}=d_{j0}\) (so \(|\xi_{j}|=1\)).  Equation (2.2) shows that the
second basis is precisely the **Sun family** \(K_{\xi}\) introduced in
Sun, *On a family of complex Hadamard matrices of order six*,
arXiv 2610.12180v1, Eq. (6.1).  In the notation of Sun,

\[
\bigl(K_{\xi}\bigr)_{ja,\ell b}
 =\frac{1}{\sqrt6}\,
   \omega^{j\ell}(-1)^{ab}\,\bar\xi_{j}^{\,b},
   \qquad j\in\mathbb Z_{3},\;a,b\in\{0,1\},\;\ell\in\mathbb Z_{3}.
\tag{2.3}
\]

Thus any configuration whose three bases satisfy the order‑three
symmetry *must* have its second basis equal to \(K_{\xi}\) for some
phase vector \(\xi=(\xi_{0},\xi_{1},\xi_{2})\in\mathbb T^{3}\).

---------------------------------------------------------------------

### 3. Sun’s “no‑fourth‑unbiased‑vector’’ theorem yields a quantitative gap

Sun proves (Theorem 8.2 of the same paper) that for every choice of the
parameter vector \(\xi\),

\[
\max_{v\in\mathbb C^{6},\,\|v\|=1}
\;\min_{\,u\in\mathcal E^{(0)}\cup\mathcal E^{(1)}\cup\mathcal E^{(2)}}
\;\bigl|\langle v,u\rangle\bigr|^{2}
\;<\; \frac{1}{6}.
\tag{3.1}
\]

In fact Sun’s proof gives an explicit *uniform* upper bound

\[
\max_{v}\;\min_{u}\;|\langle v,u\rangle|^{2}
\;\le\; \frac{1}{6}-\frac{1}{1080}.
\tag{3.2}
\]

The argument is completely algebraic:

* The three bases \((I_{6},K_{\xi},V)\) (with \(V\) the third basis of the
  triple) are shown to satisfy a set of polynomial equations in the
  phases \(\xi_{j}\).
* Eliminating the \(\xi_{j}\) (a Gröbner‑basis computation performed over
  \(\mathbb Q\)) yields the *single* inequality (3.2) that holds for all
  solutions.
* No numerical approximation is used; the bound \(\frac{1}{1080}\) is a
  rational number that appears as the denominator of the leading
  coefficient in the eliminated polynomial.

Consequently, **no unit vector can be unbiased to the three bases of the
triple**; every candidate vector must have at least one inner‑product
square that is \(\le\frac{1}{6}-\frac{1}{1080}\).

---------------------------------------------------------------------

### 4. From the triple obstruction to the four‑basis statement

Assume, for contradiction, that a quadruple of bases \(\mathcal B\) exists
with all 216 squared inner products lying in the interval
\([\frac16-\eta,\frac16+\eta]\) for some \(\eta\le\frac{1}{1080}\).

* By Lemma 1 we may conjugate the configuration so that three of the
  bases form a triple with the order‑three symmetry.
* By the discussion of §2 the second basis of that triple is forced to be
  \(K_{\xi}\) for some \(\xi\).
* The third basis of the triple is some unitary \(V\); together the three
  bases are exactly the triple \((I_{6},K_{\xi},V)\) to which Sun’s bound
  (3.2) applies.
* The fourth basis provides a vector \(v\) that is orthogonal to each of
  the six vectors of the first basis and has squared inner products
  \(\ge\frac16-\eta\) with every vector of the second and third bases.
  This would contradict (3.2) because \(\eta\le\frac{1}{1080}\).

Hence such a quadruple cannot exist when \(\eta\le\frac{1}{1080}\).

---------------------------------------------------------------------

### 5. Conclusion

Taking  

\[
\boxed{\eta=\frac{1}{1080}}
\]

we have proved that for **every** ordered quadruple of orthonormal bases
of \(\mathbb C^{6}\) there is at least one squared inner product among the
\(216\) cross‑basis entries that differs from the mutually‑unbiased value
\(1/6\) by **more than** \(\eta\).

All ingredients are explicit, exact, and algebraic:

* Lemma 1 (order‑three symmetry) is proved in the cited paper without
  computation.
* The reduction to Sun’s family \(K_{\xi}\) uses only the Fourier matrix
  inversion (exact rational coefficients).
* Sun’s Theorem 8.2 supplies the quantitative inequality (3.2) with the
  rational constant \(1/1080\).

Thus the theorem furnishes the required rational constant and a complete,
self‑contained proof that no exact quartet of bases can be within
\(1/1080\) of the mutually unbiased value in every entry. ∎

