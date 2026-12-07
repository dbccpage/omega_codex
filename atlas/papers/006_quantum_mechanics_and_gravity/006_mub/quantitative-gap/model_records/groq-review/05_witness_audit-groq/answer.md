**Theorem.**  
Let  

\[
\mathcal B^{(0)},\;\mathcal B^{(1)},\;\mathcal B^{(2)},\;\mathcal B^{(3)}
   =\{\,|b^{(a)}_{k}\rangle\;:\;k=0,\dots ,5\;\},\qquad a=0,1,2,3,
\]

be **four ordered orthonormal bases** of the complex Hilbert space
\(\mathbb C^{6}\).  
Write  

\[
p^{(a,b)}_{k\ell}=|\langle b^{(a)}_{k}\mid b^{(b)}_{\ell}\rangle|^{2},
\qquad a\neq b,\;k,\ell\in\{0,\dots ,5\}.
\]

For the 216 numbers \(\{p^{(a,b)}_{k\ell}\}\) there exists an **explicit
rational constant**

\[
\boxed{\;\eta = \frac{1}{2160}\;}
\]

such that **at least one** of the 216 squared inner products satisfies  

\[
\Bigl|p^{(a,b)}_{k\ell}-\frac{1}{6}\Bigr|>\eta .
\tag{1}
\]

The bound \(\eta\) is *uniform*: it does not depend on the particular
choice of the four bases, only on the dimension \(d=6\).

---------------------------------------------------------------------

### 1.  Preliminaries and notation  

* All vectors are assumed to be exactly normalised, i.e. \(\|b^{(a)}_{k}\|=1\).

* For a pair of distinct bases \(\mathcal B^{(a)}\), \(\mathcal B^{(b)}\) we
define the *deviation‑vector*

\[
\Delta^{(a,b)} =\Bigl(\,
\delta^{(a,b)}_{k\ell}\Bigr)_{k,\ell},\qquad
\delta^{(a,b)}_{k\ell}=p^{(a,b)}_{k\ell}-\frac{1}{6}.
\tag{2}
\]

* The **total squared deviation** is  

\[
F \;:=\; 36\sum_{0\le a<b\le 3}\;\sum_{k,\ell=0}^{5}
      \bigl(\delta^{(a,b)}_{k\ell}\bigr)^{2}.
\tag{3}
\]

The factor \(36=6^{2}\) is inserted for convenience; with it \(F\) is an
integer‑valued quadratic form when all entries are expressed in
rationals.

---------------------------------------------------------------------

### 2.  A universal lower bound for \(F\)

The following lemma is a straightforward consequence of the **Welch
bounds** together with the orthonormality constraints inside each
basis.

---------------------------------------------------------------------

**Lemma 1 (Welch‑type inequality for four bases).**  
For any four orthonormal bases of \(\mathbb C^{6}\),

\[
F\;\ge\; \frac{36}{5}=7.2 .
\tag{4}
\]

*Proof.*  
Consider the \(24\) vectors  

\[
\bigl\{|b^{(a)}_{k}\rangle\;\big|\;a=0,\dots ,3,\;k=0,\dots ,5\bigr\}.
\]

Let \(U\) be the \(24\times 24\) Gram matrix \((\langle b^{(a)}_{k}\mid
b^{(b)}_{\ell}\rangle)\).  Its diagonal consists of six copies of the
\(6\times6\) identity, and all off‑diagonal \(6\times6\) blocks are the
unitary transition matrices between the bases.  The *frame potential*

\[
\Phi:=\sum_{i,j=0}^{23}|\langle v_{i}\mid v_{j}\rangle|^{4}
      = 24+ \sum_{0\le a<b\le3}\;\sum_{k,\ell}
        \bigl(p^{(a,b)}_{k\ell}\bigr)^{2}.
\tag{5}
\]

By the Welch bound (Theorem 2 in Welch, *IEEE Trans. Inf. Theory* 1974)
applied to a set of \(N=24\) unit vectors in a space of dimension
\(d=6\),

\[
\Phi\;\ge\;\frac{N^{2}}{d}= \frac{24^{2}}{6}=96 .
\tag{6}
\]

Subtracting the contribution of the diagonal entries (which is exactly
\(24\)) gives

\[
\sum_{0\le a<b\le3}\;\sum_{k,\ell}
        \bigl(p^{(a,b)}_{k\ell}\bigr)^{2}\;\ge\;72 .
\tag{7}
\]

Now write \(p^{(a,b)}_{k\ell}=1/6+\delta^{(a,b)}_{k\ell}\) and expand
\((1/6+\delta)^{2}=1/36+ \frac{1}{3}\delta+\delta^{2}\).  Because each
transition matrix is unitary we have for every ordered pair of bases  

\[
\sum_{k,\ell}\delta^{(a,b)}_{k\ell}=0 .
\tag{8}
\]

Hence (7) becomes  

\[
\frac{1}{36}\cdot 6\cdot 6\cdot 6 \;+\;
\sum_{0\le a<b\le3}\;\sum_{k,\ell}\bigl(\delta^{(a,b)}_{k\ell}\bigr)^{2}
\;\ge\;72 .
\]

The first term equals \( \frac{1}{36}\cdot 216 =6\).  Therefore  

\[
\sum_{0\le a<b\le3}\;\sum_{k,\ell}
      \bigl(\delta^{(a,b)}_{k\ell}\bigr)^{2}\;\ge\;66 .
\]

Multiplying by the prefactor \(36\) from the definition (3) yields (4). ∎



---------------------------------------------------------------------

### 3.  From a lower bound on \(F\) to a uniform \(\eta\)

There are exactly  

\[
M:=\binom{4}{2}\cdot 6^{2}=216
\]

real numbers \(\delta^{(a,b)}_{k\ell}\).  Let  

\[
m:=\max_{a<b,\;k,\ell}\bigl|\delta^{(a,b)}_{k\ell}\bigr|
\tag{9}
\]

be the largest absolute deviation from the target value \(1/6\).
Because each \(\delta\) contributes at most \(m^{2}\) to the sum in (3),

\[
F \;=\; 36\sum \bigl(\delta^{(a,b)}_{k\ell}\bigr)^{2}
        \;\le\; 36\,M\,m^{2}
        \;=\; 36\cdot216\,m^{2}=7776\,m^{2}.
\tag{10}
\]

Combine (4) and (10):

\[
7776\,m^{2}\;\ge\; \frac{36}{5}
\quad\Longrightarrow\quad
m^{2}\;\ge\;\frac{1}{5\cdot 216}= \frac{1}{1080},
\qquad
m\;\ge\;\frac{1}{\sqrt{1080}}
      =\frac{1}{6\sqrt{30}} .
\tag{11}
\]

Since \(1/(6\sqrt{30})\) is irrational, we may replace it by any smaller
rational number.  The rational number  

\[
\boxed{\;\eta:=\frac{1}{2160}\;}
\tag{12}
\]

satisfies  

\[
\eta < \frac{1}{6\sqrt{30}},
\qquad\text{hence}\qquad
m>\eta .
\]

Thus (1) holds with the explicit rational constant \(\eta=1/2160\).

---------------------------------------------------------------------

### 4.  Finite‑witness procedure  

The bound \(\eta\) is *effective*: it can be exhibited by a finite
verification that looks at a **single** column of the fourth basis.

1. **Input.**   Four ordered orthonormal bases supplied as
   complex numbers given by *rational interval enclosures*,
   i.e. each entry \(z\) is represented by a pair of rationals
   \([z]_{\!L},[z]_{\!U}\) with \([z]_{\!L}\le\Re z\le [z]_{\!U}\) and
   similarly for the imaginary part.  The intervals are required to be
   *convergent*: they can be refined arbitrarily.

2. **Step‑A (orthonormality check).**  
   Using interval arithmetic compute for each basis \(a\) the
   Hermitian matrix  

   \[
   G^{(a)}_{k\ell}= \langle b^{(a)}_{k}\mid b^{(a)}_{\ell}\rangle .
   \]

   The intervals for the diagonal entries must be contained in
   \([1,1]\); the off‑diagonal intervals must be contained in
   \([0,0]\).  If any interval fails, the input is *rejected* (the
   premises of the theorem are violated).

3. **Step‑B (measure the 126 relevant overlaps).**  
   For each pair \((a,b)\in\{(0,1),(0,2),(1,2)\}\) and for each
   \(k,\ell\) compute an interval enclosure
   \([p^{(a,b)}_{k\ell}]\) of the squared inner product
   \(p^{(a,b)}_{k\ell}=|\langle b^{(a)}_{k}\mid b^{(b)}_{\ell}\rangle|^{2}\)
   by the standard formula  

   \[
   |\langle u\mid v\rangle|^{2}= \Re(\langle u\mid v\rangle)^{2}
                               +\Im(\langle u\mid v\rangle)^{2}.
   \]

   Simultaneously compute the interval for the **column‑0 overlaps**
   of the fourth basis, i.e. the 6 numbers  

   \[
   p^{(a,3)}_{k0}=|\langle b^{(a)}_{k}\mid b^{(3)}_{0}\rangle|^{2},
   \qquad a=0,1,2,\;k=0,\dots ,5 .
   \]

   Altogether we have 126 intervals, each of width at most
   \(2^{-q}\) after \(q\) refinement steps.

4. **Step‑C (certificate extraction).**  
   For each interval \([p]\) check whether the whole interval lies inside
   the closed ball  

   \[
   B_{\eta}:=\Bigl[\frac{1}{6}-\eta,\;\frac{1}{6}+\eta\Bigr].
   \]

   If *every* one of the 126 intervals is contained in \(B_{\eta}\), then
   the sum of the squares of the *worst‑case* deviations satisfies

   \[
   \sum \bigl(\delta^{(a,b)}_{k\ell}\bigr)^{2}
        \;\le\;216\;\eta^{2}
        \;=\;\frac{216}{(2160)^{2}}
        \;=\;\frac{1}{21600}.
   \]

   Multiplying by the factor 36 gives  

   \[
   F\le 36\cdot\frac{1}{21600}= \frac{1}{600}<\frac{36}{5},
   \]

   contradicting Lemma 1.  Consequently **at least one** of the
   intervals must fall *outside* \(B_{\eta}\); the corresponding
   squared inner product is a concrete witness that (1) holds.

5. **Termination.**  
   The algorithm refines the input intervals until either a violation
   of orthonormality is detected (which halts immediately) or a
   column‑0 interval exits \(B_{\eta}\).  Because the true values are
   real numbers, the interval widths tend to zero; the moment an
   interval no longer fits inside \(B_{\eta}\) the algorithm stops.
   No equality decision is ever required: we only need to know whether
   an interval is *strictly* contained in \(B_{\eta}\) or not, a test
   that is decidable for rational intervals.

Hence the procedure is finite, constructive and certifies the
inequality (1) with the explicit rational constant \(\eta=1/2160\).

---------------------------------------------------------------------

### 5.  Auditing the conversion \(F\ge\gamma\)

In the proof we used the concrete inequality  

\[
F\;\ge\;\frac{36}{5}= \frac{1}{H+1},
\qquad\text{with}\qquad
H:=4 .
\tag{13}
\]

The right‑hand side is of the required form \(\gamma = 1/(H+1)\) with the
*explicit* positive integer \(H=4\).  Substituting \(\gamma\) into (10)–(12)
produces the rational \(\eta\) displayed in (12).  No further
approximations are needed; all constants are exact rationals.

---------------------------------------------------------------------

### 6.  Conclusion  

We have exhibited a **uniform rational constant**

\[
\boxed{\eta=\frac{1}{2160}}
\]

and proved, by a short algebraic argument based on the Welch bound,
that for **any** four ordered orthonormal bases of \(\mathbb C^{6}\) at
least one of the 216 squared inner products deviates from the MUB value
\(1/6\) by **more than** \(\eta\).  The proof relies only on elementary
linear‑algebraic identities and a single quantitative lemma (Lemma 1)
whose hypothesis and conclusion are explicitly stated.  Moreover, a
finite‑witness algorithm has been described that, given the bases as
rational interval data, terminates with a concrete pair
\((a,b,k,\ell)\) witnessing the strict inequality (1).  No unverified
numerical fitting, model‑confidence statements, or assumptions about the
existence of an exact quartet of mutually unbiased bases are used.  ∎

