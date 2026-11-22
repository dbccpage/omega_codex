**Source status.** The repository revision was not inspected here, so repository-specific contents are **unverified**. This argument uses the supplied statement of PC-1.

## Terms and provenance

- **Original terms:** the dyadic marks
  \[
  D=\left\{\frac{k}{2^m}:m\ge 0,\ 0\le k\le 2^m\right\}\subseteq[0,1],
  \]
  ordinary rational distance \(d(x,y)=|x-y|\), dyadic profiles \(p_n\), and the two specified questions \(q\).
- **Derived terms:** cell width \(h_n=2^{-n}\), fibre oscillation, and a modulus of uniform continuity.
- **New choices:** a depth \(N\) for a requested tolerance, decoder values for the cells, and the witnesses used in the discontinuity test.

To include \(1\) and assign internal boundaries to the cell on their right, define
\[
p_n(x)=\min\!\left(\lfloor2^n x\rfloor,\,2^n-1\right).
\]
Thus the final cell is \([1-h_n,1]\), while the other cells are right-open.

## 1. Arithmetic zoom bound for \(q(x)=x^2\)

### Precise claim

If two marks share their depth-\(n\) profile, then
\[
p_n(x)=p_n(y)
\quad\Longrightarrow\quad
|x^2-y^2|\le 2h_n-h_n^2
=2^{1-n}-2^{-2n}.
\]
This is the exact global fibre-oscillation bound.

### Proof

Assume \(x\le y\) and put \(d=y-x\). Marks in one cell satisfy \(0\le d\le h_n\). Since \(y\le1\),
\[
y^2-x^2=d(x+y)=d(2y-d)\le d(2-d).
\]
The function \(d\mapsto d(2-d)\) is increasing on \([0,1]\), so
\[
y^2-x^2\le h_n(2-h_n)=2h_n-h_n^2.
\]
Equality is attained in the final cell by
\[
x=1-h_n,\qquad y=1.
\]

Hence, for any tolerance \(\varepsilon>0\), make the new depth choice \(N\) satisfying
\[
2^{1-N}-2^{-2N}\le\varepsilon.
\]
Then every \(n\ge N\) satisfies
\[
p_n(x)=p_n(y)\Longrightarrow |q(x)-q(y)|\le\varepsilon.
\]
The simpler sufficient choice
\[
2^{1-N}\le\varepsilon
\]
follows from the purely arithmetic inequality
\[
|x^2-y^2|
=|x-y||x+y|
\le2|x-y|.
\]
Thus \(\omega(t)=2t\) is also a global ordinary-distance modulus.

### If zoom error means one estimate per cell

For a cell with endpoints \(a,b\), make the new rational decoder choice
\[
g_n(p_n(x))=\frac{a^2+b^2}{2}.
\]
Since \(a^2\le x^2\le b^2\),
\[
\left|x^2-g_n(p_n(x))\right|
\le\frac{b^2-a^2}{2}.
\]
Consequently,
\[
\sup_{x\in D}\left|x^2-g_n(p_n(x))\right|
\le h_n-\frac{h_n^2}{2}.
\]
This bound is attained at the two endpoints of the final cell. Therefore \(2^{-N}\le e\) is a simple sufficient zoom guarantee for decoder error at most \(e\).

## 2. Threshold question at the first split

Let
\[
q_{\mathrm{step}}(x)=
\begin{cases}
0,&x<\frac12,\\
1,&x\ge\frac12.
\end{cases}
\]
The first split is
\[
C_L=[0,\tfrac12)\cap D,\qquad
C_R=[\tfrac12,1]\cap D.
\]

### Precise claim: exact first-split decoding succeeds

Make the new decoder choice
\[
g_1(C_L)=0,\qquad g_1(C_R)=1.
\]
Then
\[
q_{\mathrm{step}}=g_1\circ p_1.
\]

### Proof

The question is identically \(0\) on \(C_L\) and identically \(1\) on \(C_R\). In particular, assigning \(1/2\) to the right cell agrees with \(q_{\mathrm{step}}(1/2)=1\). Thus the first-split decoding error is exactly zero.

### Precise claim: ordinary-distance uniform control fails

Exact first-split decoding does **not** imply uniform continuity for \(d(x,y)=|x-y|\).

### Countermodel

Fix output tolerance \(\varepsilon_0=\tfrac12\). Given any \(\delta>0\), choose \(m\ge2\) with \(2^{-m}<\delta\), and set
\[
x_m=\frac12-2^{-m},\qquad y_m=\frac12.
\]
Both are dyadic and
\[
|x_m-y_m|=2^{-m}<\delta,
\]
but
\[
|q_{\mathrm{step}}(x_m)-q_{\mathrm{step}}(y_m)|=1>\varepsilon_0.
\]
Hence no ordinary-distance modulus exists. Indeed, for every \(t>0\),
\[
\sup_{\substack{x,y\in D\\|x-y|<t}}
|q_{\mathrm{step}}(x)-q_{\mathrm{step}}(y)|=1.
\]

The boundary convention makes profile decoding exact but does not remove the metric jump.

## 3. What finite-observation error must additionally control

To invoke PC-1, a finite-observation bound must imply uniform control on the **entire actual image**, not merely small residuals at observed marks or small variation inside one profile fibre. It must control:

1. **Unobserved marks**, through certified global coverage;
2. **Close cross-cell pairs**, particularly points lying on opposite sides of a profile boundary;
3. **Vanishing error with distance**, yielding a function \(\omega\) such that
   \[
   |q(x)-q(y)|\le\omega(|x-y|)
   \quad\text{for all }x,y\in D,
   \qquad
   \omega(t)\to0\quad(t\downarrow0).
   \]

For example, if a finite decoder \(\widehat q\) has a global—not merely sampled—error bound
\[
\sup_{x\in D}|q(x)-\widehat q(x)|\le e
\]
and satisfies
\[
|\widehat q(x)-\widehat q(y)|
\le\alpha(|x-y|),
\]
then
\[
|q(x)-q(y)|
\le2e+\alpha(|x-y|).
\]
A family of such bounds can establish PC-1 if the global errors can be made arbitrarily small and the cross-point terms vanish with distance. One fixed finite residual does not suffice. The threshold decoder is decisive: it has error \(e=0\), yet close cross-cell pairs retain answer difference \(1\).

Finally, completeness of the answer space is a separate PC-1 hypothesis. The arithmetic modulus \(2t\) for \(x^2\) gives its unique extension from \(D\) to \([0,1]\) when answers are placed in complete \(\mathbb R\). If the answer space is literally \(\mathbb Q\), its incompleteness prevents applying PC-1 as stated.

## What survives the tests

- The arithmetic zoom bound and ordinary-distance modulus for \(x^2\) survive.
- Exact threshold decoding from the first split survives.
- The inference “exact finite-profile decoding implies ordinary-distance uniform control” is refuted.
- A finite-observation error bound survives as support for PC-1 only when supplemented by global coverage, cross-cell control, and a bound vanishing with presentation distance.