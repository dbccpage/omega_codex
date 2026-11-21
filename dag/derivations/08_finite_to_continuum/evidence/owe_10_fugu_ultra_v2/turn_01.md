**Source status.** I could not inspect the checkout at revision `447152ae177badf34cf890346231051eee4df7b0`; its contents are therefore **unverified**. The arguments below use only the statements supplied in the question and elementary facts about \(\mathbb Q\).

## Term provenance

- **Original terms:** marks \(x\), coarse reading \(p(x)\), protected answer \(q(x)\), decoder \(g\), rational estimates, and loss \(d(y,z)=|y-z|\).
- **Derived terms:** for a reading \(s\), its answer fibre
  \[
  F_s=\{q(x):p(x)=s\},
  \]
  and its worst error
  \[
  E_F(z)=\max_{y\in F}|z-y|.
  \]
- **New choice:** assigning a decoder value \(g(s)=z\). In particular, the number \(3\) is derived as a midpoint, but the assignment \(g(\text{“even”})=3\) is a new choice. It does not make \(3\) a protected or observed answer.

## 1. The fibre \(\{2,4\}\)

### Precise claim

For \(F=\{2,4\}\),
\[
\min_{z\in\mathbb Q}\max\{|z-2|,|z-4|\}=1,
\]
and the unique optimal estimate is \(z=3\).

### Lower proof

For every rational \(z\),
\[
2=|4-2|
 \le |4-z|+|z-2|
 \le 2\max\{|z-2|,|z-4|\}.
\]
Therefore
\[
E_F(z)\ge1.
\]

This is also the two-point content of CSQ-T2: if the common decoder has error at most \(e\), then \(2=|4-2|\le2e\), so \(e\ge1\). The direct proof does not require \(e\) to be a bound on any other fibre.

### Upper proof

Make the new decoder choice
\[
g(\text{“even”})=3.
\]
Then
\[
|3-2|=|3-4|=1,
\]
so \(E_F(3)=1\).

The optimizer is unique: if \(z<3\), then \(|4-z|>1\); if \(z>3\), then \(|z-2|>1\).

## 2. General finite nonempty rational fibre

Let \(F\subseteq\mathbb Q\) be finite and nonempty. Define the derived terms
\[
m=\min F,\qquad M=\max F,\qquad
c=\frac{m+M}{2},\qquad r=\frac{M-m}{2}.
\]
Because \(m,M\in\mathbb Q\), the midpoint \(c\) is rational.

### Precise claim

\[
\boxed{\min_{z\in\mathbb Q}E_F(z)=\frac{M-m}{2}=r},
\qquad
\boxed{\operatorname*{argmin}_{z\in\mathbb Q}E_F(z)=\{c\}}.
\]

### Lower proof

Only the two endpoint witnesses \(m,M\in F\) are used:
\[
M-m
 \le |M-z|+|z-m|
 \le 2E_F(z).
\]
Hence
\[
E_F(z)\ge\frac{M-m}{2}=r.
\]

Indeed, any two known members \(u,v\in F\) yield the possibly non-sharp bound
\[
E_F(z)\ge\frac{|u-v|}{2}.
\]

### Upper proof

Choose the new estimate \(z=c\). For every \(y\in F\), global minimality and maximality give
\[
m\le y\le M.
\]
Thus
\[
-r\le y-c\le r,
\]
and consequently
\[
|y-c|\le r.
\]
Therefore \(E_F(c)\le r\), which matches the lower bound.

For uniqueness, if \(z<c\), then
\[
|M-z|=M-z> M-c=r.
\]
If \(z>c\), then
\[
|z-m|=z-m>c-m=r.
\]
Thus only \(z=c\) is optimal.

A useful derived identity, once the whole fibre is known to lie between \(m\) and \(M\), is
\[
E_F(z)=\max\{|z-m|,|z-M|\}=r+|z-c|.
\]

## 3. Exactly where exhaustive coverage is needed

- The **lower-bound inequality** does not require exhaustive coverage once two members are available. It remains valid for any pair of witnesses.
- The **upper proof** requires the fibre-wide statement
  \[
  \forall y\in F,\quad m\le y\le M.
  \]
  For a raw finite list, this requires checking every member, or invoking a finite min/max theorem that encapsulates that check.
- Finding and certifying that a proposed \(m,M\) really are the extrema also requires complete coverage. This is preprocessing needed to make the lower bound sharp, not part of the two-witness triangle inequality itself.

### Countermodel to an upper bound without coverage

Suppose only \(2\) and \(4\) have been inspected, but the actual fibre is
\[
F'=\{2,4,100\}.
\]
The two-witness lower bound \(E_{F'}(z)\ge1\) remains valid, but the proposed estimate \(z=3\) has
\[
E_{F'}(3)=97,
\]
not \(1\). The actual optimum is \(49\), attained at \(51\). Thus unseen fibre members can destroy the upper bound but not the witnessed lower bound.

## 4. Requiring the estimate to be observed

The restriction \(z\in F\) is an additional experimental constraint, not a consequence of CSQ-T2. Define
\[
\delta=\min_{a\in F}|a-c|.
\]

### Precise claim

\[
\boxed{\min_{a\in F}E_F(a)=r+\delta}.
\]
The optimal observed estimates are exactly
\[
\boxed{\{a\in F:|a-c|=\delta\}},
\]
the observed answers nearest to the midpoint.

### Lower proof

For any allowed estimate \(a\in F\), the endpoints give
\[
E_F(a)\ge\max\{a-m,M-a\}.
\]
Using \(c=(m+M)/2\) and \(r=(M-m)/2\),
\[
\max\{a-m,M-a\}
=\max\{r+(a-c),r-(a-c)\}
=r+|a-c|
\ge r+\delta.
\]

### Upper proof

Finiteness gives an \(a^\ast\in F\) satisfying
\[
|a^\ast-c|=\delta.
\]
For every \(y\in F\), since \(m\le y\le M\),
\[
|a^\ast-y|
\le\max\{a^\ast-m,M-a^\ast\}
=r+|a^\ast-c|
=r+\delta.
\]
Thus the lower bound is attained.

Choosing one nearest answer when there is a tie is a **new choice**; the set of tied optimizers is derived.

For \(F=\{2,4\}\),
\[
c=3,\qquad r=1,\qquad\delta=1,
\]
so the observed-answer optimum is
\[
1+1=2.
\]
Both \(2\) and \(4\) are optimal. If \(c\in F\), the restriction causes no increase; otherwise it adds exactly the distance from \(c\) to the nearest observed answer.

## 5. What survives the continuum test

The finite-fibre minimax theorem and the observed-answer formula survive. They use only the shared coarse reading, rational absolute distance, finiteness, and the triangle inequality. W, PC-1, Q-T5, DER-67, tower threads, and the archived \(D\) are not used.

No continuum or larger-carrier conclusion follows from this calculation. For example, as a countermodel to a blind infinite extrapolation, let
\[
F_\infty=\mathbb Q\cap(\sqrt2,\sqrt2+2).
\]
With supremal error,
\[
\sup_{y\in F_\infty}|z-y|
=1+\left|z-(\sqrt2+1)\right|.
\]
Its infimum over rational \(z\) is \(1\), but it is not attained because the required midpoint \(\sqrt2+1\) is irrational. With a literal maximum, the worst error is not attained in \(F_\infty\) at all. Hence OWE-10’s larger-carrier or completion result requires separate hypotheses and proof; it cannot be carried forward from the finite argument alone.