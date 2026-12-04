## Choice and inspection boundary

I choose **realization of every compatible thread by the actual states**, and test **PC-1**. I make no claim about the loss-modulus branch.

**Source paths supplied:**

- Original CODA material: `atlas/archive/070_witnessed_difference_programme/docs/`
- Related formalization: `fm/lean/WitnessedDifference/DyadicPresentation.lean`

I could not open the checkout at revision `447152ae177badf34cf890346231051eee4df7b0`. The exact archive filename, Lean declaration name, and source lines are therefore **unverified**. What I inspected was exactly the supplied PC-1 statement:

> Uniform control in the presentation distance gives a unique uniformly continuous extension of \(q\) to the completion of the actual image when the answer space is complete.

The declaration below is a precise normalization of that statement, not a claimed verbatim repository declaration.

## Terms and provenance

- **Original terms:**  
  \[
  C_j=\mathbb Z/(2^j),\qquad
  \rho_{k,j}([a]_{2^k})=[a]_{2^j},
  \]
  actual states \(m\in\mathbb Z\), residue readings
  \[
  R_j(m)=[m]_{2^j},
  \]
  and discrete
  \[
  D=\mathbb Z[1/2]/\mathbb Z.
  \]
- **Derived terms:** the compatible-thread space
  \[
  P=\varprojlim_j C_j
   =\{(a_j)_{j\ge1}:\rho_{j+1,j}(a_{j+1})=a_j\},
  \]
  and total readout
  \[
  R:\mathbb Z\to P,\qquad R(m)=(R_j(m))_{j\ge1}.
  \]
- **New choice for the countermodel:** the prefix metric on \(P\), and \(P\) as the complete answer space. This metric is not claimed to be source-forced.

The discrete direct colimit \(D\) is left unchanged. It is not identified with the inverse-limit thread space \(P\).

## PC-1: declaration and quantifiers

Let \(X\) be the marks, \(p:X\to A_0\) a presentation, \(A=p(X)\) its actual image, and \(q:X\to Y\). In metric form, PC-1 says:

\[
\begin{aligned}
\forall X,p,q,Y,\quad
&\Bigl[
Y\text{ complete}
\ \land\\
&\quad\forall\varepsilon>0\ \exists\delta>0\ \forall x,x'\in X,\ 
d_A(p(x),p(x'))<\delta
\Rightarrow d_Y(q(x),q(x'))<\varepsilon
\Bigr]\\
&\Longrightarrow
\exists!\,\widehat q:\widehat A\to Y
\end{aligned}
\]
such that \(\widehat q\) is uniformly continuous and
\[
\forall x\in X,\qquad
\widehat q(\eta(p(x)))=q(x),
\]
where \(\eta:A\to\widehat A\) is the completion embedding.

Uniform control first implies that \(q\) is constant on each \(p\)-fibre: if \(p(x)=p(x')\), their presentation distance is zero, so \(d_Y(q(x),q(x'))<\varepsilon\) for every \(\varepsilon>0\), hence \(q(x)=q(x')\). Thus \(q\) factors through a uniformly continuous map \(A\to Y\).

The conclusion quantifies existentially over an **extension function**. It contains no assertion
\[
\forall z\in\widehat A\ \exists x\in X,\qquad \eta(p(x))=z.
\]

## Precise claim

\[
\boxed{\text{PC-1 does not imply that every compatible thread is realized by an actual state.}}
\]

## Countermodel satisfying PC-1

Give \(P\) the prefix metric
\[
d_P(s,t)=
\begin{cases}
0,&s=t,\\
2^{-N(s,t)},&s\ne t,
\end{cases}
\]
where
\[
N(s,t)=\max\{n\ge0:\forall j\le n,\ s_j=t_j\}.
\]

### 1. \(P\) is complete

If \((s^{(r)})_r\) is Cauchy, then for every fixed \(n\), its first \(n\) coordinates eventually stabilize. Let \(a_j\) be the eventual value of coordinate \(j\). Compatibility survives stabilization:
\[
\rho_{j+1,j}(a_{j+1})=a_j.
\]
Thus \(a=(a_j)_j\in P\), and \(s^{(r)}\to a\).

### 2. Integer readouts are separated and dense

If \(R(m)=R(m')\), then \(2^j\mid m-m'\) for every \(j\), so \(m=m'\). Hence \(R\) separates integer states.

For density, let \(s=(s_j)\in P\) and fix \(n\). Choose an integer \(m_n\) representing \(s_n\in C_n\). Compatibility gives
\[
R_j(m_n)=s_j\qquad(j\le n),
\]
so
\[
d_P(R(m_n),s)\le2^{-n}.
\]
Therefore
\[
\overline{R(\mathbb Z)}=P,
\]
and \(P\) is the completion of the actual image \(R(\mathbb Z)\).

### 3. PC-1 holds

Take
\[
A=R(\mathbb Z),\qquad Y=P,
\]
and let the induced query be the inclusion
\[
f:A\to P,\qquad f(a)=a.
\]
It is an isometry, hence uniformly continuous, and \(P\) is complete. PC-1 therefore supplies the unique extension
\[
\widehat f:P\to P.
\]
It is simply
\[
\widehat f(s)=s.
\]

More generally, the ordinary metric completion theorem validates PC-1 for every metric-space instance in this model.

## A compatible thread with no integer realization

Define
\[
u_j=\sum_{r=0}^{j-1}(-2)^r
    =\frac{1-(-2)^j}{3},
\qquad
t_j=[u_j]_{2^j}.
\]

### All-level compatibility

For \(k\ge j\),
\[
u_k-u_j
=\sum_{r=j}^{k-1}(-2)^r
=(-2)^j\sum_{r=0}^{k-j-1}(-2)^r,
\]
which is divisible by \(2^j\). Hence
\[
\rho_{k,j}(t_k)=t_j.
\]
Thus \(t=(t_j)_j\in P\).

### All-level equation

Since
\[
3u_j=1-(-2)^j\equiv1\pmod{2^j},
\]
we have
\[
3t_j=[1]_{2^j}
\qquad\text{for every }j.
\]

### Every finite prefix is realized

At depth \(n\), choose the integer \(m_n=u_n\). Then
\[
R_j(m_n)=t_j\qquad(j\le n).
\]

### No one integer realizes the thread

Suppose \(m\in\mathbb Z\) satisfied \(R_j(m)=t_j\) for every \(j\). Then
\[
3m\equiv1\pmod{2^j}
\qquad\text{for every }j.
\]
Thus every \(2^j\) divides the fixed integer \(3m-1\), forcing
\[
3m-1=0.
\]
That would give \(m=1/3\notin\mathbb Z\), a contradiction.

Therefore
\[
\boxed{\neg\exists m\in\mathbb Z\ \forall j,\ R_j(m)=t_j.}
\]

Nevertheless PC-1 evaluates the extended readout at this completion point:
\[
\widehat f(t)=t.
\]
It supplies a \(P\)-valued answer at \(t\); it does not supply an integer whose readout is \(t\).

## Quantifier distinction

Finite-prefix realization survives:

\[
\boxed{
\forall t\in P\ \forall n\ \exists m\in\mathbb Z\
\forall j\le n,\quad R_j(m)=t_j.
}
\]

Full realization fails:

\[
\boxed{
\neg\left(
\forall t\in P\ \exists m\in\mathbb Z\
\forall j,\quad R_j(m)=t_j
\right).
}
\]

The counterexample \(t=(3^{-1}\bmod2^j)_j\) already witnesses the failure.

## Smallest surviving theorem and missing term

The smallest surviving theorem is:

\[
\boxed{
R(\mathbb Z)\text{ is a dense proper subset of the complete prefix space }P,
\text{ and PC-1 extends answers from }R(\mathbb Z)\text{ to }P
\text{ without turning completion points into actual states.}
}
\]

The missing term is an independent **carrier admission**, not another continuity theorem:

\[
\boxed{
\mathsf{carrier\_admission}:\quad
\exists S,\ R_S:S\twoheadrightarrow P
\text{ extending the integer readout}.
}
\]

With the actual carrier fixed as \(\mathbb Z\), that surjectivity statement is false. A consistent new choice is to enlarge the operational carrier to \(S=P\) with readout \(\mathrm{id}_P\). Neither PC-1 nor the discrete algebraic colimit \(D\) forces that enlargement.