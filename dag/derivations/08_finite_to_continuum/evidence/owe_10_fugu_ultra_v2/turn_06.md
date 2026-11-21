**Source status.** The cited checkout and archived CODA documents were not available for inspection here, so their contents are **unverified**. The source assessment below is limited to the supplied statements.

## Terms and provenance

Let
\[
V_H(m)=(v_1(m),\ldots,v_H(m)),\qquad
v_j(m)=\left[\frac{m}{2^j}\right]\in\mathbb T,
\]
with
\[
L_H(x,y)=\max_{1\le j\le H}w_jd_{\mathbb T}(x_j,y_j),
\qquad
p_n(m)=m\bmod2^n.
\]

- **Original terms:** integer states, profiles \(p_n\), character answers \(v_j\), one fixed schedule \(0<w_j\le1\), and finite-horizon losses \(L_H\).
- **Derived terms:** the tail envelope
  \[
  \tau_n=\sup_{j>n}w_j
  \]
  and finite-fibre diameters.
- **New choices:** a representative for each residue, the decoder constructed below, and—if adopted—an infinite weighted metric.

No infinite answer carrier is needed for the theorem: every answer list and every quantified horizon remains finite.

## Uniform all-horizon theorem

Consider the property
\[
\begin{aligned}
\forall\varepsilon\in\mathbb Q_{>0}\ \exists n\
\exists(G_{n,H})_{H>n}\ \forall H>n\ \forall m\in\mathbb Z:\\
L_H\!\left(V_H(m),G_{n,H}(p_n(m))\right)\le\varepsilon,
\end{aligned}
\]
where the decoder family may be required to commute with truncation.

### Precise claim

This property holds exactly when
\[
\boxed{\tau_n\longrightarrow0,}
\]
or equivalently,
\[
\boxed{w_j\longrightarrow0.}
\]

Monotonicity and summability are unnecessary.

## Sharp finite-horizon fibre calculation

For every \(n<H\), the exact pairwise diameter of any \(p_n\)-fibre is
\[
\boxed{
\Delta_{n,H}
=\frac12\max_{n<j\le H}w_j.
}
\]

### Upper proof

If \(m'\equiv m\pmod{2^n}\), write \(m'-m=2^nt\). For \(j\le n\),
\[
v_j(m')-v_j(m)=[2^{n-j}t]=[0].
\]
For \(j>n\), shorter-arc distance is at most \(1/2\). Hence
\[
L_H(V_H(m),V_H(m'))
\le\frac12\max_{n<j\le H}w_j.
\]

### Attaining pair

Choose
\[
j_\ast\in\operatorname*{arg\,max}_{n<j\le H}w_j
\]
and an integer representative \(a\) of the observed residue. Set
\[
m_0=a,\qquad m_1=a+2^{j_\ast-1}.
\]
Since \(j_\ast-1\ge n\), they have the same depth-\(n\) profile. At level \(j_\ast\),
\[
d_{\mathbb T}\bigl(v_{j_\ast}(m_0),v_{j_\ast}(m_1)\bigr)
=d_{\mathbb T}([0],[1/2])=\frac12.
\]
Thus their loss is exactly \(w_{j_\ast}/2\).

Consequently,
\[
\boxed{
\sup_{H>n}\Delta_{n,H}=\frac{\tau_n}{2}.
}
\]
This may be a supremum rather than an attained maximum.

## Decoder when the tail condition holds

For \(a\in C_n=\mathbb Z/(2^n)\), make the new choice of the representative
\[
\bar a\in\{0,\ldots,2^n-1\},
\]
and define
\[
\boxed{G_{n,H}(a)=V_H(\bar a).}
\]
These decoders are truncation-compatible and return the answer list of an actual state consistent with the observation.

If \(m=\bar a+2^nt\), the decoder is exact through level \(n\). At every later level its unweighted error is at most \(1/2\), so
\[
L_H\bigl(V_H(m),G_{n,H}(a)\bigr)
\le\frac12\max_{n<j\le H}w_j
\le\frac{\tau_n}{2}.
\]
Given rational \(\varepsilon>0\), choose \(n\) with \(\tau_n\le2\varepsilon\). The same depth and decoder rule then work simultaneously for every finite \(H>n\).

## Obstruction when the tail condition fails

Suppose \(w_j\nrightarrow0\). Then there is a rational \(c>0\) such that, after every depth \(n\), some \(j>n\) satisfies \(w_j>c\).

For that \(j\), choose
\[
\boxed{m_0=0,\qquad m_1=2^{j-1},\qquad H=j.}
\]
They have the same depth-\(n\) profile. For \(k<j\),
\[
v_k(m_1)=[2^{j-1-k}]=[0]=v_k(m_0),
\]
whereas
\[
v_j(m_0)=[0],\qquad v_j(m_1)=[1/2].
\]
Therefore
\[
L_j(V_j(m_0),V_j(m_1))=\frac{w_j}{2}>\frac c2.
\]

Any decoder assigns the same output \(z\) to these two states. The triangle inequality gives
\[
\max\{L_j(V_j(m_0),z),L_j(V_j(m_1),z)\}
\ge\frac{w_j}{4}>\frac c4.
\]
Thus any rational tolerance \(\varepsilon<c/4\) fails at every proposed depth.

## Pairwise ambiguity versus decoder error

The all-horizon pairwise ambiguity is
\[
\Delta_n=\frac{\tau_n}{2}.
\]

If the decoder must return the answer list of a state consistent with the observation, its exact minimax error is also
\[
R_n^{\mathrm{state}}=\frac{\tau_n}{2}.
\]

If arbitrary coordinatewise answer lists are allowed, the exact radius can be smaller:
\[
R_n^{\mathrm{arb}}
=
\sup_{r\ge1}
w_{n+r}\left(\frac12-\frac1{2^{r+1}}\right).
\]
Indeed, at coordinate \(n+r\), a profile fibre projects to \(2^r\) equally spaced circle points, whose smallest enclosing radius is
\[
\frac{2^r-1}{2^{r+1}}.
\]
Hence
\[
\frac{\tau_n}{4}\le R_n^{\mathrm{arb}}\le\frac{\tau_n}{2}.
\]
Both decoder contracts therefore give vanishing whole-list error exactly when \(w_j\to0\), although their numerical errors differ.

Examples:

- \(w_j=1\): fails.
- \(w_j=2^{-j}\) or \(w_j=1/j\): works.
- The nonmonotone schedule
  \[
  w_{2r-1}=\frac1{2r},\qquad w_{2r}=\frac1r
  \]
  works because it still tends to zero.
- Sparse unit spikes, such as \(w_{2^r}=1\), fail.

## Does a supplied CODA or DER-67 term force this condition?

### Precise claim

No supplied CODA or DER-67 term forces \(w_j\to0\).

### Countermodel

Keep all supplied tower data unchanged:
\[
C_j=\mathbb Z/(2^j),\qquad
k\mapsto2k,\qquad
b\mapsto b\bmod2^j,\qquad
\langle k,b\rangle_j=\left[\frac{kb}{2^j}\right].
\]
Expand that same tower once with \(w_j=1\) and once with \(w_j=2^{-j}\). Every stated tower equation remains true in both expansions, while the tail condition fails in the first and holds in the second. Therefore it is not derivable from those tower terms.

In particular:

- DER-67 specifies no cross-level weights or whole-list metric.
- The denominator \(2^j\) in a character does not itself impose weight \(2^{-j}\); every level still admits a half-turn difference.
- PC-1 assumes uniform control and therefore cannot generate the control needed for its own premise.
- Merely listing `infinite_completion_terms`, or distinguishing discrete \(D\) from circle-subspace \(D\), supplies no stated weighted max metric.

An uninspected CODA passage could contain an additional scale axiom, but that remains **unverified**.

## Status of the proposed infinite metric

Declaring
\[
d_w(x,y)=\sup_{j\ge1}w_jd_{\mathbb T}(x_j,y_j)
\]
requires an infinite-list carrier and a cross-coordinate aggregation rule. Both are **new candidate choices**. Moreover, \(d_w\) is a bounded metric for every positive schedule, including \(w_j=1\); the metric axioms alone do not force tail decay.

An independent source could force decay by specifying the product or finite-prefix uniformity and requiring \(d_w\) to realize it. Conditionally, consider
\[
V(2^{j-1}).
\]
For each fixed coordinate \(k\), it eventually agrees with \(V(0)\), since
\[
v_k(2^{j-1})=[2^{j-1-k}]=[0]\qquad(j>k).
\]
Thus it converges to \(V(0)\) in finite-prefix/product convergence. But
\[
d_w\bigl(V(2^{j-1}),V(0)\bigr)\ge\frac{w_j}{2}.
\]
Compatibility with that independently sourced uniformity would force \(w_j\to0\). Alternatively, an explicit sourced scale law such as \(w_j=2^{-j}\) would suffice.

What survives without such a source is only the finite-stage theorem
\[
\boxed{
\text{uniform control over every finite horizon}
\iff
w_j\to0.
}
\]
The weighted infinite metric and any associated completion remain candidate choices, not DER-67 consequences.