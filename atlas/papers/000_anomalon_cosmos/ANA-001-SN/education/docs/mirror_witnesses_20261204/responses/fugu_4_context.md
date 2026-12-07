**4. What an MSS lift would need beyond reflection**

### 1. Reflection does not imply concentration at \(1/2\)

For \(0<\delta\le \tfrac12\), let
\[
S_{\mathrm{cent}}=\left\{\tfrac12\right\},
\qquad
S_{\mathrm{off}}=
\left\{\tfrac12-\delta,\tfrac12+\delta\right\}.
\]
Both are preserved by \(J(t)=1-t\):
\[
J(S_{\mathrm{cent}})=S_{\mathrm{cent}},\qquad
J(S_{\mathrm{off}})=S_{\mathrm{off}}.
\]
However, \(J\) fixes the point of \(S_{\mathrm{cent}}\) and exchanges the two points of \(S_{\mathrm{off}}\).

The distinguishing coordinate observation is, for example,
\[
D(S)=\max_{t\in S}\left|t-\tfrac12\right|.
\]
Then
\[
D(S_{\mathrm{cent}})=0,\qquad D(S_{\mathrm{off}})=\delta.
\]
Equivalently, test pointwise fixity \(J(t)=t\), rather than setwise invariance \(J(S)=S\). Cardinality also happens to distinguish these specially constrained ordinary sets, but that parity fact is not an MSS image-membership test.

This observation is participant-accessible only when the real coordinate \(t\) is exposed by the interface. The MSS files themselves expose descent results; they do not intrinsically assign a real coordinate or metric.

### 2. The source-established MSS rule

Under the stated hypotheses—an injection \(u:A\to B\), decidable image, and a computable inverse on that image—S(6) defines
\[
\widehat r(y)=
\begin{cases}
\operatorname{inl}(x),&y=u(x),\\
\mathrm{NON\_DESCENT},&y\notin u(A),
\end{cases}
\]
and establishes
\[
\widehat r(u(x))=\operatorname{inl}(x).
\]

To compare a real-valued quantity before and after a lift, one must additionally supply protected coordinates
\[
F_i:A_i\to\mathbb R,\qquad F_{i+1}\circ u_i=F_i.
\]
Define
\[
d_i(x)=\left|F_i(x)-\tfrac12\right|.
\]
Then one lift gives the exact equality
\[
d_{i+1}(u_i(x))=d_i(x).
\]
For a tower \(U_m=u_{m-1}\circ\cdots\circ u_0\), induction under the per-stage hypotheses gives
\[
d_m(U_mx)=d_0(x).
\]
Thus the lift preserves displacement; it does not contract it. This composite statement is a conditional induction, not a claim that nested towers were formally verified in the excerpts.

### 3. No \(m\)-improving quantitative inequality follows

A tempting additional estimate would be a uniform energy bound
\[
\tag{E_m}
\sum_{i=1}^{m}d_i^2\le C,
\]
where \(C\) is independent of \(m\). If the \(m\) observations all concern a witness with displacement \(d\), then \((E_m)\) would imply
\[
md^2\le C,\qquad d\le\sqrt{\frac Cm},
\]
which strengthens with \(m\).

But \(m\) identical copies invalidate this premise. Take \(F(x)=0\), hence \(d=\tfrac12\). Then
\[
\sum_{i=1}^{m}d_i^2=\frac m4,
\]
so \((E_m)\) fails whenever \(m>4C\).

This failure persists even for a genuinely growing tower. Let
\[
A_i=\{x,z_1,\ldots,z_i\},\qquad A_i\hookrightarrow A_{i+1}
\]
be inclusion, with exact descent on old elements and
\(\widehat r_i(z_{i+1})=\mathrm{NON\_DESCENT}\). Set \(F_i\equiv0\). Every transport equation holds, every \(z_i\) is syntactically new, yet every one has the same displacement \(1/2\). If reflection closure is desired, add fresh labelled pairs with coordinates \(0\) and \(1\); each pair still has displacement \(1/2\).

Consequently, neither
\[
\sum_{i=1}^{m}d_i^2\le C
\]
nor any contraction
\[
d_m(U_mx)\le\varphi(m)d_0(x),\qquad \varphi(m)\to0,
\]
is established by the MSS contract. The latter is directly contradicted on any protected off-centre old witness by the exact equality \(d_m=d_0\).

### 4. What extra hypothesis would be needed?

To obtain a deterministic \(m\)-improving estimate, one would need additional semantic structure, such as:

1. fresh witnesses represent nonduplicated or orthogonal information; and  
2. their total squared contribution obeys an \(m\)-independent norm budget.

For probabilistic amplification, one would instead need explicit centering, boundedness, and conditional independence or a stated decorrelation condition. Merely forbidding exact duplicates is not by itself enough to prove a uniform energy bound.

The tower supplies only **syntactic freshness**: when the established rule returns `NON_DESCENT`, that is a positive negation receipt certifying
\[
y\notin u(A).
\]
It does not supply semantic nonduplication. The equation \(F'\circ u=F\) constrains \(F'\) only on the old image, so fresh generators may receive identical meanings or coordinates. Likewise, rejecting a relation that collapses old generators does not make new generators independent or orthogonal.

Finally, absence of a result is not a `NON_DESCENT` receipt. The MSS-6 boundary warning explicitly leaves open whether every proposal reaches a valid terminal certificate.

The Lean evidence cited is local to `old_image_base`; MSS-N Level 06 remains a specified contract requiring a concrete checker. No graph-lift estimate is supplied, and any such theorem would be an additional import. The finite reflection analogy therefore proves neither quantitative localization nor GRH.