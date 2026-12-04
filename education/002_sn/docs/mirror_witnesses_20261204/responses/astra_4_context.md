**4.** Take \(S=\{1/2\}\) and \(T=\{1/4,3/4\}\). Both satisfy \(J(S)=S\) and \(J(T)=T\), but \(J\) fixes the point of \(S\) and exchanges the two points of \(T\). The distinguishing observation is **pointwise fixedness**, not setwise invariance. If the coordinates are readable, \(D(U)=\max_{t\in U}|t-1/2|\) gives \(D(S)=0\) and \(D(T)=1/4\). A report of mirror invariance alone does not expose that difference.

The concrete \(S(6)\) integer lift is \(u(x)=(x,0)\), with
\[
\widehat r(x,y)=
\begin{cases}
\mathrm{inl}(x),&y=0,\\
\mathrm{NON\_DESCENT},&y\ne0.
\end{cases}
\]
Here `NON_DESCENT` is an explicit negative image-membership result, not the absence of a receipt. Choose the computable readout \(d_0(x)=|x/4-1/2|\); \(x/4\) is our chosen coordinate, not a metric supplied by MSS. After lifting, measure \(d_1\) by applying \(d_0\) to the recovered integer. Exact descent gives \(d_1(u(x))=d_0(x)\): preservation, not contraction.

For the same readout after \(m\) lifts, a strengthening would be
\[
m\,d_m^2\le B(x)\qquad(m\ge1,\ B(x)<\infty\text{ independent of }m),
\]
giving \(d_m\le\sqrt{B(x)/m}\). **The recovery law does not imply this.** As a countermodel, take \(A_n=\mathbb Z^{n+1}\) and append a zero at every stage, testing and stripping it on descent. Starting at \(x=1\) gives \(d_m=1/4\) at every stage. Recording \(m\) identical copies of this witness gives total squared deviation \(m/16\) and mean squared deviation \(1/16\). The proposed bound would require \(m/16\le B(1)\) for all \(m\).

A sufficient extra hypothesis would be that the lifts exhibit checkably disjoint regions \(E_1,\dots,E_m\) in one fixed resource space of finite mass \(B(x)\), each with mass at least \(d_m^2\). Then \(m d_m^2\le\sum_i\mu(E_i)=\mu(\bigcup_i E_i)\le B(x)\). Recounting one positive-mass region fails disjointness. The MSS-N level-06 contract supplies neither this separation, the mass lower bound, nor the common budget: it specifies old-image recovery and typed refusal, and does not license the successor lift to MSS-7.