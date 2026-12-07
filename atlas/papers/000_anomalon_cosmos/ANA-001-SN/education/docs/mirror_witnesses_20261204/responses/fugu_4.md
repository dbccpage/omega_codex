### 4. Reflection versus quantitative control

Let
\[
S_{\mathrm{fix}}=\left\{\frac12\right\},
\qquad
S_{\mathrm{pair}}=\left\{\frac14,\frac34\right\}.
\]
Both satisfy \(J(S)=S\) for \(J(t)=1-t\), but every point of \(S_{\mathrm{fix}}\) is fixed while no point of \(S_{\mathrm{pair}}\) is fixed. The statistic
\[
\Delta(S)=\max_{t\in S}\left|t-\frac12\right|
\]
gives \(0\) and \(1/4\), respectively.

The decisive observation is a located off-axis point \(t\neq 1/2\). Seeing \(t=1/4\) is a positive receipt refuting “all points are fixed.” Merely having received no such point is not an affirmative receipt, unless the finite set has been exhaustively inspected.

### The actual 2-lift

Assume \(G\) is connected, \(d\)-regular, bipartite, and \(d\ge3\). For a signing \(\sigma:E(G)\to\{\pm1\}\), write
\[
A_G=A^++A^-,
\qquad
A_\sigma=A^+-A^-.
\]
The adjacency matrix of the 2-lift is
\[
A_{\widetilde G}=
\begin{pmatrix}
A^+&A^-\\
A^-&A^+
\end{pmatrix}
\sim A_G\oplus A_\sigma .
\]
Thus \((x,x)\) carries every old eigenvalue of \(G\), while \((x,-x)\) carries the new signed spectrum.

Put
\[
R=2\sqrt{d-1}
\]
and let \(r(G)\) be the largest absolute nontrivial adjacency eigenvalue. Under the MSS-good condition
\[
(H)\qquad \|A_\sigma\|\le R,
\]
the lift is connected and
\[
r(\widetilde G)=\max\{r(G),\|A_\sigma\|\}
\le \max\{r(G),R\}.
\]
Consequently, after \(m\) good lifts,
\[
r(G_m)\le \max\{r(G_0),R\}.
\]
This does **not** become stronger with \(m\), because old witnesses persist:
\[
A_Gx=\lambda x
\quad\Longrightarrow\quad
A_{\widetilde G}(x,x)=\lambda(x,x).
\]
Hence \(r(G_m)\ge r(G_0)\). No decreasing extremal bound can erase a bad eigenvalue already present at the base.

There is, however, an honest \(m\)-dependent density statement. Let
\[
B_R(G)=\#\{\text{nontrivial }\lambda\in\operatorname{Spec}(A_G):
|\lambda|>R\},
\]
with multiplicity. Under \((H)\), the new block contributes no such eigenvalue, so
\[
B_R(G_{j+1})=B_R(G_j).
\]
Since \(|V(G_m)|=2^m|V(G_0)|\),
\[
\boxed{\;
\frac{B_R(G_m)}{|V(G_m)|}
=
2^{-m}\frac{B_R(G_0)}{|V(G_0)|}.
\;}
\]
This becomes stronger with \(m\), but only as a statement about the **proportion** of outliers. It does not show that no outlier exists.

### Duplication test

For \(m\) identical disjoint copies \(H^{\sqcup m}\),
\[
B_R(H^{\sqcup m})=mB_R(H),\qquad
|V(H^{\sqcup m})|=m|V(H)|,
\]
so the bad proportion is unchanged; \(r(H^{\sqcup m})=r(H)\) as well. Thus averaging cannot turn absence of a certificate into a certificate of absence.

More decisively, choose the all-positive signing at every level. Then
\[
A_\sigma=A_G,\qquad
\widetilde G=G\sqcup G.
\]
After \(m\) such lifts there are \(2^m\) identical copies, and
\[
\frac{B_R(G_m)}{|V(G_m)|}
=
\frac{B_R(G_0)}{|V(G_0)|}.
\]
Therefore the \(2^{-m}\) decay is not a consequence of reflection or of the block decomposition alone.

The indispensable additional hypothesis is
\[
\boxed{\text{At every level, the new anti-invariant block satisfies }
\operatorname{Spec}(A_{\sigma_j})\subseteq[-R,R].}
\]
For bipartite graphs, MSS supplies this by its interlacing-family theorem: it selects a signing with largest signed eigenvalue at most \(R\), and spectral symmetry then gives the norm bound. The tower makes this repeatable because 2-lifts preserve \(d\)-regularity and bipartiteness; moreover \(R<d\), so a good signing excludes the eigenvalues \(\pm d\) from the signed block and hence excludes the disconnected duplication lift.

Thus the tower itself does not automatically provide nonduplication: the **MSS selection at every level** does. An explicit signing, matrix, or off-threshold eigenpair is participant-checkable; the assertion that every level used an MSS-good signing is an additional theorem-backed construction condition, not something inferable from reflection or from failure to observe a counterexample.

In Ihara coordinates, reflection is the automatic reciprocal pairing of roots. MSS contributes something genuinely stronger: quantitative confinement of each new spectral block to the Ramanujan interval, hence of the corresponding new roots to the fixed line. Old bad roots still persist, and this finite mechanism does not imply GRH.