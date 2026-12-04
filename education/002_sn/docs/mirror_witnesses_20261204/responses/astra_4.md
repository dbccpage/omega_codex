**4.** Take \(S_0=\{1/2\}\) and \(S_1=\{1/4,3/4\}\). Both are \(J\)-invariant. The distinguishing observation is whether a point equals **its own** mirror: \(J(t)=t\) throughout \(S_0\), whereas \(J(t)\ne t\) throughout \(S_1\). A participant given only the report \(J(S)=S\) cannot distinguish them. An explicit inequality verdict is evidence of an off-center point; failure to receive an equality verdict is not.

**A concrete MSS lift.** Take a finite simple \(d\)-regular bipartite graph \(G\), \(d\ge3\). In a signed \(2\)-lift, positive edges lift within sheets and negative edges across sheets. Writing \(A_+,A_-\) for the unsigned adjacency matrices of the two edge sets, the sheet-even and sheet-odd subspaces give
\[
A_{\widehat G}=
\begin{pmatrix}A_+&A_-\\A_-&A_+\end{pmatrix}
\simeq A_G\oplus A_\sigma,\qquad A_\sigma=A_+-A_-.
\]
At each step choose a signing with \(\|A_\sigma\|_{\rm op}\le R:=2\sqrt{d-1}\), for instance the first such signing in a fixed ordering. The Marcus–Spielman–Srivastava signing theorem supplies the upper eigenvalue bound, and bipartiteness makes it two-sided. The lift remains \(d\)-regular and bipartite, so the rule iterates.

Given the graph, measure the **outlier fraction**
\[
p(G)=\frac{\#\{j:|\lambda_j(A_G)|>R\}}{|V(G)|},
\]
counting multiplicities. This has a literal mirror interpretation: for \(q=d-1\), take the two roots of \(z^2-\lambda z+q=0\) and set \(t=\log_q|z|\). Their product is \(q\), so their coordinates are \(t,1-t\); both equal \(1/2\) exactly when \(|\lambda|\le 2\sqrt q\).

The old block retains every outlier and the new block adds none. Thus the numerator stays fixed while the denominator doubles. After \(m\) lifts,
\[
p(G_m)=2^{-m}p(G_0)\le 2^{-m}.
\]
**The gain is in density, not displacement:** no inherited off-center coordinate moves at all.

**Duplication test.** Take \(m\) labeled copies of one witness \(a\ne1/2\), adjoining its mirror to each copy. The off-center fraction is still \(1\) and the displacement is still \(|a-1/2|\). The graph counterpart is the all-positive signing: \(\widehat G=G\sqcup G\), so even after \(m\) such lifts \(p(G_m)=p(G_0)\). The precise input excluding duplication **of outliers in the new block** is the MSS signing choice at each level. The all-positive signing fails it because \(A_\sigma=A_G\) has eigenvalue \(d>R\).

Nothing excludes reporting the *same inherited witness* at every level. A pointwise bound such as \(m|a-1/2|^2\le C\) would need further input, for example a distinct charge of at least \(|a-1/2|^2\) per level against an \(m\)-independent budget \(C\). This tower supplies no such charge: the lifted old eigenvector has zero component in the new odd subspace.