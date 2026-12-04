## Source and inspection status

No repository file was opened in this turn. In particular, the exact contents of

- `fm/lean/WitnessedDifference/DyadicPresentation.lean`,
- `dag/derivations/08_finite_to_continuum/owe_10_n23_n26_profile_preorder_and_continuum_admission.md`, and
- `atlas/archive/070_witnessed_difference_programme/docs/`

remain **unverified**. This audit uses only the supplied formulations of PC-1, DER-67, OWE-10, and the tower.

## Audit verdict

The preceding theorem is valid only as a **conditional non-implication**:

\[
\boxed{
\text{Given the prefix/inverse-limit uniformity, PC-1 extends a fixed query to }P,
\text{ but does not imply that points of }P\text{ are actual states.}
}
\]

The four examples are not countermodels to one common theorem:

- the threshold and unweighted-list examples fail PC-1’s uniform-control hypothesis;
- circle-subspace \(D\) tests topology selection, not thread realization;
- the integer carrier satisfies PC-1 and is the genuine countermodel to “extension implies realization.”

## 1. Terms

### Original terms

\[
C_j=\mathbb Z/(2^j),\qquad
\rho_{k,j}([a]_{2^k})=[a]_{2^j},
\]
the stated primal inclusions and character pairing, and the algebraic colimit
\[
D=\mathbb Z[1/2]/\mathbb Z.
\]

For integer states,
\[
R_j(m)=[m]_{2^j}.
\]

PC-1 says that a uniformly controlled fixed query into a complete answer space has a unique uniformly continuous extension to the completion of the actual presentation image.

The preceding setup also explicitly chose:

\[
\mathsf{DiscD}:\quad D\text{ has the discrete topology}.
\]

That is an assumption, not a consequence of the algebraic tower.

### Derived terms

The compatible-thread set and integer readout are

\[
P=\varprojlim_j C_j,\qquad
R(m)=(R_j(m))_{j\ge1},
\qquad
A=R(\mathbb Z)\subseteq P.
\]

Full realization by the original state carrier is the separate assertion

\[
\mathsf{Real}_{\mathbb Z}:\quad
\forall s\in P\ \exists m\in\mathbb Z,\ R(m)=s,
\]
equivalently \(A=P\).

### New terms

The PC-1 application needs an independently admitted uniformity:

\[
\mathsf{PREF}:\quad
P\text{ carries the inverse-limit/prefix uniformity}.
\]

One compatible metric is

\[
d_{\mathrm{pref}}(s,t)=
\begin{cases}
0,&s=t,\\
2^{-N(s,t)},&s\ne t,
\end{cases}
\]
where \(N(s,t)\) is the largest common-prefix depth.

Other independently needed terms are:

- \(\mathsf{TAIL}: w_j\to0\), for weighted whole-list control;
- \(\mathsf{TopColim}\): \(D\) is the topological colimit of the finite discrete stages;
- \(\mathsf{OperationalCarrierAdmission}\): a completion or larger set is admitted as an operational state carrier.

None of these follows from the supplied algebraic tower statement alone.

## 2. Countermodel audit

| Test | Terms it satisfies | Exact failed term | What it legitimately refutes |
|---|---|---|---|
| Dyadic threshold | Nested finite profiles; exact decoding at the first split; complete target \(\{0,1\}\) | Uniform control in the **ordinary distance** | “Exact finite decoding implies ordinary-distance uniform continuity” |
| Unweighted whole-list query | Integer states; all tower coordinates; exact decoding of every finite truncation; complete supremum-metric target | Uniform control of the one infinite query, equivalently \(\mathsf{TAIL}\) | “All finite horizons assemble into one uniformly controlled whole-list query” |
| Circle-subspace \(D\) | Same finite groups, maps, characters, and algebraic colimit; every fixed finite stage is discrete | It fails \(\mathsf{DiscD}\) if discreteness was assumed, and fails \(\mathsf{TopColim}\) if that stronger property is asserted | “The algebraic tower selects a topology on \(D\)” |
| Integer state carrier | Tower; discrete \(D\) may remain fixed; finite-prefix realization; separation; \(\mathsf{PREF}\); complete target \(P\); uniform control; PC-1 extension | \(\mathsf{Real}_{\mathbb Z}\) | “PC-1 extension implies every compatible thread is an actual integer state” |

Thus only the integer carrier satisfies the relevant PC-1 antecedent and conclusion while falsifying the proposed realization strengthening.

## 3. Witness calculations

### A. Dyadic threshold

Let

\[
q(x)=
\begin{cases}
0,&x<1/2,\\
1,&x\ge1/2.
\end{cases}
\]

Assigning \(1/2\) to the right first-level cell makes \(q\) exactly decodable from the first split. The target \(\{0,1\}\) is complete.

Nevertheless, for every \(\delta>0\), choose \(r\ge2\) with \(2^{-r}<\delta\) and set

\[
x_r=\frac12-2^{-r},\qquad y_r=\frac12.
\]

Then

\[
|x_r-y_r|<\delta,
\qquad
|q(x_r)-q(y_r)|=1.
\]

The exact failed term is therefore ordinary-distance uniform control. This example does not refute PC-1, because it fails PC-1’s antecedent. Changing to a profile-prefix metric would make the query uniformly controlled, but that is a changed presentation choice.

### B. Unweighted whole-list query

Let

\[
V(m)=\left(\left[\frac{m}{2^j}\right]\right)_{j\ge1},
\qquad
d_\infty(x,y)=\sup_j d_{\mathbb T}(x_j,y_j).
\]

Every finite truncation through \(H\) is determined by \(m\bmod2^H\), and the full supremum-metric product is complete.

But \(0\) and \(2^n\) have equal residues through depth \(n\), while

\[
d_{\mathbb T}\left(
\left[\frac0{2^{n+1}}\right],
\left[\frac{2^n}{2^{n+1}}\right]
\right)=\frac12.
\]

Hence

\[
d_{\mathrm{pref}}(R(0),R(2^n))=2^{-n}\longrightarrow0,
\qquad
d_\infty(V(0),V(2^n))=\frac12.
\]

Thus \(V\) is not uniformly continuous for the prefix presentation.

More generally, with weights \(w_j\),

\[
\sup_{\substack{m\equiv m'\;(\mathrm{mod}\;2^n)}}
d_w(V(m),V(m'))
=
\frac12\sup_{j>n}w_j.
\]

Therefore whole-list uniform control holds exactly when

\[
w_j\longrightarrow0.
\]

For \(w_j\equiv1\), the exact failed term is \(\mathsf{TAIL}\), or equivalently uniform control of this infinite query. Target completeness is not the problem.

### C. Circle-subspace \(D\)

Let \(D_{\mathbb T}\) carry the topology inherited from \(\mathbb R/\mathbb Z\). It has the same underlying algebraic colimit and the same canonical finite-stage images as \(D_\delta\). Each fixed finite image is discrete in either topology.

Globally,

\[
\left[\frac1{2^j}\right]\longrightarrow[0]
\quad\text{in }D_{\mathbb T},
\]

so \(D_{\mathbb T}\) is not discrete.

Therefore:

- if the theorem explicitly assumes \(\mathsf{DiscD}\), circle-subspace \(D\) is excluded by exactly that assumption;
- this exclusion does not prove that the algebraic tower forces discreteness.

It also fails the topological-colimit property. The canonical compatible maps

\[
C_j\longrightarrow D'_\delta
\]

to a discrete copy of \(D\) algebraically induce the identity

\[
D_{\mathbb T}\longrightarrow D'_\delta.
\]

That identity is not continuous. Thus \(D_{\mathbb T}\) cannot be the topological colimit of the finite discrete stages.

Conversely, if \(\mathsf{TopColim}\) is independently imposed, it forces the discrete topology: every subset of \(D\) has open inverse image in every finite discrete \(C_j\), so the final topology is discrete.

The topology on the direct colimit \(D\) does not determine the prefix topology on the inverse limit \(P\); these are different constructions.

### D. Integer state carrier

Under \(\mathsf{PREF}\), \(P\) is complete: a prefix-Cauchy sequence eventually stabilizes in every finite coordinate, and those stabilized coordinates form a compatible thread.

The integer image is dense. Given \(s=(s_j)\in P\), choose an integer \(m_n\) representing \(s_n\). Compatibility gives

\[
R_j(m_n)=s_j\qquad(j\le n),
\]

so \(R(m_n)\to s\).

It is nevertheless a proper dense subset. Define

\[
u_j=\sum_{r=0}^{j-1}(-2)^r
=\frac{1-(-2)^j}{3},
\qquad
t_j=[u_j]_{2^j}.
\]

For every \(j\),

\[
3u_j=1-(-2)^j\equiv1\pmod{2^j},
\]

and for \(k\ge j\),

\[
u_k-u_j=(-2)^j\sum_{r=0}^{k-j-1}(-2)^r,
\]

which is divisible by \(2^j\). Thus \(t=(t_j)_j\in P\), and every finite prefix is realized by \(u_n\).

If one integer \(m\) realized all of \(t\), then

\[
3m\equiv1\pmod{2^j}
\qquad\text{for every }j.
\]

Every power of two would divide \(3m-1\), forcing \(3m-1=0\), impossible in \(\mathbb Z\). Hence

\[
A=R(\mathbb Z)\subsetneq P.
\]

Now take the fixed query

\[
q_A:A\to P,\qquad q_A(a)=a.
\]

It is an isometry, and \(P\) is complete. PC-1 therefore supplies

\[
\widehat q:P\to P,\qquad \widehat q=\operatorname{id}_P.
\]

In particular \(\widehat q(t)=t\), but there is still no \(m\in\mathbb Z\) with \(R(m)=t\).

The exact missing term is actual-state surjectivity, not continuity or answer-space completeness.

## 4. Strongest surviving theorem

The prefix uniformity was a new term, so the conclusion must be conditional:

\[
\boxed{
\begin{aligned}
\mathsf{PREF}\ \land\ \mathsf{PC1}\quad\Longrightarrow\quad
& P\text{ is the completion of }A=R(\mathbb Z),\\
& A\subsetneq P,\\
& \forall Y\ \forall q:A\to Y,\\
&\quad
\bigl(Y\text{ complete}\land q\text{ uniformly continuous}\bigr)\\
&\quad\Longrightarrow
\exists!\,\widehat q:P\to Y
\text{ uniformly continuous with }\widehat q|_A=q.
\end{aligned}
}
\]

In particular:

- a query determined by a fixed finite prefix is uniformly continuous and is closed by this theorem when its target is complete;
- the integer full-prefix readout extends to \(\operatorname{id}_P\);
- an unweighted whole-list query is not covered, because it fails uniform control;
- the theorem says nothing about whether completion points are actual states.

PC-1 concludes the existence of an extension function. It contains no quantifier of the form

\[
\forall s\in P\ \exists m\in\mathbb Z,\ R(m)=s.
\]

## 5. Consequence audit

| Proposed consequence | Audit result |
|---|---|
| **Closes a fixed query** | **Yes, conditionally:** the presentation uniformity must be admitted, the particular query must be uniformly controlled, and its target must be complete. |
| **Closes every finite horizon as one unweighted infinite query** | **No.** The unweighted list fails uniform control. A sourced tail condition such as \(w_j\to0\) is additionally required. |
| **Selects a topology on \(D\)** | **No.** The algebraic tower admits both \(D_\delta\) and \(D_{\mathbb T}\). Discreteness is either stipulated or follows only after adding the separate \(\mathsf{TopColim}\) term. |
| **Realizes every compatible thread by the integer states** | **No.** The thread \(t=(3^{-1}\bmod2^j)_j\) is an explicit counterexample. |
| **Discharges OWE-10** | **Not verified.** Conditional on OWE-10 accepting \(\mathsf{PREF}\), \(P\) is a candidate for an `infinite_completion_terms` witness for a fixed query. No inspected declaration establishes that match. It does not discharge the separate larger-carrier result. |

## 6. The separate larger-carrier question

The missing statement must concern operational admission, not merely completion:

\[
\boxed{
\begin{aligned}
\exists S^+,e,\widetilde R,\quad
&\mathsf{OperationalCarrierAdmission}(S^+)\\
&{}\land e:\mathbb Z\hookrightarrow S^+\\
&{}\land \widetilde R:S^+\twoheadrightarrow P\\
&{}\land \widetilde R\circ e=R.
\end{aligned}
}
\]

Set-theoretically one can choose

\[
S^+=P,\qquad e=R,\qquad\widetilde R=\operatorname{id}_P.
\]

That does not show that \(P\) is an admitted operational state carrier; it merely exhibits a possible new choice. If all threads must be represented, any such \(S^+\) must satisfy

\[
|S^+|\ge |P|=2^{\aleph_0}.
\]

Thus the surviving result is a fixed-query extension theorem on a chosen completion. The separately missing term is an independently sourced operational larger-carrier admission; neither PC-1, the algebraic colimit \(D\), nor finite-prefix realization supplies it.