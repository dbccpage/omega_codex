# Research Responses


## Prompt 1 — Complete finite stationary comparison closure

- Model: `fugu-ultra-v2.0`
- Input characters: 685

### Input

- **Exact question:** For a finite graph of directed affine maps, what are necessary and sufficient conditions for a consistent $(R,S,W)$ realization with prescribed calibration, cycle, and relay demands?
- **Existing prerequisites:** T-P-03 through T-P-06, graph cycle sums, relay coupling.
- **Desired theorem or counterexample:** A finite algorithm returning either a realization with explicit inverse and gauge group or a minimal inconsistent cycle/relay certificate.
- **Acceptance criterion:** Exact rational examples covering complete and incomplete graphs, including a four-cycle and a relay-dominance violation, with no hidden affine assumptions.

**Supporting Documentation**

### Response

The supporting documentation does not define T-P-03–T-P-06 or the meaning of \(W\). Therefore no definition-independent theorem is possible: an interval radius, variance, and additive cost have different relay laws. The following is a complete theorem under an explicit scalar affine-tube model; if \(W\) has another meaning, only the width/relay part must be replaced.

## 1. Explicit assumptions and model

Let \(G=(V,E)\) be a finite directed multigraph. All maps act on the whole real line and have rational coefficients. An edge \(e:u\to v\) is labelled

\[
f_e(x)=a_ex+b_e,\qquad a_e\in\mathbb Q^\times,\quad b_e\in\mathbb Q.
\]

A rational \((R,S,W)\)-realization consists of

\[
A_v(t)=R_vt+S_v,\qquad R_v\in\mathbb Q^\times,\ S_v\in\mathbb Q,
\]

and edge widths \(W_e\in\mathbb Q_{\ge0}\), such that

\[
f_e=A_v\circ A_u^{-1}. \tag{1}
\]

Equivalently,

\[
R_v=a_eR_u,\qquad S_v=a_eS_u+b_e. \tag{2}
\]

Thus

\[
a_e=\frac{R_v}{R_u},\qquad
b_e=S_v-\frac{R_v}{R_u}S_u. \tag{3}
\]

Here \(W_e\) is a symmetric worst-case error measured in the target coordinate:

\[
y\in a_ex+b_e+[-W_e,W_e]. \tag{4}
\]

For two successive channels,

\[
(a_2,b_2,W_2)\circ(a_1,b_1,W_1)
=
\bigl(a_2a_1,\ a_2b_1+b_2,\ |a_2|W_1+W_2\bigr). \tag{5}
\]

Consequently, for a directed relay path \(P=e_1\cdots e_k\),

\[
L_P(W)=
\sum_{i=1}^{k}
\left(\prod_{j=i+1}^{k}|a_{e_j}|\right)W_{e_i}. \tag{6}
\]

A direct tube contains the relay tube precisely when

\[
W_d\ge L_P(W). \tag{7}
\]

If “dominance” means instead that the direct channel is more precise or cheaper, use \(W_d\le L_P(W)\). The theorem permits either inequality, equality, and finite rational bounds.

Only directed physical paths are relays. Traversing an edge backwards below is an algebraic operation used for consistency checking; it does not assert that a physical reverse channel exists.

### Calibration encoding

A full calibration \(A_v=C_v\) is encoded by adding a fixed virtual vertex \(0\), setting \(A_0=\mathrm{id}\), and adding a virtual edge \(0\to v\) labelled \(C_v\).

A demand that a path \(P:u\leadsto v\) have prescribed center map \(h\) is encoded by adding a comparison edge \(u\to v\) labelled \(h\). The resulting cycle is consistent exactly when \(f_P=h\). Virtual edges have no width unless one is explicitly prescribed.

## 2. Affine cycle condition

Affine composition and inversion are

\[
(a_2,b_2)\circ(a_1,b_1)
=(a_2a_1,a_2b_1+b_2),
\]

\[
(a,b)^{-1}
=
\left(\frac1a,-\frac ba\right). \tag{8}
\]

For a closed walk \(C\), replace a backwards-traversed edge by its inverse. If the resulting ordered labels are

\[
h_i(x)=\alpha_ix+\beta_i,\qquad i=1,\dots,k,
\]

then the holonomy \(h_k\circ\cdots\circ h_1\) is

\[
\alpha_C=\prod_{i=1}^k\alpha_i,
\qquad
\beta_C=
\sum_{i=1}^k
\left(\prod_{j=i+1}^k\alpha_j\right)\beta_i. \tag{9}
\]

The exact cycle condition is

\[
(\alpha_C,\beta_C)=(1,0). \tag{10}
\]

Thus checking only \(\prod\alpha_i=1\), or using an unweighted sum \(\sum\beta_i\), is insufficient.

## 3. Necessary-and-sufficient theorem

### Affine-relay realization theorem

Under the model above, with a finite list of non-strict rational width and relay demands, a rational \((R,S,W)\)-realization exists if and only if all three conditions hold:

1. **Affine validity.** Every physical, calibration, and comparison map has nonzero slope. If orientation-preserving frames are required, every such slope is positive.

2. **Affine flatness.** Every closed walk in the augmented underlying graph has holonomy \((1,0)\). It is sufficient to check the fundamental cycles of any spanning forest.

3. **Width feasibility.** The rational linear system containing
   - \(W_e\ge0\);
   - prescribed width values and bounds;
   - relay rows \(W_d\mathrel{\bowtie}L_P(W)\), where \(\bowtie\in\{\le,=,\ge\}\);
   - any cycle-width rows \(L_C(W)\mathrel{\bowtie}c_C\);
   - and, when two physical channels are required to be exact tube inverses,
     \[
     W_{\bar e}=\frac{W_e}{|a_e|},
     \]
   
   is feasible.

Condition 3 is a rational linear program because all absolute values apply only to known rational slopes.

### Proof

If frames exist, every directed path telescopes:

\[
f_P=A_v\circ A_u^{-1}.
\]

For a closed walk this is the identity, proving flatness. Formula (5) gives the relay coupling (6), proving necessity of the width rows.

Conversely, choose a root in every augmented weak component. Use vertex \(0\) as the root in anchored components, and set the root potential to the identity in unanchored components. Propagate affine potentials \(P_v\) along a spanning tree, using \(f_e\) or \(f_e^{-1}\) according to traversal direction. Flatness makes \(P_v\) path-independent and gives

\[
f_e=P_v\circ P_u^{-1}
\]

for every edge. Choosing \(A_v=P_v\) and any feasible \(W\) yields a realization. A nonempty rational polyhedron always contains a rational point, so real and rational width feasibility coincide here.

For a complete directed graph, flatness can equivalently be checked from one root \(r\):

\[
f_{ij}=f_{rj}\circ f_{ri}^{-1},
\]

or by all inverse two-cycle and triangle identities. For an incomplete graph, underlying undirected fundamental cycles must be checked; directed cycles alone are not enough.

## 4. Explicit inverse and gauge group

The inverses are

\[
A_v^{-1}(x)=\frac{x-S_v}{R_v},
\qquad
f_e^{-1}(x)=\frac{x-b_e}{a_e}. \tag{11}
\]

As an error relation, the inverse tube is

\[
f_e^{-1}(y)+
\left[-\frac{W_e}{|a_e|},\frac{W_e}{|a_e|}\right]. \tag{12}
\]

Write a normalized potential as

\[
P_v(t)=p_vt+q_v.
\]

In an unanchored component \(c\), every realization is

\[
A_v=P_v\circ B_c,\qquad
B_c(t)=\alpha_ct+\beta_c,\quad \alpha_c\ne0,
\]

so

\[
R_v=p_v\alpha_c,\qquad
S_v=p_v\beta_c+q_v. \tag{13}
\]

Equivalently, the right gauge action \(A_v\mapsto A_v\circ C_c\), with
\(C_c(t)=\gamma_ct+\delta_c\), is

\[
R_v\mapsto R_v\gamma_c,\qquad
S_v\mapsto S_v+R_v\delta_c,\qquad
W_e\mapsto W_e. \tag{14}
\]

For full calibrations, the residual gauge group is

\[
\mathcal G=
\prod_{c\text{ unanchored}}
\operatorname{Aff}_1(\mathbb Q)
=
\prod_{c\text{ unanchored}}
\bigl(\mathbb Q^\times\ltimes\mathbb Q\bigr). \tag{15}
\]

An anchored component has trivial gauge. For orientation-preserving frames, replace \(\mathbb Q^\times\) by \(\mathbb Q_{>0}\). Partial calibrations require substituting (13) into their constraints and computing the resulting stabilizer; the simple anchored/unanchored statement assumes full \(A_v=C_v\) calibrations.

## 5. Finite exact algorithm and certificates

1. Validate all slopes. A zero slope is a local invalid-map certificate.
2. Add virtual calibration and path-comparison edges.
3. Traverse a spanning forest and compute exact rational potentials \(P_v\).
4. For each non-tree edge \(e:u\to v\), compare its label with
   \[
   P_v\circ P_u^{-1}.
   \]
   A mismatch returns the corresponding simple fundamental cycle together with its exact nonidentity holonomy \((\alpha_C,\beta_C)\).
5. Form the rational width LP and solve it exactly.
6. If feasible, return \(P_v\), a rational feasible \(W\), the inverse formulas (11)–(12), and the gauge group (15).
7. If infeasible, convert all rows to
   \[
   CW\le d.
   \]
   A rational Farkas certificate is
   \[
   \lambda\ge0,\qquad
   \lambda^TC=0,\qquad
   \lambda^Td<0. \tag{16}
   \]
   Summing the rows with multipliers \(\lambda\) gives the checkable contradiction \(0\le\lambda^Td<0\).

A returned simple nonidentity cycle is inclusion-minimal as an edge constraint set: every proper edge subset is a forest and is realizable. If “minimal” means globally shortest, enumerate simple cycles in increasing edge count; this is finite but potentially exponential.

For relay constraints, repeatedly delete a row whenever the remaining system is still infeasible to obtain an inclusion-minimal infeasible subsystem. Enumerating row subsets in increasing cardinality gives a minimum-cardinality certificate.

## 6. Exact rational examples

### A. Complete directed graph

Let

\[
A_1(t)=t,\qquad
A_2(t)=2t+1,\qquad
A_3(t)=3t-1.
\]

On the complete directed graph on three vertices,

\[
\begin{aligned}
f_{12}(x)&=2x+1,
&f_{21}(x)&=\frac{x-1}{2},\\
f_{13}(x)&=3x-1,
&f_{31}(x)&=\frac{x+1}{3},\\
f_{23}(x)&=\frac32x-\frac52,
&f_{32}(x)&=\frac23x+\frac53.
\end{aligned}
\]

Choose

\[
(W_{12},W_{21},W_{13},W_{31},W_{23},W_{32})
=
\left(
\frac14,\frac18,\frac34,\frac14,\frac13,\frac29
\right).
\]

Opposite channels are exact tube inverses. Also,

\[
f_{23}\circ f_{12}=3x-1=f_{13},
\]

and for the specified relay \(1\to2\to3\),

\[
L_{1\to2\to3}
=
\frac32\cdot\frac14+\frac13
=
\frac{17}{24}
\le\frac34=W_{13}.
\]

Without an absolute calibration, all frame realizations are

\[
\begin{aligned}
A_1(t)&=\alpha t+\beta,\\
A_2(t)&=2\alpha t+2\beta+1,\\
A_3(t)&=3\alpha t+3\beta-1,
\end{aligned}
\qquad \alpha\in\mathbb Q^\times,\ \beta\in\mathbb Q.
\]

Anchoring \(A_1=\mathrm{id}\) fixes \((\alpha,\beta)=(1,0)\). The explicit inverse frames are

\[
A_1^{-1}(x)=x,\qquad
A_2^{-1}(x)=\frac{x-1}{2},\qquad
A_3^{-1}(x)=\frac{x+1}{3}.
\]

Only the displayed relay demand is imposed; graph completeness does not implicitly impose every possible relay inequality.

### B. Incomplete graph with a coherent four-cycle

Take

\[
A_1=t,\quad
A_2=2t+1,\quad
A_3=3t-1,\quad
A_4=\frac12t+2,
\]

but retain only

\[
1\to2,\qquad2\to3,\qquad3\to4,\qquad1\to4.
\]

The maps are

\[
\begin{aligned}
f_{12}(x)&=2x+1,\\
f_{23}(x)&=\frac32x-\frac52,\\
f_{34}(x)&=\frac16x+\frac{13}{6},\\
f_{14}(x)&=\frac12x+2.
\end{aligned}
\]

There is no directed cycle, but the underlying four-cycle is flat because

\[
f_{34}\circ f_{23}\circ f_{12}
=
\frac12x+2=f_{14}.
\]

Equivalently,

\[
f_{14}^{-1}\circ f_{34}\circ f_{23}\circ f_{12}
=\mathrm{id}.
\]

Let

\[
W_{12}=\frac14,\qquad
W_{23}=\frac13,\qquad
W_{34}=\frac15,\qquad
W_{14}=\frac13.
\]

Then

\[
\begin{aligned}
L_{1\to2\to3\to4}
&=
\frac16\left(\frac32\cdot\frac14+\frac13\right)+\frac15\\
&=\frac{229}{720}
\le\frac{240}{720}
=\frac13=W_{14}.
\end{aligned}
\]

A missing center map is nevertheless determined within the connected component:

\[
f_{24}=A_4\circ A_2^{-1}
=\frac14x+\frac74.
\]

A missing width is not determined without additional width constraints.

### C. Minimal inconsistent four-cycle

Replace only \(f_{14}\) by

\[
\widehat f_{14}(x)=\frac12x+\frac52.
\]

Then

\[
\widehat f_{14}^{-1}(x)=2x-5,
\]

and the four-cycle holonomy is

\[
\widehat f_{14}^{-1}
\circ f_{34}\circ f_{23}\circ f_{12}(x)
=x-1\ne x.
\]

The underlying graph is exactly a four-cycle, so every proper edge subset is a forest. This is therefore both an inclusion-minimal and a minimum-length four-edge affine inconsistency certificate. It also proves that checking only directed cycles is insufficient.

### D. Relay-dominance violation

Keep the consistent affine centers of the complete example and prescribe

\[
x=W_{12}=\frac14,\qquad
y=W_{23}=\frac13,\qquad
z=W_{13}=\frac23.
\]

Containment dominance requires

\[
z\ge\frac32x+y,
\]

but

\[
z-\left(\frac32x+y\right)
=
\frac23-\frac{17}{24}
=-\frac1{24}.
\]

After substituting fixed widths, this residual is a one-row certificate. If the fixed values remain as LP rows, the following subsystem is infeasible:

\[
-x\le-\frac14,\qquad
-y\le-\frac13,\qquad
z\le\frac23,\qquad
\frac32x+y-z\le0.
\]

The exact Farkas multipliers

\[
\lambda=\left(\frac32,1,1,1\right)
\]

cancel all variables and give

\[
0\le
-\frac38-\frac13+\frac23
=-\frac1{24},
\]

which is the desired rational relay certificate.

If “dominance” instead means \(W_{13}\le L_{1\to2\to3}\), choose \(W_{13}=3/4\); the violation is then

\[
\frac34-\frac{17}{24}=\frac1{24}.
\]

## 7. Why the input contract is necessary

Without the assumptions above, the requested realization-or-cycle/relay dichotomy is false:

- A zero-slope edge on a tree cannot come from invertible frames, but produces no cycle or relay certificate.
- An isolated vertex with contradictory calibrations \(A_v=x\) and \(A_v=x+1\) has no physical cycle. It becomes a two-edge inconsistency only when calibration-anchor edges are allowed in certificates.
- Variances compose as \(a_2^2W_1+W_2\), while costs may compose additively; neither obeys (5).
- The relay list must be finite, or restricted to finitely enumerable simple paths. If all walks are included, a positive-width cycle may be repeated indefinitely.

Thus, under the stated scalar rational tube model, the exact criterion is:

\[
\boxed{\text{invertible affine data}
\;+\;
\text{identity holonomy on every fundamental cycle}
\;+\;
\text{feasible rational relay polyhedron}.}
\]

### Receipt

- Response ID: resp-029ae40b3de5
- Status: completed
- Duration: 650.9s
- Usage: ResponseUsage(input_tokens=251, input_tokens_details=InputTokensDetails(cached_tokens=0, orchestration_input_cached_tokens=3129, orchestration_input_tokens=32090), output_tokens=18301, output_tokens_details=OutputTokensDetails(reasoning_tokens=14275, orchestration_output_tokens=55208), total_tokens=18552)
