# PO-004 — Extensive Correlation Information and Quantum-Host Defect Bounds

## 004_PROJECTION_OBSTRUCTION Monograph Series (004_extensive_correlation_information)

**Date:** 2026-07-29 · **Version:** v1.0  
**License:** Creative Commons Attribution 4.0 International (CC-BY-4.0)  
**Status:** RELEASED  
**Authority:** `AuthorityEffect::None`  

## Mechanism inventory

| Slot | Value / Description |
| --- | --- |
| **Primitive Differences** | $\delta c = \text{{defect mass}}$ |
| **Carriers / Structure** | Finite Graph 0-Cochain / Hilbert Space |
| **Cochain complex** | $C^0 \to C^1 \to C^2$ |
| **Coboundary maps** | $\delta^0, \delta^1$ |
| **ZeroRel** | Preserved under $L_1$ quotient |
| **Licensed repairs** | None |
| **Quotient / Q1** | Banach Quotient |
| **Residuals** | $\delta c \neq 0$ boundary defect |
| **Witnesses** | Replayable Python / Rust Certifiers |
| **Observers / profiles** | Operational Observer |
| **Anomalons** | None |
| **CompletionLaw** | Finite Cochain Completion |
| **Terminal / route** | Route to Anomalon Estate |
| **AuthorityEffect** | None |

# PO-004 — Extensive Correlation Information and Quantum-Host Defect Bounds

**Author:** Jeremy H. Carroll  
**Date:** July 2026  
**Canonical Version:** `v1.0`  
**Paper Identity:** `PO-004`  
**Legacy File Identity:** `004_extensive_correlation_information.md` (legacy: Paper 004 / Paper 001I)  

**Status:** Downstream quantum-host companion theorem paper.

**Authority:** none. This paper proves a relative-entropy total-correlation lower bound under declared imports. It does not mint authority, derive quantum mechanics, or prove entanglement.

**Abstract:**
Let a finite quantum lattice start in a product state and evolve under a Hamiltonian
whose terms are one- or two-local. For an edge \(e=\{a,b\}\), define the raw
product defect

\[
D_e(t)
 :=
\left\|
\rho_{ab}(t)-\rho_a(t)\otimes\rho_b(t)
\right\|_1
\]

and its initial normal rate
\(\nu_e:=\left\|\frac{d}{dt}|_{t=0}
(\rho_{ab}(t)-\rho_a(t)\otimes\rho_b(t))\right\|_1\).
Writing

\[
g:=\max_{v}\sum_{X\ni v}\|h_X\|_{\mathrm{op}}
\]

for the incident interaction strength of
\(H=\sum_{X:\,1\le |X|\le2}h_X\), we prove directly, with no
Lieb--Robinson truncation,

\[
\boxed{
D_e(t)\ge \nu_e t-24g^2t^2
}
\qquad (t\ge0).
\]

The proof is an exact reduced-state Taylor estimate: local double commutators give a $12g^2t^2$ remainder for the two-site marginal, and differentiating the product of its one-site marginals gives a second $12g^2t^2$ remainder. This local $24g^2$ trace-norm estimate is anchored in Theorem 5.1 of PO-000 (`000_projection_obstruction.md`) via shared theorem packet `004_po000_local_estimate`.
One-local terms and two-local terms incident on only one endpoint are product
tangents at first order; only the term supported on both endpoints can contribute
to \(\nu_e\).

If a fraction \(\eta\) of the edges has \(\nu_e\ge\nu>0\), if
\(|E|\ge aN\), and if the interaction graph has maximum degree \(\Delta\),
then a matching and quantum Pinsker imply, for logarithms to base \(b>1\),

\[
\boxed{
\frac{\operatorname{TC}_b(\rho(t))}{N}
\ge
\frac{a\eta\nu^2}
     {8(2\Delta-1)\ln b}\,t^2
}
\qquad
\left(0\le t\le\frac{\nu}{48g^2}\right).
\]

Here \(\operatorname{TC}_b\) is relative-entropy total correlation. The result
certifies correlation, not entanglement. It is not a global trace-distance
estimate and does not discharge Paper 001's S7. Finite-dimensional Hilbert
spaces, density operators, tensor products, Hamiltonian unitary dynamics,
partial trace, quantum relative entropy, its data-processing inequality, and
quantum Pinsker are imported quantum-information structures. No derivation of
quantum mechanics, the Born rule, interference, contextuality, or physical
authority is claimed.

0. Claim discipline and scope firewall

| Item | Status in this paper |
|---|---|
| Local \(24g^2\) theorem | **[PROVEN, PROSE]** in §3; not mechanized |
| One-local tangent lemma | **[PROVEN, PROSE]** in §2.3; not mechanized |
| Defect-density corollary | **[PROVEN, PROSE]** in §4 |
| Quantum Pinsker | **[STANDARD + Hiai--Ohya--Tsukada 1981; IMPORTED]** |
| Relative-entropy data processing | **[STANDARD; IMPORTED]** |
| Matching and entropy decomposition | **[PROVEN, PROSE]** in §5 |
| Extensive total-correlation theorem | **[PROVEN, CONDITIONAL + declared imports]** in §5.4; not mechanized |
| Authority | **none** |

The word “quantum” describes the imported host in which the theorem is stated.
The finite proof does not construct that host. In particular:

1. \(D_e(t)>0\) means that the two-site state is not the product of its own
   marginals. Separable mixed states may satisfy this, so it is not an
   entanglement certificate.

2. \(\operatorname{TC}_b\) is a global relative-entropy quantity. It is not
   \(\|\rho(t)-\bigotimes_v\rho_v(t)\|_1\), and the theorem does not prove an
   equivalence between that global trace norm and an overlapping edge sum.

3. The product-of-marginals map is nonlinear. It is not asserted to be a fixed,
   one-copy physical CPTP channel.

4. No result here derives Hilbert space, density operators, the trace norm,
   unitary evolution, the Born rule, phase, interference, entanglement,
   contextuality, or quantum mechanics.

5. A theorem or diagnostic is evidence, not authority. This paper mints no
   authority and supplies no detector-adequacy or terminalization packet.

1. Finite local setting and three normalizations

Let \(G=(V,E)\) be a finite simple interaction graph, with
\(N:=|V|\). Each vertex \(v\) carries a finite-dimensional Hilbert space
\(\mathcal H_v\). Let

\[
H=\sum_{\substack{X\subseteq V\\1\le |X|\le2}} h_X,
\qquad
h_X=h_X^\dagger,
\]

where \(h_X\) acts trivially outside \(X\). Multiple summands with the same
support may be combined; all estimates below also hold before combination.
Define the local incident-strength norm

\[
\boxed{
g:=\max_{v\in V}\sum_{X\ni v}\|h_X\|_{\mathrm{op}}.
}
\]

This is the load-bearing size parameter. No estimate below replaces the sum by
the largest individual coupling.

Let the initial state be the product

\[
\rho(0)=\bigotimes_{v\in V}\rho_v,
\]

and let

\[
\rho(t)=e^{-itH}\rho(0)e^{itH}.
\]

For \(Y\subseteq V\), write
\(\rho_Y(t):=\operatorname{Tr}_{V\setminus Y}\rho(t)\) and
\(\alpha_Y:=\dot\rho_Y(0)\). For an edge \(e=\{a,b\}\), set

\[
\Delta_e(t)
:=
\rho_{ab}(t)-\rho_a(t)\otimes\rho_b(t).
\]

Because the initial state is a product, \(\Delta_e(0)=0\). We keep three
quantities distinct:

\[
\boxed{
\begin{aligned}
D_e(t)&:=\|\Delta_e(t)\|_1,
&&\text{raw Schatten-1 defect},\\[2mm]
T_e(t)&:=\frac12D_e(t),
&&\text{trace distance},\\[2mm]
\widehat D_e(t)&:=\frac{D_e(t)}{d^2},
&&\text{optional Paper-001 normalization when }
\dim\mathcal H_v=d.
\end{aligned}
}
\]

Only \(T_e\) is the standard trace-distance normalization. The factor
\(d^{-2}\) in \(\widehat D_e\) is optional corpus bookkeeping; it is not a
second definition of trace distance.

The product derivative and its raw normal rate are

\[
\mathcal N_e
:=

## \dot\Delta_e(0)

\alpha_{ab}
-\alpha_a\otimes\rho_b
-\rho_a\otimes\alpha_b,
\qquad
\boxed{\nu_e:=\|\mathcal N_e\|_1.}
\]

Thus \(\nu_e\) is the slope in the raw normalization. The slopes in the other
normalizations are \(\nu_e/2\) and \(\nu_e/d^2\), respectively.

2. Local estimates and tangent isolation

### 2.1 Local commutator bounds

**Lemma 2.1 (uniform first- and second-order reduced-state bounds).**
**[PROVEN, PROSE]** Let \(Y\subseteq V\) have \(k:=|Y|\in\{1,2\}\).
For every \(t\ge0\),

\[
\|\rho_Y(t)-\rho_Y(0)\|_1\le 2kg\,t,
\qquad
\|\alpha_Y\|_1\le2kg,
\]

and

\[
\boxed{
\|\rho_Y(t)-\rho_Y(0)-t\alpha_Y\|_1
\le
2k(k+1)g^2t^2.
}
\]

In particular, the Taylor remainder is at most \(4g^2t^2\) for one
site and at most \(12g^2t^2\) for two sites.

**Proof.**
Let \(A_Y\) be Hermitian, supported on \(Y\), with
\(\|A_Y\|_{\mathrm{op}}\le1\), and write
\(\tau_t(A)=e^{itH}Ae^{-itH}\). Only terms meeting \(Y\) occur in
\([H,A_Y]\), so

\[
\|[H,A_Y]\|_{\mathrm{op}}
\le
2\|A_Y\|_{\mathrm{op}}
\sum_{X:X\cap Y\ne\varnothing}\|h_X\|_{\mathrm{op}}
\le2kg.
\]

For the double commutator, if \(X\cap Y\ne\varnothing\), then
\([h_X,A_Y]\) is supported in \(X\cup Y\), and
\(|X\cup Y|\le k+1\) because \(|X|\le2\). Therefore

\[
\begin{aligned}
\|[H,[H,A_Y]]\|_{\mathrm{op}}
&\le
4\|A_Y\|_{\mathrm{op}}
\sum_{X:X\cap Y\ne\varnothing}
\|h_X\|_{\mathrm{op}}
\sum_{Z:Z\cap(X\cup Y)\ne\varnothing}
\|h_Z\|_{\mathrm{op}}\\
&\le
4\,kg\,(k+1)g\\
&=
4k(k+1)g^2.
\end{aligned}
\]

The apparent repeated counting only enlarges the upper bound. Heisenberg
evolution preserves operator norm, so the same double-commutator bound controls
the second derivative at every intermediate time. The integral Taylor formula
gives

\[
\left|
\operatorname{Tr}
\left[
\bigl(\rho_Y(t)-\rho_Y(0)-t\alpha_Y\bigr)A_Y
\right]
\right|
\le
\frac{t^2}{2}\,4k(k+1)g^2.
\]

Trace-norm/operator-norm duality for Hermitian matrices yields the stated
second-order estimate. The first-order estimates follow by integrating the
single-commutator bound, and by evaluating it at \(t=0\). \(\square\)

### 2.2 The product-of-marginals derivative

**Lemma 2.2 (quadratic product remainder).**
**[PROVEN, PROSE]** Put
\(P_e(t):=\rho_a(t)\otimes\rho_b(t)\). Then

\[

## \dot P_e(0)

\alpha_a\otimes\rho_b+\rho_a\otimes\alpha_b
\]

and, for every \(t\ge0\),

\[
\boxed{
\|P_e(t)-P_e(0)-t\dot P_e(0)\|_1
\le12g^2t^2.
}
\]

**Proof.**
Define

\[
R_a(t):=\rho_a(t)-\rho_a-t\alpha_a,
\qquad
R_b(t):=\rho_b(t)-\rho_b-t\alpha_b.
\]

An exact algebraic decomposition is

\[
\begin{aligned}
P_e(t)-P_e(0)-t\dot P_e(0)
={}&
R_a(t)\otimes\rho_b(t)\\
&+t\alpha_a\otimes\bigl(\rho_b(t)-\rho_b\bigr)
+\rho_a\otimes R_b(t).
\end{aligned}
\]

By Lemma 2.1,
\(\|R_a(t)\|_1,\|R_b(t)\|_1\le4g^2t^2\),
\(\|\alpha_a\|_1\le2g\), and
\(\|\rho_b(t)-\rho_b\|_1\le2gt\). Density operators have trace norm
one, and the finite-dimensional trace norm is multiplicative on tensor
products. Hence the three displayed terms are bounded by
\(4g^2t^2\), \(4g^2t^2\), and \(4g^2t^2\). \(\square\)

### 2.3 One-local and incident terms are product tangents

For an edge \(e=\{a,b\}\), let

\[
h_e:=\sum_{X=\{a,b\}}h_X,
\qquad
q_e:=-i[h_e,\rho_a\otimes\rho_b].
\]

**Lemma 2.3 (one-/two-local tangent isolation).**
**[PROVEN, PROSE]** Under the product initial state and the
\(|X|\le2\) support hypothesis,

\[
\boxed{

## \mathcal N_e

q_e
-(\operatorname{Tr}_b q_e)\otimes\rho_b
-\rho_a\otimes(\operatorname{Tr}_a q_e).
}
\]

Consequently:

* a one-local term on \(a\) or \(b\) contributes only a product tangent;
* a two-local term meeting exactly one endpoint of \(e\) contributes only a
  product tangent;

* a term disjoint from \(e\) contributes zero to the reduced derivative; and
* only a two-local term supported on both \(a\) and \(b\) can contribute to
  \(\mathcal N_e\).

**Proof.**
It suffices to inspect one Hamiltonian summand.

If \(h_X=h_a\) is one-local on \(a\), its contribution to
\(\alpha_{ab}\) is

\[
-i[h_a,\rho_a]\otimes\rho_b.
\]

Its contribution to
\(\alpha_a\otimes\rho_b+\rho_a\otimes\alpha_b\) is the same, so it
cancels in \(\mathcal N_e\). The case \(X=\{b\}\) is symmetric.

If \(X=\{a,c\}\) with \(c\ne b\), tracing the product state over \(c\)
gives

\[
M_a\otimes\rho_b,
\qquad
M_a:=-i\,\operatorname{Tr}_c
[h_{\{a,c\}},\rho_a\otimes\rho_c].
\]

The operator \(M_a\) is traceless. Hence this is exactly the product tangent
contributed by \(\alpha_a\otimes\rho_b\), and it cancels. The case of a
term incident only on \(b\) is symmetric. A disjoint term vanishes after the
partial trace because the trace of a commutator is zero.

With supports of size at most two, the only remaining case is
\(X=\{a,b\}\). Its contribution is \(q_e\), while the derivative of the
product of marginals subtracts its two partial-trace tangent components. This
is the displayed formula. \(\square\)

**Boundary of the lemma.** A three-body term on \(\{a,b,c\}\) need not reduce
to a product tangent on \(ab\); the two-locality hypothesis is therefore
load-bearing. Lemma 2.3 supplies the one-local case absent from Paper 001's
historical Lemma 5.3 case split, but only as a prose proof in this new artifact.
This file does not edit or silently reclassify Paper 001's separate S10 ledger
entry.

3. Exact local short-time theorem

**Theorem 3.1 (exact local defect bound for one-/two-local Hamiltonians).**
**[PROVEN, PROSE; NOT MECHANIZED]** In the setting of §1, for every edge
\(e\in E\) and every \(t\ge0\),

\[
\boxed{
D_e(t)\ge\nu_e t-24g^2t^2.
}
\]

Equivalently,

\[
\boxed{
T_e(t)\ge\frac{\nu_e}{2}t-12g^2t^2.
}
\]

If every local space has dimension \(d\), the optional normalized defect obeys

\[
\boxed{
\widehat D_e(t)
\ge
\frac{\nu_e}{d^2}t-\frac{24g^2}{d^2}t^2.
}
\]

In particular, if \(g>0\) and \(\nu_e>0\), then

\[
0\le t\le\frac{\nu_e}{48g^2}
\quad\Longrightarrow\quad
D_e(t)\ge\frac{\nu_e}{2}t.
\]

**Proof.**
Lemma 2.1 with \(Y=\{a,b\}\) gives

\[

## \rho_{ab}(t)

\rho_a\otimes\rho_b+t\alpha_{ab}+R_{ab}(t),
\qquad
\|R_{ab}(t)\|_1\le12g^2t^2.
\]

Lemma 2.2 gives

\[

## \rho_a(t)\otimes\rho_b(t)

\rho_a\otimes\rho_b
+t(\alpha_a\otimes\rho_b+\rho_a\otimes\alpha_b)
+R_P(t),
\qquad
\|R_P(t)\|_1\le12g^2t^2.
\]

Subtracting,

\[
\Delta_e(t)=t\mathcal N_e+R_{ab}(t)-R_P(t).
\]

The reverse triangle inequality therefore yields

\[
\begin{aligned}
D_e(t)
&\ge
t\|\mathcal N_e\|_1
-\|R_{ab}(t)\|_1-\|R_P(t)\|_1\\
&\ge
\nu_e t-24g^2t^2.
\end{aligned}
\]

The \(T_e\) and \(\widehat D_e\) statements follow by their definitions.
The final interval is obtained from
\(24g^2t^2\le(\nu_e/2)t\). \(\square\)

**What is removed relative to the earlier route.**
The theorem uses the exact finite-system dynamics and a local
double-commutator estimate. It requires no causal-cone truncation radius, no
Lieb--Robinson error, no lower endpoint \(t_1>0\), no regular-product-stratum
Taylor hypothesis, and no product-retraction Lipschitz transfer. The theorem is
still finite-dimensional and short-time in its nontrivial content.

4. Defect-density corollary

Let

\[
A_\nu:=\{e\in E:\nu_e\ge\nu\}
\]

be the declared active-edge set for some \(\nu>0\). Assume

\[
|A_\nu|\ge\eta|E|,
\qquad
|E|\ge aN
\]

with \(a,\eta>0\), uniformly over the graph family under consideration.
Define the raw edge-sum diagnostic

\[
C_D(t):=\sum_{e\in E}D_e(t).
\]

**Corollary 4.1 (uniform raw defect density).**
**[PROVEN, PROSE]** For every \(t\ge0\),

\[
\boxed{
\frac{C_D(t)}{N}
\ge
a\eta\bigl(\nu t-24g^2t^2\bigr).
}
\]

Consequently,

\[
\boxed{
\frac{C_D(t)}{N}
\ge
\frac{a\eta\nu}{2}\,t
}
\qquad
\left(
0\le t\le\frac{\nu}{48g^2}
\right).
\]

**Proof.**
Set \(q(t):=\nu t-24g^2t^2\). If \(q(t)\ge0\), Theorem 3.1 and
nonnegativity outside the active set give
\[
C_D(t)\ge |A_\nu|q(t)\ge a\eta Nq(t).
\]
If \(q(t)<0\), then
\[
C_D(t)\ge0\ge a\eta Nq(t).
\]
Thus the first displayed bound holds for every \(t\ge0\). On the stated
short-time interval \(q(t)\ge\nu t/2\), which gives the second bound.

The analogous trace-distance edge sum is one half of this bound. Under equal
local dimension \(d\), the optional \(\widehat D\)-sum is \(d^{-2}\) times this
bound. \(\square\)

**S7 fence.**
\(C_D(t)\) is an overlapping edge tally declared by the observer. It is not
the global trace distance

\[
\left\|
\rho(t)-\bigotimes_{v\in V}\rho_v(t)
\right\|_1.
\]

Corollary 4.1 neither upper- nor lower-bounds that global trace distance.
Paper 001's S7 asks for such a comparison and remains open.

5. From local defects to extensive total correlation

### 5.1 Relative entropy, mutual information, and total correlation

Fix a logarithm base \(b>1\). Let

\[
\mathsf D_b(\rho\|\sigma)
:=
\operatorname{Tr}
\rho(\log_b\rho-\log_b\sigma)
\]

be quantum relative entropy with its standard support convention. Define

\[
I_b(a:b)_\rho
:=
\mathsf D_b
\left(
\rho_{ab}\middle\|\rho_a\otimes\rho_b
\right)
\]

and

\[
\operatorname{TC}_b(\rho)
:=
\mathsf D_b
\left(
\rho\middle\|\bigotimes_{v\in V}\rho_v
\right).
\]

These are imported quantum-information quantities; they are not constructed
from the finite obstruction axioms.

**Imported quantum Pinsker inequality.**
**[STANDARD + Hiai--Ohya--Tsukada 1981; IMPORTED]** For finite-dimensional
states,

\[
\mathsf D_b(\rho\|\sigma)
\ge
\frac{1}{2\ln b}\|\rho-\sigma\|_1^2.
\]

Therefore

\[
\boxed{
I_b(a:b)_{\rho(t)}
\ge
\frac{D_e(t)^2}{2\ln b}.
}
\]

The factor \(1/\ln b\) is essential: the coefficient \(1/2\) is the
natural-logarithm normalization.

### 5.2 A matching of active edges

**Lemma 5.1 (bounded-degree matching).**
**[PROVEN, PROSE]** If \(G\) has maximum degree \(\Delta\ge1\), every
edge set \(A\subseteq E\) contains a matching \(M\subseteq A\) satisfying

\[
\boxed{
|M|\ge\frac{|A|}{2\Delta-1}.
}
\]

**Proof.**
Greedily choose an edge and delete it together with all remaining edges incident
on either endpoint. Each choice deletes at most
\(\Delta+\Delta-1=2\Delta-1\) edges, including the chosen edge. Continue
until none remain. \(\square\)

### 5.3 Exact decomposition on a matching

**Lemma 5.2 (matched-block total-correlation decomposition).**
**[PROVEN, PROSE + STANDARD DATA PROCESSING IMPORT]** Let \(M\) be a
matching, and let \(U\) be the union of its vertices. Then

\[
\operatorname{TC}_b(\rho)
\ge
\operatorname{TC}_b(\rho_U)
\]

and

\[
\boxed{

## \operatorname{TC}_b(\rho_U)

\mathsf D_b
\left(
\rho_U\middle\|\bigotimes_{e\in M}\rho_e
\right)
+
\sum_{e=\{a,b\}\in M}I_b(a:b)_\rho.
}
\]

Consequently,

\[
\operatorname{TC}_b(\rho)
\ge
\sum_{e\in M}I_b(a:b)_\rho.
\]

**Proof.**
Apply the standard data-processing inequality for quantum relative entropy to
the partial trace from \(V\) to \(U\):

\[
\mathsf D_b
\left(
\rho\middle\|\bigotimes_{v\in V}\rho_v
\right)
\ge
\mathsf D_b
\left(
\rho_U\middle\|\bigotimes_{u\in U}\rho_u
\right).
\]

For the equality, expand the logarithms. Because the edge blocks are disjoint,

\[

## \log\left(\bigotimes_{e\in M}\rho_e\right)

\sum_{e\in M}\log\rho_e
\]

with the identities on the other blocks understood. Taking expectations in
\(\rho_U\) reduces each block term to its marginal \(\rho_e\). Hence

\[
\begin{aligned}
&
\mathsf D_b
\left(
\rho_U\middle\|\bigotimes_{u\in U}\rho_u

## \right)

\mathsf D_b
\left(
\rho_U\middle\|\bigotimes_{e\in M}\rho_e
\right)\\

## &\qquad

\sum_{e=\{a,b\}\in M}
\mathsf D_b
\left(
\rho_e\middle\|\rho_a\otimes\rho_b
\right).
\end{aligned}
\]

This is the displayed decomposition. The first relative-entropy term on its
right-hand side is nonnegative. Singular states are covered by the standard
support convention, equivalently by restriction to the marginal supports or
an \(\varepsilon I\) regularization followed by a limit. \(\square\)

The nonnegative first term is the total correlation _among the matched edge
blocks_. This term is why the sum of within-edge mutual informations can be
lower-bounded without incorrectly summing overlapping edges.

### 5.4 Extensive total-correlation theorem

**Theorem 5.3 (extensive correlation information).**
**[PROVEN, CONDITIONAL + IMPORTED QUANTUM PINSKER AND DATA PROCESSING;
PROSE, NOT MECHANIZED]**
Assume:

1. \(H\) is one-/two-local and has a uniform \(g<\infty\);
2. the initial state is a product;
3. \(|E|\ge aN\);
4. \(|A_\nu|\ge\eta|E|\) for some \(\nu>0\);
5. the interaction graph has maximum degree \(\Delta\ge1\); and
6. quantum Pinsker and relative-entropy data processing are admitted in the
   declared finite-dimensional quantum host.

Then

\[
\boxed{
\frac{\operatorname{TC}_b(\rho(t))}{N}
\ge
\frac{a\eta\nu^2}
     {8(2\Delta-1)\ln b}\,t^2
}
\qquad
\left(
0\le t\le\frac{\nu}{48g^2}
\right).
\]

**Proof.**
By Lemma 5.1, \(A_\nu\) contains a matching \(M\) with

\[
|M|
\ge
\frac{|A_\nu|}{2\Delta-1}
\ge
\frac{a\eta N}{2\Delta-1}.
\]

On the stated time interval, Theorem 3.1 gives
\(D_e(t)\ge\nu t/2\) for every \(e\in A_\nu\), hence for every
\(e\in M\). Quantum Pinsker gives

\[
I_b(a:b)_{\rho(t)}
\ge
\frac{1}{2\ln b}

## \left(\frac{\nu t}{2}\right)^2

\frac{\nu^2t^2}{8\ln b}.
\]

Lemma 5.2 then yields

\[
\operatorname{TC}_b(\rho(t))
\ge
\sum_{e\in M}I_b(a:b)_{\rho(t)}
\ge
\frac{a\eta N}{2\Delta-1}
\frac{\nu^2t^2}{8\ln b}.
\]

Divide by \(N\). \(\square\)

**Interpretation.**
The theorem upgrades a declared local edge tally to a lower bound on a standard
global _relative-entropy_ correlation quantity. It does so by selecting
disjoint edges before summation. It does not show that the correlations are
entangled, quantum-exclusive, or inaccessible to a classical stochastic
model. Quantum Pinsker has a classical analogue.

6. TFIM specialization and the incident-strength warning

Consider the one-dimensional transverse-field Ising Hamiltonian

\[

## H

-J\sum_{\{x,y\}\in E}Z_xZ_y
-h\sum_{x\in V}X_x.
\]

For the displayed decomposition,

\[

## \sum_{X\ni v}\|h_X\|_{\mathrm{op}}

\deg(v)|J|+|h|.
\]

Therefore, on a chain or cycle,

\[
\boxed{
g\le2|J|+|h|.
}
\]

On a general graph the correct bound is
\(g\le\Delta|J|+|h|\). The one-dimensional number
\(2|J|+|h|\) must not be advertised for arbitrary degree, and \(g\) must
not be replaced by \(\max\{|J|,|h|\}\) or by \(|J|\).

For the initial state \(|+\rangle^{\otimes N}\), the field term is tangent
(indeed its first commutator with each \(|+\rangle\langle+|\) vanishes), and
the bond computation from Paper 001 gives

\[
\nu_e=2|J|
\]

for every Ising bond. The field still enters the generic remainder through
\(g\), even though it does not enter this first-order normal rate. Thus the
theorem's conservative uniform interval is

\[
0\le t
\le

## \frac{2|J|}{48(2|J|+|h|)^2}

\frac{|J|}{24(2|J|+|h|)^2}
\]

for the one-dimensional bound. A sharper model-specific second-order analysis
may improve this interval; it is not supplied here.

Lemma 2.3 includes the one-local transverse field within this paper's proved
hypotheses. That is a prose-level closure of the missing case for Paper 001I,
not a claim that Paper 001's separate ledger or mechanization status has already
been updated.

7. Exact corpus boundaries

The nearby artifacts are used as boundaries, not as a license to inherit their
strongest language.

| Artifact | Exact boundary used here |
|---|---|
| Paper 001, _Projection Obstruction for Factorized States_ | Supplies the normal-rate motivation and the TFIM bond computation. Its normalized \(\gamma_e=\nu_e/d^2\) is not the raw \(D_e\) slope. Its S7 global-trace-distance comparison remains open. |
| Paper 005, _CPTP-Invariant Obstruction Theory_ | Treats trace distance as a selected local gauge only under explicit operational assumptions; CPTP monotonicity alone does not select it. Its quantum representation is imported, not derived. |
| Paper 007, _An L1 Obstruction Framework for Coboundary Defects_ | Provides conditional finite \(\ell^1\)-aggregation context. Paper 001I does not call \(\Delta_e\) a coboundary, does not use a \(d_1\), and does not inherit Paper 007's conjectural physical schemas. |
| QM_081, _CPTP Monotonicity Does Not Select Trace Distance_ | Fixes the metric-selection firewall. The raw \(D_e\) and standard \(T_e=D_e/2\) are kept separate. |
| QM_070, _Product Non-Factorization as a Bipartite Obstruction_ | Product non-factorization certifies correlation, not entanglement. This is exactly the status of \(D_e>0\). |
| QM_071, _Finite Separability Witness Soundness_ | Entanglement requires a convex product-hull/separability witness in a richer carrier. No such witness is constructed here. |
| QM_082, _Channels as Stochastic Kernels and the CPTP Lift_ | A stochastic population shadow does not determine a full CPTP map. Paper 001I imports Hamiltonian unitary dynamics; it does not derive the quantum lift from classical transport. |
| QM_061, _Interference as the Non-L1 Resource_ | Interference depends on phase data beyond diagonal \(\ell^1\) weights, and its phase carrier is imported there. Correlation production here does not prove interference. |
| QM_120, _Mermin--Peres Contextuality as PrimitiveDifference/Cochain Obstruction_ | Packages a known contextuality witness as a finite mechanized obstruction. Paper 001I proves no contextuality theorem and derives no quantum mechanics. |

### Nonclaim summary

This paper proves a local trace-norm correlation rate and an extensive
relative-entropy correlation corollary _inside a declared quantum host_. It
does not prove:

* entanglement or an entanglement density;
* interference, contextuality, Bell nonlocality, or quantum advantage;
* a global trace-distance bound or Paper 001 S7;
* a thermodynamic limit or an infinite-time persistence theorem;
* that the product-of-marginals map is a physical channel;
* a selection theorem for trace distance from CPTP monotonicity;
* quantum mechanics, the Born rule, Hilbert space, or unitary dynamics; or
* authority, detector adequacy, terminalization, or a policy license.

8. Falsifiers and extension boundary

The theorem package must be narrowed or reworked if any advertised application
violates a load-bearing hypothesis:

1. A three- or higher-body term can contribute a normal edge derivative and
   invalidates Lemma 2.3's bond isolation.

2. If \(g\) grows with \(N\), the displayed uniform short-time interval can
   collapse with \(N\).

3. If there is no uniform active-edge fraction or no uniform \(\nu>0\), the
   extensive density conclusion does not follow.

4. If maximum degree is unbounded, the matching coefficient
   \(1/(2\Delta-1)\) need not remain positive uniformly.

5. If the imported quantum Pinsker or data-processing hypotheses are removed,
   the trace-norm theorem remains, but Theorem 5.3's relative-entropy conclusion
   does not follow from this paper.

6. Positive \(D_e\), \(I_b(a:b)\), or \(\operatorname{TC}_b\) can occur for
   separable states; any entanglement reading is false without a separate
   separability witness.

Natural next steps are a mechanization of the finite local commutator proof, a
model-specific sharpening of the \(24g^2\) constant, and a separate
entanglement-producing theorem with explicit separability hypotheses. None is
claimed complete here.

9. Mechanization and replay status

No Lean, Rust, Python certificate, or numerical replay is added by this
artifact. Lemmas 2.1--2.3, Theorem 3.1, Corollary 4.1, Lemmas 5.1--5.2, and
Theorem 5.3 have complete prose proofs in this file and are marked
**[PROVEN, PROSE]**, not **[MECHANIZED]**. Quantum Pinsker and
relative-entropy data processing are imported standard results. The companion
claim ledger records this split claim by claim.

References

1. F. Hiai, M. Ohya, and M. Tsukada, “Sufficiency, KMS Condition and Relative
   Entropy in von Neumann Algebras,” _Pacific Journal of Mathematics_ 96
   (1981), 99--109.
   [Publisher PDF](https://msp.org/pjm/1981/96-1/pjm-v96-n1-p08-s.pdf).

2. J. H. Carroll, [“PO-000 v6.0 — Projection Obstruction Anchor: Product Projections and Exact Short-Time Defect Bounds,”](../000_projection_obstruction/000_projection_obstruction.md) (legacy: Paper 000 / Paper 001, v5.7).

3. [Paper 005 — CPTP-Compatible Obstruction Theory: Trace-Norm Geometry and Quantum Dual Witnesses](<../../003_quantum_foundations/qm_080_cptp_trace_norm_geometry_and_quantum_dual_witnesses/qm_080_cptp_trace_norm_geometry_and_quantum_dual_witnesses.md>) (published as _CPTP-Invariant_, Zenodo DOI 10.5281/zenodo.20550459; title corrected for republication).

4. [Paper 007 — An L1 Obstruction Framework for Coboundary Defects](<../../002_finite_obstruction_calculus/004_l1_obstruction_framework/004_l1_obstruction_framework.md>).

5. [QM_081 — CPTP Monotonicity Does Not Select Trace Distance](<../../003_quantum_foundations/qm_081_trace_norm_cptp_transport_audit/qm_081_trace_norm_cptp_transport_audit.md>).

6. [QM_070 — Product Non-Factorization as a Bipartite Obstruction](<../../003_quantum_foundations/qm_070_product_non_factorization_as_a_bipartite_obstruction/qm_070_product_non_factorization_as_a_bipartite_obstruction.md>).

7. [QM_071 — Finite Separability Witness Soundness](<../../003_quantum_foundations/qm_071_entanglement_as_a_separability_obstruction/qm_071_entanglement_as_a_separability_obstruction.md>).

8. [QM_082 — Channels as Stochastic Kernels and the CPTP Lift](<../../003_quantum_foundations/qm_082_channels_as_stochastic_kernels_and_the_cptp_lift/qm_082_channels_as_stochastic_kernels_and_the_cptp_lift.md>).

9. [QM_061 — Interference as the Non-L1 Resource and the Buildability Set S](<../../003_quantum_foundations/qm_061_interference_as_the_non_l1_resource/qm_061_interference_as_the_non_l1_resource.md>).

10. [QM_120 — Mermin--Peres Contextuality as PrimitiveDifference/Cochain Obstruction](<../../003_quantum_foundations/qm_120_mermin_peres_contextuality_cochain_obstruction/qm_120_mermin_peres_contextuality_cochain_obstruction.md>).

<!-- claim-id-body-index:begin -->

Claim-ID body index (packaging)

| ID | Home |
|---|---|
| `I-A1` | sibling `004_extensive_correlation_information_claim_ledger.md` |
| `I-A2` | sibling `004_extensive_correlation_information_claim_ledger.md` |
| `I-A3` | sibling `004_extensive_correlation_information_claim_ledger.md` |
| `I-A4` | sibling `004_extensive_correlation_information_claim_ledger.md` |
| `I-B1` | sibling `004_extensive_correlation_information_claim_ledger.md` |
| `I-B2` | sibling `004_extensive_correlation_information_claim_ledger.md` |
| `I-C1` | sibling `004_extensive_correlation_information_claim_ledger.md` |
| `I-C2` | sibling `004_extensive_correlation_information_claim_ledger.md` |

<!-- claim-id-body-index:end -->