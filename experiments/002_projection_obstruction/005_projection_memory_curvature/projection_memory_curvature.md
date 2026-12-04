# ** Projection-Memory Curvature and Non-Markovian Compression

## 004_PROJECTION_OBSTRUCTION Monograph Series (005_projection_memory_curvature)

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

## PO-005 — The Semigroup-Defect Coefficient of a Nonlinear Retraction

**Subtitle:** Projection-Memory Curvature and Non-Markovian Compression  
**Author:** Jeremy H. Carroll  
**Date:** July 2026  
**Canonical Version:** `v1.0`  
**Paper Identity:** `PO-005`  
**Legacy File Identity:** `005_projection_memory_curvature.md` (legacy: Paper 005 / Paper 001M)  

**Status:** Analytic companion paper. Proved object is the semigroup-defect coefficient $\mathcal{K}_{\Pi,A}(m) = P A n + D^2 \Pi_m(Am, n)$.

**Authority:** none. This paper proves a local Banach-space expansion under declared analytic hypotheses. It neither mints authority nor licenses an inference outside those hypotheses.

> **Analytic Object Primacy:** The proved object is the semigroup-defect coefficient $\mathcal{K}_{\Pi,A}(m)$. Identification of $\mathcal{K}_{\Pi,A}$ with a Mori–Zwanzig memory kernel, curvature tensor, cochain, cocycle, or cohomology class is explicitly refused. "Projection-memory curvature" is an interpretive subtitle.
>
**Scope:** a bounded linear generator, a local $C^3$ retraction, and the short-time failure of the retracted dynamics family to compose. A $C^2$ little-$o$ version is also proved.

**Main result:** if

\[
S_t=\Pi e^{tA}|_M,
\qquad
P=D\Pi_m,
\qquad
n=(I-P)Am,
\]

then the semigroup defect at $m\in M$ has the expansion

\[
S_{t+s}(m)-S_t(S_s(m))
=ts\,\mathcal K_{\Pi,A}(m)+O\!\left(ts(t+s)\right),
\]

where the **semigroup-defect coefficient** is

\[
\boxed{
\mathcal K_{\Pi,A}(m)
=PAn+D^2\Pi_m(Am,n).
}
\]

Moreover $P\mathcal K_{\Pi,A}(m)=\mathcal K_{\Pi,A}(m)$, so the coefficient lies in $T_mM$.

**Terminology fence:** “projection-memory curvature” is an interpretation of this proved coefficient. The theorem proves a local mixed second derivative of a composition defect. It does not prove that this vector is a Mori–Zwanzig memory kernel, a curvature tensor, a cohomology class, or a unique measure of memory.

**Strict nonclaims:** no discovery or priority claim is made; no unbounded-generator extension is claimed; no global or long-time memory law is proved; no converse from \(\mathcal K_{\Pi,A}=0\) to exact closure is asserted; and no quantum mechanics, path integral, complex amplitude, interference law, Born rule, or physical ontology is derived.

Abstract

Let $X$ be a Banach space, let $A\in\mathcal L(X)$, let $T_t=e^{tA}$, and let \(\Pi\) be a local $C^3$ retraction onto a split embedded submanifold $M\subset X$. The retracted family $S_t=\Pi T_t|_M$ need not satisfy the semigroup law. We compute its first nontrivial two-time composition defect. At $m\in M$, put $P=D\Pi_m$, $B=PAm$, and $n=(I-P)Am$. Then, uniformly for sufficiently small $t,s\ge0$,

\[
S_{t+s}(m)-S_t(S_s(m))
=ts\bigl(PAn+D^2\Pi_m(Am,n)\bigr)
+O\!\left(ts(t+s)\right).
\]

The coefficient is tangent: $P\mathcal K_{\Pi,A}=\mathcal K_{\Pi,A}$. If \(\Pi\) is only $C^2$, the same coefficient is obtained with remainder $o(ts)$ in a precise two-parameter sense. A parabola retraction under planar rotation gives $n=(0,-3)$ and \(\mathcal K_{\Pi,A}=(-3,-6)\), so the coefficient is nonzero and tangent. The result develops Paper 001's unused non-semigroup observation, while keeping “projection memory” interpretive. Mori–Zwanzig theory already establishes that eliminated variables can generate memory. Recent work on compression covariance gives an exact Gram-kernel defect for linear orthogonal compressions. Our theorem neither competes for that slogan nor claims priority: its distinct proved object is the state-local coefficient for a nonlinear retraction, including the Hessian term.

1. Purpose and exact claim boundary

Paper 001 defines the retracted dynamics family

\[
S_t=\Pi\circ T_t|_M
\]

and observes that $S_{t+s}$ need not equal $S_tS_s$ [5]. The present note isolates that observation and proves its local second-order coefficient. It does not use the presheaf, edge-diagnostic, Lieb–Robinson, or quantum-lattice layers of Paper 001.

The result has three parts:

1. an explicit coefficient for the two-time semigroup defect;
2. a remainder of order $ts(t+s)$ under $C^3$ regularity, and $o(ts)$ under $C^2$ regularity;
3. a retraction identity proving that the coefficient is tangent to the retained manifold.

The word *memory* is useful only at the level of interpretation: after an intermediate retraction, the second leg no longer has access to the normal component discarded by the first leg. The theorem measures the first local effect of that loss on composition. It does not construct a history space or an exact non-Markovian closure.

### 1.1 Claim types used in this paper

* **[PROVEN, CONDITIONAL]** means proved here from the hypotheses displayed in the statement.
* **[STANDARD; proved for self-containment]** means a standard differential identity is reproved here.
* **[WORKED EXAMPLE]** means an exact finite calculation instantiating the theorem.
* **[INTERPRETIVE]** means a disciplined reading, not a mathematical consequence stronger than the theorem.
* **[SCOPE FENCE]** marks an explicit nonclaim.

The standalone claim ledger is `005_projection_memory_curvature_claim_ledger.md`.

2. Local setup

Let $X$ be a real or complex Banach space and let $U\subset X$ be open. Let $M\subset U$ be a split embedded $C^k$ submanifold, $k\in\{2,3\}$, and let

\[
\Pi:U\longrightarrow M
\]

be a $C^k$ retraction: \(\Pi|_M=\operatorname{id}_M\). Equivalently on its domain, \(\Pi\circ\Pi=\Pi\). Let $A\in\mathcal L(X)$ and $T_t=e^{tA}$. Fix $m\in M$, and shrink the time neighborhood so that every expression below remains in $U$. If $X$ is complex, differentiability of \(\Pi\) is understood over the underlying real Banach space.

For $x\in M$ near $m$, define

\[
S_t(x)=\Pi(e^{tA}x).
\]

The two-time **semigroup defect** is the ambient-space difference

\[
\mathfrak M_{t,s}(m)
:=S_{t+s}(m)-S_t(S_s(m)).
\]

Because $S_0=\operatorname{id}_M$,

\[
\mathfrak M_{t,0}(m)=0,
\qquad
\mathfrak M_{0,s}(m)=0.
\]

At the base point write

\[
P:=D\Pi_m,
\qquad
Q:=D^2\Pi_m,
\qquad
B:=PAm,
\qquad
n:=(I-P)Am.
\]

Thus $Am=B+n$. The vector $B$ is the retained infinitesimal motion, while $n$ is the instantaneous normal leakage relative to the splitting selected by the retraction.

### 2.1 Retraction differential identities

> **[STANDARD; proved for self-containment] Lemma 2.1 (First and second retraction identities).** At $m\in M$,
> \[
> P^2=P
> \]
> and, for all $u,v\in X$,
> \[
> Q(Pu,Pv)+P Q(u,v)=Q(u,v).
> \]
> Equivalently,
> \[
> (I-P)Q(u,v)=Q(Pu,Pv).
> \]
> Moreover \(\operatorname{ran}P=T_mM\) and $P$ acts as the identity on $T_mM$.
>
*Proof.* Differentiate \(\Pi\circ\Pi=\Pi\) once at $m=\Pi(m)$:

\[
D\Pi_m\,D\Pi_m=D\Pi_m,
\]

which is $P^2=P$. Differentiating twice and applying the second-order chain rule gives

\[
D^2\Pi_m(Pu,Pv)+P D^2\Pi_m(u,v)=D^2\Pi_m(u,v).
\]

This is the displayed identity. Since \(\Pi|_M=\operatorname{id}_M\), differentiation along $M$ makes $P$ the identity on $T_mM$. Conversely, $D\Pi_m$ takes values in $T_mM$, so \(\operatorname{ran}P=T_mM\). \(\square\)

In particular $PB=B$ and $Pn=0$.

3. The semigroup-defect coefficient

> **[PROVEN, CONDITIONAL] Theorem 3.1 (Nonlinear-retraction semigroup-defect expansion).** Assume the setup of §2 with $A\in\mathcal L(X)$ and \(\Pi\in C^3\). Then there are \(\varepsilon>0\) and $C<\infty$, depending on a local $C^3$ bound for \(\Pi\), on $A$, and on $m$, such that for all $0\le t,s\le\varepsilon$,
> \[
> \mathfrak M_{t,s}(m)
> =ts\,\mathcal K_{\Pi,A}(m)+R_{t,s}(m),
> \]
> where
> \[
> \boxed{
> \mathcal K_{\Pi,A}(m)
> =PAn+Q(Am,n)
> }
> \]
> and
> \[
> \|R_{t,s}(m)\|
> \le C\,ts(t+s).
> \]
> The coefficient is tangent to the retained manifold:
> \[
> P\mathcal K_{\Pi,A}(m)=\mathcal K_{\Pi,A}(m)
> \in T_mM.
> \]
>
### 3.1 Proof: the two one-time jets

Set $q(u)=S_u(m)=\Pi(e^{uA}m)$. Boundedness of $A$ makes $u\mapsto e^{uA}$ norm-analytic, and the $C^3$ hypothesis makes $q$ of class $C^3$ locally. The chain rule gives

\[
q'(0)=PAm=B
\]

and

\[
q''(0)=P A^2m+Q(Am,Am).
\]

Denote the second derivative by

\[
C_m:=P A^2m+Q(Am,Am).
\]

The induced retained vector field on $M$ is

\[
B(x):=D\Pi_x Ax.
\]

For $v\in T_mM$, its ambient derivative is

\[
DB[m](v)=Q(Am,v)+PAv.
\]

Therefore

\[
DB[m](B)=Q(Am,B)+PAB.
\]

### 3.2 Proof: the mixed derivative

Write

\[
F(t,s):=\mathfrak M_{t,s}(m)
=q(t+s)-S_t(S_s(m)).
\]

For the first term,

\[
\partial_t\partial_s q(t+s)|_{(0,0)}=q''(0)=C_m.
\]

For the composed term, differentiate first in $t$. Since $S_s(m)\in M$,

\[
\partial_t S_t(S_s(m))|_{t=0}=B(S_s(m)).
\]

Differentiating in $s$ at zero yields

\[
\partial_s\partial_t S_t(S_s(m))|_{(0,0)}
=DB[m](B).
\]

Consequently,

\[
\partial_t\partial_sF(0,0)
=C_m-DB[m](B).
\]

Substituting $Am=B+n$ gives

\[
\begin{aligned}
C_m-DB[m](B)
&=P A^2m+Q(Am,Am)-PAB-Q(Am,B)\\
&=PA(Am-B)+Q(Am,Am-B)\\
&=PAn+Q(Am,n).
\end{aligned}
\]

This proves that the mixed derivative is \(\mathcal K_{\Pi,A}(m)\).

### 3.3 Proof: why the remainder contains \(ts\)

The axis identities $F(t,0)=F(0,s)=0$ are load-bearing. By the two-variable fundamental theorem of calculus,

\[
F(t,s)
=\int_0^t\!\int_0^s
\partial_1\partial_2F(u,v)\,dv\,du.
\]

Because \(F\) is $C^3$, its mixed second derivative is locally Lipschitz. After shrinking \(\varepsilon\), there is $L<\infty$ such that

\[
\left\|
\partial_1\partial_2F(u,v)
-\partial_1\partial_2F(0,0)
\right\|
\le L(u+v)
\]

for $0\le u,v\le\varepsilon$. Hence

\[
\begin{aligned}
\|F(t,s)-ts\mathcal K_{\Pi,A}(m)\|
&\le L\int_0^t\!\int_0^s(u+v)\,dv\,du\\
&=\frac L2\,ts(t+s).
\end{aligned}
\]

Taking $C=L/2$ proves the remainder estimate.

### 3.4 Proof: tangency

The term $PAn$ is in \(\operatorname{ran}P\). For the Hessian term, Lemma 2.1 with $u=Am$ and $v=n$ gives

\[
(I-P)Q(Am,n)=Q(PAm,Pn)=Q(B,0)=0.
\]

Thus \(Q(Am,n)\in\operatorname{ran}P\), and therefore

\[
P\mathcal K_{\Pi,A}(m)=\mathcal K_{\Pi,A}(m).
\]

Since \(\operatorname{ran}P=T_mM\), the coefficient is tangent. \(\square\)

### 3.5 Immediate consequences and limits

> **[PROVEN, CONDITIONAL] Corollary 3.2 (Second-order non-closure witness).** If \(\mathcal K_{\Pi,A}(m)\ne0\), then \(S_{t+s}(m)\ne S_t(S_s(m))\) for all sufficiently small positive \(t,s\). In particular, the family cannot satisfy the semigroup law on a neighborhood of zero at \(m\).
>
*Proof.* Divide the expansion by \(ts\). The remainder has norm at most \(C(t+s)\), so the quotient converges uniformly as \(t+s\to0\) to the nonzero vector \(\mathcal K_{\Pi,A}(m)\). \(\square\)

The converse is false as a matter of logic: \(\mathcal K_{\Pi,A}(m)=0\) removes only the mixed quadratic term. A cubic or higher-order semigroup defect may remain. Likewise, \(n\ne0\) does not force \(\mathcal K_{\Pi,A}(m)\ne0\); the two displayed terms can vanish or cancel.

4. The \(C^2\) variant

> **[PROVEN, CONDITIONAL] Theorem 4.1 (\(C^2/o(ts)\) expansion).** Assume the setup of §2 with $A\in\mathcal L(X)$ and \(\Pi\in C^2\). Then
> \[
> \mathfrak M_{t,s}(m)
> =ts\,\mathcal K_{\Pi,A}(m)+ts\,r(t,s),
> \]
> where
> \[
> \lim_{\substack{(t,s)\to(0,0)\\t,s>0}}
> \|r(t,s)\|=0.
> \]
> Equivalently, the remainder is \(o(ts)\) for positive \(t,s\to0\). The coefficient is the same
> \[
> \mathcal K_{\Pi,A}(m)=PAn+D^2\Pi_m(Am,n),
> \]
> and it is tangent.
>
*Proof.* The jet and tangency calculations in §§3.1, 3.2, and 3.4 use only two derivatives of \(\Pi\). The map \(F\) is now $C^2$, so \(\partial_1\partial_2F\) is continuous. Define a local modulus

\[
\omega(\rho)
:=\sup_{0\le u,v\le\rho}
\left\|\partial_1\partial_2F(u,v)-\mathcal K_{\Pi,A}(m)\right\|.
\]

Then \(\omega(\rho)\to0\) as \(\rho\downarrow0\), and the same double-integral identity gives

\[
\|F(t,s)-ts\mathcal K_{\Pi,A}(m)\|
\le ts\,\omega(\max\{t,s\}).
\]

This is the asserted two-parameter little-\(o\) statement. \(\square\)

**Boundary convention.** On either axis the defect and remainder are exactly zero. The notation \(o(ts)\) is interpreted through the displayed quotient only for \(t,s>0\); it does not divide by zero on the axes.

5. Special cases and a finite witness

### 5.1 Linear projection specialization

Let \(\Pi=P\) be a bounded linear projection and $M=PX$. Then $D^2\Pi=0$, $m=Pm$, and

\[
\mathcal K_{P,A}(m)=PA(I-P)Am.
\]

Thus the nonlinear theorem contains the familiar “leave the retained space and return” operator at second order. In a Hilbert space, if $P$ is orthogonal, $H\ge0$ is bounded and self-adjoint, and the full dynamics is \(e^{-tH}\), the operator coefficient becomes

\[
PH(I-P)HP
\]

on \(PH\). This is the short-time operator appearing in the linear orthogonal-compression setting discussed in [4]. No positivity is asserted for a general Banach projection, a general generator, or the nonlinear Hessian-corrected coefficient.

### 5.2 Parabola retraction under rotation

> **[WORKED EXAMPLE] Example 5.1 (Nonzero tangent coefficient).** Let \(X=\mathbb R^2\),
> \[
> M=\{(x,x^2):x\in\mathbb R\},
> \qquad
> \Pi(x,y)=(x,x^2),
> \]
> and let
> \[
> A(x,y)=(y,-x).
> \]
> At \(m=(1,1)\in M\),
> \[
> \mathcal K_{\Pi,A}(m)=(-3,-6)\ne0.
> \]
>
*Calculation.* At \(m=(1,1)\),

\[
P=D\Pi_m=
\begin{pmatrix}
1&0\\
2&0
\end{pmatrix},
\qquad
Am=(1,-1).
\]

Therefore

\[
B=PAm=(1,2),
\qquad
n=Am-B=(0,-3).
\]

Since \(An=(-3,0)\),

\[
PAn=(-3,-6).
\]

The Hessian is

\[
D^2\Pi_m(u,v)=(0,2u_1v_1),
\]

so \(D^2\Pi_m(Am,n)=0\). Hence

\[
\mathcal K_{\Pi,A}(m)=(-3,-6).
\]

The tangent line to $M$ at $m$ is \(\{(a,2a):a\in\mathbb R\}\), and \((-3,-6)\) lies on it, directly checking Theorem 3.1's tangency conclusion.

There is also an exact finite-time check. Put \(r(x)=(x,x^2)\) and \(q_u=\cos u+\sin u\). Then

\[
S_u(m)=r(q_u),
\]

while

\[
S_t(S_s(m))
=r\!\left(q_s\cos t+q_s^2\sin t\right).
\]

Taylor expansion gives

\[
q_{t+s}-\left(q_s\cos t+q_s^2\sin t\right)
=-3ts+O\!\left(ts(t+s)\right),
\]

and the second coordinate differs by

\[
-6ts+O\!\left(ts(t+s)\right).
\]

Thus the exact formulas reproduce \(\mathcal K_{\Pi,A}(m)=(-3,-6)\). \(\square\)

6. Positioning: what is established, and what is distinct

### 6.1 Mori–Zwanzig

Projection-induced memory is established territory. Zwanzig's projection method [1], Mori's transport formalism [2], and optimal-prediction work by Chorin, Hald, and Kupferman [3] show how eliminating unresolved variables can produce memory and fluctuating/noise terms in an exact or effective reduced equation.

This paper therefore makes **no claim to have discovered that projection creates memory**. Its proved result is narrower:

\[
\mathcal K_{\Pi,A}(m)
=\partial_t\partial_s
\left(S_{t+s}(m)-S_t(S_s(m))\right)\big|_{(0,0)},
\]

with the explicit nonlinear-retraction formula and tangent property. No theorem here identifies \(\mathcal K_{\Pi,A}\) with a Mori–Zwanzig convolution kernel. Such an identification would require a declared projection on an observable or state space, an orthogonal-dynamics construction, a choice of resolved variables, and a proof matching the resulting memory operator to this state-local coefficient.

Accordingly:

* **proved name:** semigroup-defect coefficient;
* **interpretive name:** projection-memory curvature;
* **not proved:** equality with a Mori–Zwanzig memory kernel.

### 6.2 Linear compression covariance and tangent kernels

The current arXiv preprint *Compression Covariance and Tangent kernels* [4] studies a different, overlapping regime: \(T_t=e^{-tH}\) for a positive self-adjoint operator on a Hilbert space and an orthogonal projection \(P\). With block off-diagonal maps \(V_t=P^\perp T_tP\), it proves the exact identity

\[
C_{s+t}-C_sC_t=V_s^*V_t
\]

for the compressed family \(C_t=PT_tP|_{PH}\), and studies the resulting positive operator-valued tangent kernels.

The relationship and separation are exact:

| Feature | Linear orthogonal compression [4] | This paper |
|---|---|---|
| Ambient setting | Hilbert space | Banach space |
| Reduction | fixed orthogonal linear \(P\) | state-dependent nonlinear retraction \(\Pi\) |
| Defect result | exact block/Gram identity | local two-time expansion |
| Positivity | positive operator-valued kernel | no positivity claim |
| Second-order term | \(PH(I-P)HP\) for \(e^{-tH}\) | \(PAn+D^2\Pi_m(Am,n)\) |
| New nonlinear ingredient | none | Hessian term \(D^2\Pi_m(Am,n)\) |

The linear specialization in §5.1 meets the short-time coefficient of [4]. The nonlinear theorem does not subsume that paper's exact kernel, Kolmogorov-space, or cocycle results, and this note makes no discovery or priority claim against it.

### 6.3 Interfaces to the local corpus

The following connections are **bounded analogies**, except for the direct reuse of Paper 001's setup:

* **Paper 001 [5]:** supplies the retraction family \(S_t=\Pi T_t|_M\), the retained generator \(D\Pi_mAm\), and the normal-leakage viewpoint. Paper 001M proves the second-order composition coefficient left undeveloped there.
* **Paper 001a [6]:** studies a finite composition-curvature cochain for restriction maps. Both papers measure failure of composition, but \(\mathcal K_{\Pi,A}\) is not Paper 001a's \(K_{c,b,a}\), is not a degree-2 cochain, and is not an \(H^2\) class.
* **Paper 017 [7]:** treats path-diagram noncommutativity under a declared observer. It is an analogy for auditing two routes with common endpoints; none of its observer-gauge conclusions is used here.
* **Paper 020 [8]:** treats local-green/global-red evaluator gluing defects. It motivates checking composition rather than one-step behavior alone, but supplies no analytic lemma used in Theorem 3.1.
* **QM_110, QM_010, and QM_111 [9–11]:** organize finite weighted transport and finite shadow histories with explicit continuum and authority fences. They provide only a bounded analogy for retaining histories when state-only composition fails. They do not turn the present coefficient into an amplitude, a path integral, or a derivation of quantum mechanics.

No local-corpus analogy upgrades the theorem's analytic scope or claim type.

7. Unbounded-generator fence

> **[SCOPE FENCE / OBSTRUCTION] Theorem 3.1 and Theorem 4.1 are bounded-generator theorems.** They do not extend merely by replacing \(A\in\mathcal L(X)\) with the generator of a \(C_0\)-semigroup.
>
For unbounded \(A\), even the displayed coefficient can be ill-typed:

1. \(Am\) requires \(m\in\mathcal D(A)\).
2. \(n=(I-P)Am\) need not lie in \(\mathcal D(A)\), because \(P\) need not preserve the generator domain.
3. \(An\), \(A^2m\), and \(AB\) therefore need not exist.
4. \(S_s(m)=\Pi(T_sm)\) need not remain in \(\mathcal D(A)\), so the second leg need not be differentiable at \(t=0\).
5. The \(O(ts(t+s))\) bound needs uniform control of third mixed derivatives; pointwise membership in \(\mathcal D(A^2)\) is not such a bound.

A valid extension would have to declare an appropriate \(A\)-invariant graph-norm core, prove that \(\Pi\) and the retracted local orbit preserve the required domains, justify \(An\) and all chain-rule terms, and supply the needed second- or third-order estimates. Those conditions are not constructed here. Paper 001's graph-norm caveat [5] is therefore not silently reused as if it proved this stronger expansion.

8. Interpretation and falsifiers

### 8.1 Projection-memory reading

At \(m\), the full velocity splits as

\[
Am=B+n.
\]

The one-step route \(S_{t+s}\) retains the influence of \(n\) until the final retraction. The two-step route \(S_tS_s\) retracts after time \(s\), so the second leg starts without that normal component. To mixed order \(ts\), the discrepancy has two contributions:

\[
\underbrace{PAn}*{\text{normal motion evolves and returns linearly}}
+
\underbrace{D^2\Pi_m(Am,n)}*{\text{nonlinear retraction bends the comparison}}.
\]

This makes “projection-memory curvature” a useful interpretation: the retained state alone fails a local composition test because the discarded direction affects the later retained motion. The interpretation remains subordinate to the theorem. In particular, no stochastic noise, convolution kernel, path measure, or latent-variable model is constructed.

### 8.2 Replayable falsifiers

The theorem application fails if any of the following occurs:

* \(A\) is unbounded and no separate domain theorem is supplied;
* \(\Pi\) is not a retraction on a neighborhood containing both composed paths;
* the claimed Hessian or derivative is evaluated at a point other than the declared \(m\);
* a computation of \(\mathfrak M_{t,s}/(ts)\) does not converge to the displayed \(\mathcal K_{\Pi,A}(m)\);
* tangency fails, i.e. \(P\mathcal K_{\Pi,A}(m)\ne\mathcal K_{\Pi,A}(m)\);
* the phrase “Mori–Zwanzig kernel,” “cohomology class,” or “quantum derivation” is used without an additional adapter theorem.

The parabola/rotation witness in §5.2 is the smallest exact sign-and-tangency regression test.

9. GTOC / GTLA compliance note

**Role:** focused analytic companion to Paper 001. Diagnostic only.

**Imports:** Banach space, bounded linear operator, exponential semigroup, split embedded manifold, \(C^2/C^3\) differential calculus, and a declared retraction. These structures are assumed, not derived.

**Produces:** the local semigroup-defect coefficient, its \(C^3\) remainder bound, its \(C^2\) little-\(o\) form, its tangent property, and one exact finite-dimensional witness.

**Does not produce:** a projection-to-cochain adapter, a memory-kernel representation, an observer norm, an empirical model, a quantum representation, a continuum history measure, a terminalizer, detector adequacy, or authority.

**Mechanization:** none claimed. The proofs are paper-resident prose proofs. A future Lean formalization would need a suitable Fréchet-calculus and local-retraction interface; no such artifact is cited here.

References

1. R. Zwanzig, [“Memory Effects in Irreversible Thermodynamics,”](https://doi.org/10.1103/PhysRev.124.983) *Physical Review* **124** (1961), 983–992.
2. H. Mori, [“Transport, Collective Motion, and Brownian Motion,”](https://doi.org/10.1143/PTP.33.423) *Progress of Theoretical Physics* **33** (1965), 423–455.
3. A. J. Chorin, O. H. Hald, and R. Kupferman, [“Optimal Prediction with Memory,”](https://math.berkeley.edu/~chorin/CHK02.pdf) *Physica D* **166** (2002), 239–257.
4. J. Tian, [“Compression Covariance and Tangent kernels,”](https://arxiv.org/abs/2606.12561) arXiv:2606.12561v1 [math.FA] (submitted June 10, 2026).
5. J. H. Carroll, [“Projection Obstruction for Factorized States: Nonlinear Dynamics, Corrected Observer Diagnostics, and Exact Short-Time Defect Bounds,”](000_projection_obstruction.md) PO-000 v6.0 (legacy: Paper 000 / Paper 001, v5.7).
6. J. H. Carroll, [“From Covering-Edge Descent Complexes to Functorial Presheaves and Coherence Defects,”](<../001_from_covering_edge_descent_complexes_to_functorial_presheaves_and_coherence_defects/001_from_covering_edge_descent_complexes_to_functorial_presheaves_and_coherence_defects.md>) Paper 001a, v0.2.
7. J. H. Carroll, [“Path-Additive Coboundary Defects for Reasoning Trace Validation,”](<../../006_ai_evaluation/003_path_additive_coboundary_defects_for_reasoning_trace_validation/003_path_additive_coboundary_defects_for_reasoning_trace_validation.md>) Paper 017, v3.0.1.
8. J. H. Carroll, [“Local Green, Global Red: Evaluated Path Kernels for Composed Agent Reliability,”](<../../008_engine_runtime/019_lggr_i_evaluated_path_kernels/019_lggr_i_evaluated_path_kernels.md>) Paper 020.
9. J. H. Carroll, [“Finite Weighted Transport Calculus: Quantum Formalisms as Representation Spines,”](<../../003_quantum_foundations/p03_dynamics_schrodinger/qm_110_finite_weighted_transport_calculus/qm_110_finite_weighted_transport_calculus_for_qm.md>) QM_110.
10. J. H. Carroll, [“CODA-A-Feynman-1: Declared Continuum Path-Category Limit from Finite-Shadow Histories,”](<../../003_quantum_foundations/qm_010_gtta_feynman_finite_shadow_histories/qm_010_gtta_feynman_finite_shadow_histories.md>) QM_010.
11. J. H. Carroll, [“Finite Path-Sum as Graded Transport,”](<../../003_quantum_foundations/qm_111_finite_path_sum_as_graded_transport/qm_111_finite_path_sum_as_graded_transport.md>) QM_111.

Changelog

### v0.1.0 — July 2026

* Proved the bounded-generator \(C^3\) semigroup-defect expansion with \(O(ts(t+s))\) remainder.
* Proved the \(C^2/o(ts)\) variant.
* Proved \(P\mathcal K_{\Pi,A}=\mathcal K_{\Pi,A}\).
* Added the parabola/rotation witness.
* Positioned the result against Mori–Zwanzig theory and arXiv:2606.12561 without discovery or priority claims.
* Added explicit unbounded-generator, cohomology, QM, path-integral, and authority fences.

<!-- claim-id-body-index:begin -->

Claim-ID body index (packaging)

| ID | Home |
|---|---|
| `PO-005` | sibling `005_projection_memory_curvature_claim_ledger.md` |

<!-- claim-id-body-index:end -->