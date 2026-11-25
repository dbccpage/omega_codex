# prose bundle for atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves

Part 1. Unique sources: 30.

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/covering_edge_descent.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/covering_edge_descent.md`
- sha256: `ff1bf841bbcc86d6eb9d289db7fb79e302e20d9d236e287203ef01b8823bda25`
- words: 10507
- also_byte_identical:
  - `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/covering_edge_descent_to_functorial_presheaves.md`

```markdown
<!-- markdownlint-disable MD013 MD028 MD031 MD032 MD060 -->

# From Covering-Edge Descent Complexes to Functorial Presheaves and Coherence Defects

*Subtitle:* Strict Functorial Completion, Coboundary-Curvature Duality, and the Finite Obstruction Boundary

*Author:* Jeremy H. Carroll

*Date:* 2026-10-02

*License:* Creative Commons Attribution 4.0 International (CC-BY-4.0)

*Status:* Pre-Print (v2.0)

*Version:* 2.0.0

*Research supplement:* 2026-10-14 (working; not redeposited)

---

> **Vocabulary note.** This paper is written inside the CODA discipline,
> which fixes a checklist of structural roles (what counts as a difference,
> what carries it, what repairs are licensed, what residue survives, and what
> the paper authorises --- here, nothing). That checklist is declared in full
> in [Appendix A](#appendix-a-mechanism-inventory). It is programme vocabulary,
> not standard mathematical usage, and no result below depends on reading it
> first.

## Abstract

Covering-edge descent data on a finite poset assigns restriction maps only to adjacent comparable elements. A strict presheaf extension requires path independence of all saturated-chain composites (**Path A**). Alternatively, declaring maps on every comparable pair gives the composition defect $K_{c,b,a}=r_{b,a}r_{c,b}-r_{c,a}$ (**Path B**). We show $(d_1d_0s)_{c,b,a}=K_{c,b,a}s(c)$, characterize the flat locus, and compute the degree-3 boundary of the section-valued curvature. The operator identity $\delta_2K=0$ holds without flatness, whereas $\delta_2\delta_1T=K\circ T-T\circ K$ can be nonzero; a generic $H^2$ quotient therefore remains unavailable.

The finite computational extensions (**Path C**) include exact rational distance-to-image LP certificates, an additive normal form under path-independent cover data, bounded-curvature routing, and diamond commutator traces. The normal form retains mixed terms on longer triples. A cost-two distinction ledger records a declared charge rather than an independently derived operator norm. Simplicial face-poset examples verify the operator cocycle without identifying it with Regge deficit angles. Bell marginal restrictions remain flat even for a contextual PR box: contextuality is measured separately by failure of a nonnegative normalized global probability extension. An exact rational enclosure is given for the algebraic number $2(\sqrt{2}-1)$. The new observed 2-category, protected linear quotient and weighted path bounds declare their question-preservation premises. Metric hinge holonomy is derived for rational normal rotations, with an explicit observation and winding countermodel. Cyclotomic matrix fixtures certify finite Wilson-loop identities, gauge covariance, and ordered tetrahedral product closure.

The October 14 supplement constructs the all-degree strict-chain operator algebra, its graded Leibniz law, and $D^2f=K\smile f-f\smile K$, with $DK=0$. Vertexwise invertible basis changes conjugate curvature and cannot rectify a non-flat system. A flat extension preserving the covers exists exactly when all saturated path products agree, and is then unique. Exact Rust and independent Python controls implement a bounded rational profile. A supplementary Lean kernel verifies the graded parity-algebra identities under explicit differential-algebra assumptions; the paper's pinned Lean package was not replayed. The historical manifest remains historical evidence. Higher coherence, physical spacetime, and generic non-flat cohomology remain outside these results.

---

## 1. Introduction and Positioning

In the analysis of decentralized, distributed, or factorized approximations on a finite poset $(P,\le)$, local data are compared across covering edges by contractive linear maps:
$$
r_{b,a}:F(b)\to F(a),\qquad (a,b)\in E_{\mathrm{cov}}(P),
$$
where $E_{\mathrm{cov}}(P)=\{(a,b)\in P\times P:a\prec b\}$. This data suffices to define a degree-0 difference operator:
$$
C^0 \xrightarrow{\ d_0\ } C^1,\qquad (d_0s)(a,b)=r_{b,a}s(b)-s(a),
$$
measuring local disagreement across adjacent nodes. However, covering-edge data alone does not define a restriction map $r_{c,a}:F(c)\to F(a)$ for non-covering pairs $a<c$. Without such maps, there is neither a presheaf functor nor a higher coboundary complex.

There are two mathematically honest routes forward:

1. **Path A (Strict Presheaf Completion):** Assume that all saturated chains between comparable pairs yield identical composite restrictions. This assumption completes the covering-edge data into a genuine functor $P^{\mathrm{op}}\to\mathbf{Ban}$.
2. **Path B (Curvature Cochain):** Declare comparable-pair restrictions directly and measure the defect of chain composition via a typed degree-2 curvature cochain $K$.

The conceptual dividing line is the **Local Green, Global Red (LGGR)** principle: local covering-edge checks may be satisfied everywhere ($d_0s=0$ on covering edges) while higher chain composition remains obstructed ($K\ne0$). Path A eliminates this obstruction by hypothesis; Path B records and prices it as structural data.

**Scope.** The algebraic identities apply to finite posets with linear restriction maps; the Banach-presheaf formulation additionally requires contractivity. Python fixtures use finite rational matrices and do not certify arbitrary Banach norms. No claims are made regarding infinite-dimensional limits, physical spacetime, or quantum gravity.

---

## 2. Path A: Strict Functorial Presheaves

### 2.1 Strict Presheaf Formulation

Let $(P,\le)$ be a finite partially ordered set.

> **[DEFINITION] Definition 2.1 — Functorial Banach Presheaf.** A functorial Banach presheaf on $P$ is a contravariant functor $F:P^{\mathrm{op}}\to\mathbf{Ban}$. It assigns a Banach space $F(a)$ to each element $a\in P$ and a contractive linear map $r_{c,a}:F(c)\to F(a)$ to each comparable pair $a\le c$, satisfying:
> 1. Identity law: $r_{a,a}=\mathrm{id}_{F(a)}$ for all $a\in P$.
> 2. Composition law: $r_{c,a}=r_{b,a}\circ r_{c,b}$ for all $a\le b\le c$ in $P$.

> **[PROVEN, CONDITIONAL] Proposition 2.1a — Strict Completion from Covering Edges.** Let $P$ be a finite poset equipped with Banach fibers $F(a)$ and contractive linear maps $r_{b,a}:F(b)\to F(a)$ on all covering edges $a\prec b$. If for every comparable pair $a\le c$, the composition of restriction maps along every saturated chain from $a$ to $c$ is identical, then there exists a unique functorial Banach presheaf $\widehat F:P^{\mathrm{op}}\to\mathbf{Ban}$ extending the covering-edge data.
>
> *Proof.* For any $a\le c$, choose any saturated chain $a=x_0\prec x_1\prec \cdots \prec x_k=c$. Define $\widehat r_{c,a}=r_{x_1,x_0}\circ r_{x_2,x_1}\circ \cdots \circ r_{x_k,x_{k-1}}$, and set $\widehat r_{a,a}=\mathrm{id}_{F(a)}$. By assumption, $\widehat r_{c,a}$ is independent of the chosen chain, making the assignment well-defined. Contractivity is preserved because finite compositions of contractive maps are contractive. For any triple $a\le b\le c$, concatenating a saturated chain from $a$ to $b$ with one from $b$ to $c$ yields a saturated chain from $a$ to $c$. The composite along this chain equals $\widehat r_{c,a}$ by definition and equals $\widehat r_{b,a}\circ\widehat r_{c,b}$ by associativity. Uniqueness is immediate since covering edges generate all saturated chains. $\square$

The finite algebraic kernel is mechanized in Lean 4 (`StrictCompletion.lean`):
`strict_completion_from_covering_edges`, `strict_completion_unique_from_chain`, `diamond_path_independence_of_common_completion`, `StrictCompletion.chain_law`, and `StrictCompletion.diamond_from_chain_law`.

### 2.2 Diamonds and Scalar Witnesses

For an elementary diamond $a\prec b_1\prec c$ and $a\prec b_2\prec c$, strict functoriality forces path-independence:

> **[PROVEN, CONDITIONAL] Lemma 2.2 — Diamond Path-Independence.** Under Proposition 2.1a,
> $$
> r_{b_1,a}\circ r_{c,b_1} = r_{b_2,a}\circ r_{c,b_2}.
> $$
>
> *Proof.* Both sides equal the unique comparable-pair extension $\widehat r_{c,a}$. $\square$

> **[PROVEN, EXAMPLE] Scalar Diamond Witness.** Let $F(x)=\mathbb{R}$ on a single diamond $a<b<c$. Let $r_{c,b}=\alpha$, $r_{b,a}=\beta$, and $r_{c,a}=\mu$. Then the composition defect on $v\in\mathbb{R}$ evaluates to
> $$
> K_{c,b,a}(v)=\beta(\alpha v)-\mu v = (\beta\alpha-\mu)v.
> $$
> The defect vanishes if and only if $\beta\alpha=\mu$. (Mechanized in Lean 4 as `Paper001a.scalar_diamond_curvature`.)

### 2.3 Categorical Interface Unlock

> **[STANDARD, CONDITIONAL] Proposition 2.3 — Categorical Interface Unlock (1-categorical only).** Under Proposition 2.1a, the system satisfies the axioms of a 1-categorical presheaf, unlocking:
> 1. The category of elements $\int_P F$ (Grothendieck construction).
> 2. Functorial colimits and limits.
> 3. Standard descent diagrams over subposets.
>
> *Scope fence:* This proposition does not assert an $\infty$-categorical enhancement, a model structure, higher homotopy coherence, or physical dynamics.

---

## 3. Path B: Curvature Cochains and Higher Boundaries

Path B declares comparable-pair restrictions directly, making no path-independence assumptions.

### 3.1 Composition Curvature

> **[DEFINITION] Definition 3.1 — Composition Curvature.** For any comparable triple $a\le b\le c$ in $P$, the curvature operator $K_{c,b,a}:F(c)\to F(a)$ is defined by
> $$
> K_{c,b,a} = r_{b,a}\circ r_{c,b} - r_{c,a}.
> $$

If $K_{c,b,a}\ne 0$, the system fails the presheaf composition law on that triple. **[INTERPRETIVE]** We interpret $K$ as a typed coherence defect.

*Scope fence:* $K$ is a degree-2 cochain, not a proven cohomology class in a full $H^2$ theory.

### 3.2 The Differential Identity $d_1 d_0 = K$

Let the cochain spaces over $P$ be:
$$
C^0 = \prod_{x\in P} F(x),\qquad
C^1 = \prod_{a\le b} F(a),\qquad
C^2 = \prod_{a\le b\le c} F(a).
$$
The coboundary operators are defined by:
$$
(d_0 s)(a,b) = r_{b,a}s(b) - s(a),
$$
$$
(d_1 g)(a,b,c) = r_{b,a}(g(b,c)) - g(a,c) + g(a,b).
$$

> **[PROVEN, CONDITIONAL] Theorem 3.2 — Coboundary-Curvature Identity.** For every section $s\in C^0$ and every comparable triple $a\le b\le c$:
> $$
> (d_1(d_0 s))(a,b,c) = K_{c,b,a}(s(c)).
> $$
>
> *Proof.* Direct expansion yields:
> $$
> \begin{aligned}
> (d_1(d_0 s))(a,b,c)
> &= r_{b,a}(r_{c,b}s(c) - s(b)) - (r_{c,a}s(c) - s(a)) + (r_{b,a}s(b) - s(a)) \\
> &= r_{b,a}(r_{c,b}s(c)) - r_{b,a}s(b) - r_{c,a}s(c) + s(a) + r_{b,a}s(b) - s(a) \\
> &= (r_{b,a}\circ r_{c,b} - r_{c,a})(s(c)) \\
> &= K_{c,b,a}(s(c)).
> \end{aligned}
> $$
> All intermediate section values $s(a)$ and $s(b)$ cancel by linearity. $\square$

Mechanized in Lean 4 as `Paper001a.TripleRestriction.d1_d0_eq_curvature`.

> **[PROVEN, CONDITIONAL] Corollary 3.3 — Flat Locus Equivalence.** The following are equivalent:
> 1. $K_{c,b,a}=0$ for all $a\le b\le c$ (the system is flat).
> 2. $d_1(d_0 s)=0$ for all sections $s\in C^0$.
> 3. The restriction system satisfies chain composition on all triples.
>
> *Proof.* (1) $\implies$ (2) is immediate from Theorem 3.2. Conversely, if $d_1(d_0 s)=0$ for all $s$, let $v\in F(c)$ be arbitrary. Choosing a section with $s(c)=v$ implies $K_{c,b,a}(v)=0$, whence $K_{c,b,a}=0$. The equivalence of (1) and (3) is Definition 3.1. $\square$

Mechanized in Lean 4 as `TripleRestriction.flat_iff_chainComposable` and `TripleRestriction.d1_d0_zero_iff_flat`.

### 3.3 Degree-3 Boundary for Curvature ($d_2 K$)

For a quadruple $a\le b\le c\le d$, define the degree-2 coboundary $d_2:C^2\to C^3$ by:
$$
(d_2 h)(a,b,c,d) = r_{b,a}(h(b,c,d)) - h(a,c,d) + h(a,b,d) - h(a,b,c).
$$
Evaluating on the curvature cochain $h(x,y,z)=K_{z,y,x}(s(z))$:

> **[PROVEN, CONDITIONAL] Theorem 3.4 — Finite $d_2K$ Boundary.** For any quadruple $a\le b\le c\le d$ and sections $s(d)\in F(d)$, $s(c)\in F(c)$:
> $$
> (d_2 K(s))(a,b,c,d) = K_{c,b,a}(r_{d,c}s(d)) - K_{c,b,a}(s(c)).
> $$
> Consequently, $d_2 K$ vanishes if:
> 1. The lower triple is flat ($K_{c,b,a}=0$).
> 2. The section is edge-compatible along the top link ($r_{d,c}s(d)=s(c)$).
>
> *Proof.* Expand $d_2$ on the curvature cochain terms:
> $$
> r_{b,a}K_{d,c,b}(s(d)) - K_{d,c,a}(s(d)) + K_{d,b,a}(s(d)) - K_{c,b,a}(s(c)).
> $$
> Substituting definitions:
> $$
> r_{b,a}(r_{c,b}r_{d,c} - r_{d,b})s(d) - (r_{c,a}r_{d,c} - r_{d,a})s(d) + (r_{b,a}r_{d,b} - r_{d,a})s(d) - K_{c,b,a}(s(c)).
> $$
> Regrouping:
> $$
> (r_{b,a}r_{c,b}r_{d,c} - r_{b,a}r_{d,b} - r_{c,a}r_{d,c} + r_{d,a} + r_{b,a}r_{d,b} - r_{d,a})s(d) - K_{c,b,a}(s(c))
> = (r_{b,a}r_{c,b} - r_{c,a})(r_{d,c}s(d)) - K_{c,b,a}(s(c)),
> $$
> which is identically $K_{c,b,a}(r_{d,c}s(d)) - K_{c,b,a}(s(c))$. $\square$

Mechanized in Lean 4 as `QuadRestriction.d2_curvature_eq_lower_curvature_difference`, `QuadRestriction.d2_curvature_zero_of_lower_flat`, and `QuadRestriction.d2_curvature_zero_of_edge_compatible`.

### 3.4 Primitive Difference / LGGR Boundary

Let data packets carry a local payload and a global curvature defect: $p = (x.\mathrm{payload}, x.\mathrm{curvature})$. Consider the primitive difference relation comparing only payloads:
$$
\delta(x, y) = (x.\mathrm{payload}, y.\mathrm{payload}),\qquad \mathrm{ZeroRel}(x,y) \iff x.\mathrm{payload} = y.\mathrm{payload}.
$$

> **[PROVEN, CONDITIONAL] Theorem 3.5 — Payload-Curvature LGGR Boundary.**
> 1. Local payload observations factor through the payload-only quotient: there exists $F$ such that $F([p]) = p.\mathrm{payload}$.
> 2. If two packets have identical payloads but differing curvatures ($k\ne l$), no curvature observation factors through the payload-only quotient.
> 3. If and only if the equivalence relation preserves both payload and curvature does curvature descend to the quotient.

Mechanized in Lean 4 as `Paper001a.payload_classifier_factors`, `Paper001a.curvature_not_factor_through_payload_quotient`, and `Paper001a.payload_green_curvature_red`.

### 3.5 Operator Cocycle and the Curved-Complex Boundary

To test whether $K$ can define an invariant cohomology class rather than only a section-dependent defect, introduce operator-valued cochains $C^p(P, \mathbf{Hom})$:
- $C^1(P, \mathbf{Hom})$ assigns $T_{b,a}: F(b) \to F(a)$ for each comparable pair $a \le b$.
- $C^2(P, \mathbf{Hom})$ assigns $H_{c,b,a}: F(c) \to F(a)$ for each triple $a \le b \le c$.
- $C^3(P, \mathbf{Hom})$ assigns $\Omega_{d,c,b,a}: F(d) \to F(a)$ for each quadruple $a \le b \le c \le d$.

The operator coboundaries are defined by:
$$
\begin{aligned}
(\delta_1 T)_{c,b,a} &= r_{b,a} \circ T_{c,b} - T_{c,a} + T_{b,a} \circ r_{c,b}, \\
(\delta_2 H)_{d,c,b,a} &= r_{b,a} \circ H_{d,c,b} - H_{d,c,a} + H_{d,b,a} - H_{c,b,a} \circ r_{d,c}.
\end{aligned}
$$

> **[PROVEN, CONDITIONAL] Theorem 3.6 — Unconditional Operator Cocycle Identity.**
> For any finite poset $P$, arbitrary fibers $F(x)$, and arbitrary restriction maps $r_{b,a}$, the curvature cochain $K_{c,b,a} = r_{b,a} \circ r_{c,b} - r_{c,a}$ satisfies:
> $$
> (\delta_2 K)(a,b,c,d) = r_{b,a} \circ K_{d,c,b} - K_{d,c,a} + K_{d,b,a} - K_{c,b,a} \circ r_{d,c} \equiv 0
> $$
> identically on every quadruple $a \le b \le c \le d$, with zero hypothesis on section edge-compatibility or lower flatness.
>
> *Proof.* Direct expansion into compositions yields:
> $$
> \begin{aligned}
> (\delta_2 K)(a,b,c,d)
> &= r_{b,a}(r_{c,b}r_{d,c} - r_{d,b}) - (r_{c,a}r_{d,c} - r_{d,a}) + (r_{b,a}r_{d,b} - r_{d,a}) - (r_{b,a}r_{c,b} - r_{c,a})r_{d,c} \\
> &= r_{b,a}r_{c,b}r_{d,c} - r_{b,a}r_{d,b} - r_{c,a}r_{d,c} + r_{d,a} + r_{b,a}r_{d,b} - r_{d,a} - r_{b,a}r_{c,b}r_{d,c} + r_{c,a}r_{d,c} \\
> &= 0. \quad \square
> \end{aligned}
> $$

Mechanized in Lean 4 as `Paper001a.QuadRestrictionOp.delta2_operator_curvature_identically_zero` and verified in Python via `code/cohomology_quotient.py`.

> **[PROVEN, EXAMPLE] Theorem 3.7 — Generic $H^2$ Quotient Obstruction.**
> The maps above do not form a cochain complex on an arbitrary non-flat restriction system. In general,
> $$
> (\delta_2\delta_1T)_{d,c,b,a}
> =K_{c,b,a}\circ T_{d,c}-T_{b,a}\circ K_{d,c,b},
> $$
> which need not vanish. For scalar fibers with $r_{b,a}=2$, $r_{c,b}=3$, $r_{c,a}=0$, $T_{d,c}=1$, and the other relevant $T$ components zero, the residual is $6$. Therefore $\mathrm{im}(\delta_1)$ is not generally contained in $\ker(\delta_2)$, so $\ker(\delta_2)/\mathrm{im}(\delta_1)$ is not a defined generic quotient for Path B.

The Python `OperatorCochainImageDiagnostic` performs exact membership tests in $\mathrm{im}(\delta_1)$ only. On a separately established flat complex, the usual quotient construction may be considered; no generic gauge-equivalence or rectification theorem is claimed here.

---

## 4. Finite Extensions, Model Consequences, and Evidence Boundaries

Sections 4.1–4.11 retain their existing numbers for traceability. They distinguish algebraic identities, conditional constructions, declared model conventions, and finite examples. Passing an example or mutation test is evidence for that fixture; it is not a proof of every surrounding interpretation.

### 4.1 Curved Differential Derivation Identity (Theorem 4.1)

In non-flat restriction systems where $K \ne 0$, the coboundary operators $\delta$ do not form a standard nilquadratic cochain complex ($\delta^2 \ne 0$). We show that the defect is governed by the inner commutator with the curvature cochain.

> **[PROVEN, CONDITIONAL] Theorem 4.1 — Curved Differential Derivation Identity.**
> Let $(P, \le)$ be a finite poset equipped with Banach fibers $F(x)$ and declared comparable-pair restriction maps $r_{b,a}$. On the operator cochain space $C^1(P, \mathbf{Hom})$, the composition $\delta_2 \delta_1$ satisfies:
> $$
> (\delta_2 \delta_1 T)_{d,c,b,a} = [K, T]_{d,c,b,a} = K_{c,b,a} \circ T_{d,c} - T_{b,a} \circ K_{d,c,b}
> $$
> for all quadruples $a \le b \le c \le d$, while the curvature itself satisfies $\delta_2(K) \equiv 0$. The all-degree strict-chain construction below supplies the additional product and differential laws; it does not construct compositor 2-cells.
>
> *Proof.* Expanding $(\delta_2(\delta_1 T))_{d,c,b,a}$ using the definition of $\delta_2$ on $H = \delta_1 T$:
> $$
> (\delta_2 H)_{d,c,b,a} = r_{b,a} \circ (\delta_1 T)_{d,c,b} - (\delta_1 T)_{d,c,a} + (\delta_1 T)_{d,b,a} - (\delta_1 T)_{c,b,a} \circ r_{d,c}.
> $$
> Substituting $(\delta_1 T)_{z,y,x} = r_{y,x} \circ T_{z,y} - T_{z,x} + T_{y,x} \circ r_{z,y}$ and collecting terms with respect to $T$, the cross terms involving $r_{y,x} \circ r_{z,y}$ recombine with the direct terms $r_{z,x}$ to form $K_{z,y,x} = r_{y,x} \circ r_{z,y} - r_{z,x}$. All purely linear terms cancel identically, leaving $K_{c,b,a} \circ T_{d,c} - T_{b,a} \circ K_{d,c,b}$. The cocycle condition $\delta_2(K) = 0$ follows from Theorem 3.6. $\square$

*Computational verification:* Tested in `code/curved_bicomplex.py` and `code/tests/test_curved_bicomplex.py::test_nonflat_diamond_matrix_2x2_fibers`.

**All-degree construction (PO001-ALL-DEGREE-CURVED).** Fix modules $V_x$ over a commutative unital ring and use linear maps, or Banach fibers and bounded linear maps. Declare the strict-chain carrier
$$
C^n=\prod_{x_0<\cdots<x_n}\operatorname{Hom}(V_{x_n},V_{x_0}),\qquad n\ge0.
$$
Here degree zero consists of vertex endomorphisms, distinct from the section-valued $C^0$ in §3.2. Self-restrictions are identities when recovering the full presheaf interface; the executable strict-chain profile has no separate self-edge inputs. Its product, internal-face differential, and connection are
$$
\begin{aligned}
(f\smile g)_{x_0\ldots x_{p+q}}
 &=f_{x_0\ldots x_p}\circ g_{x_p\ldots x_{p+q}},\\
(bf)_{x_0\ldots x_{n+1}}
 &=\sum_{i=1}^{n}(-1)^i f_{x_0\ldots\widehat{x_i}\ldots x_{n+1}},\\
A_{x,y}&=r_{y,x},\qquad
Df=bf+A\smile f-(-1)^n f\smile A,\\
K&=bA+A\smile A.
\end{aligned}
$$
The empty internal sum in degree zero is zero. Only internal deletions occur in $b$, so endpoint types agree; deleting endpoints instead would require extra transports. The unit is the degree-zero family of identity maps. Degrees beyond the maximum strict-chain length minus one are zero spaces.

> **[PROVEN, CONDITIONAL] Theorem 4.1a — All-Degree Curved Operator Algebra.** This is a unital associative graded algebra with
> $$
> b^2=0,\quad b(f\smile g)=bf\smile g+(-1)^p f\smile bg,
> $$
> $$
> D(f\smile g)=Df\smile g+(-1)^p f\smile Dg,\qquad
> D^2f=K\smile f-f\smile K,\qquad DK=0.
> $$
> Thus $(C^\bullet,b)$ is a differential graded algebra; $(C^\bullet,D,K)$ is its curved counterpart. It is generally noncommutative.
>
> *Proof.* Associativity and the unit follow componentwise from composition. For $b^2$, every pair of internal deletions $i<j$ occurs twice, with signs $(-1)^{i+j-1}$ and $(-1)^{i+j}$, and cancels. In $b(f\smile g)$ split deleted vertices at $i\le p$ and $i>p$. The first group is $bf\smile g$, sharing vertex $x_{p+1}$; the second is $(-1)^p f\smile bg$, sharing $x_p$. This establishes the Leibniz law also when one degree is zero. Expanding the graded commutator $[A,f]=A\smile f-(-1)^n f\smile A$ gives its Leibniz law, and hence that of $D$. Apply both laws once more: the terms involving $bf$ cancel and $b^2f=0$, leaving
> $$
> D^2f=(bA)\smile f-f\smile(bA)
>       +(A\smile A)\smile f-f\smile(A\smile A).
> $$
> Finally $bK=(bA)\smile A-A\smile bA$, while
> $A\smile K-K\smile A=A\smile bA-(bA)\smile A$.
> Their sum is $DK=0$. All sums are finite; no norm or convergence assumption is used. On strict triples and quadruples, $D$ recovers $\delta_1$ and $\delta_2$. $\square$

The same interior-deletion formulas can be placed on weak chains, but this is a different cochain carrier. Extending a strict-chain cochain by zero on repeated vertices does not intertwine $b$: on $(x,x,y)$, $bA=-A_{x,y}$ can be nonzero. The implementation and the flatness detector below use strict chains, without a claim about normalized weak-chain subcomplexes.

> **[PROVEN, CONDITIONAL] Corollary 4.1b — Full Operator Detector of Flatness.** For this carrier, $K=0$ if and only if $D^2$ vanishes on every degree-zero operator cochain; equivalently, $D^2=0$ in every degree.
>
> *Proof.* Flatness implies nilpotence by Theorem 4.1a. Conversely, for each strict triple $x<y<z$ take the degree-zero vertex selector $e_z$, identity at $z$ and zero elsewhere. Then $(K\smile e_z-e_z\smile K)_{x,y,z}=K_{x,y,z}$. If every such $D^2e_z$ vanishes, every curvature component vanishes. $\square$

The full operator carrier is essential: testing only the global identity cochain always gives $[K,1]=0$ and does not detect curvature. Over $\mathbb Q$, the graded commutator $[f,g]=f\smile g-(-1)^{pq}g\smile f$ also gives a graded Lie algebra: expanding the six associative triple products establishes graded Jacobi, and the Leibniz law makes $b$ a Lie derivation. The curvature equation is $K=bA+\tfrac12[A,A]$, so flatness is the Maurer–Cartan equation in this declared algebra. This is an algebraic Lie bridge, with no physical symmetry group inferred.

*Evidence scope.* The written theorem applies to the declared all-degree carrier on any finite poset. `code/operator_incidence_dga.py` is an independent rational reference, with `code/tests/test_operator_incidence_dga.py` controls. The reusable Rust owner is `omega_homology::restriction_dga`; its executable profile has at most eight vertices and fiber dimensions at most four, complete component coverage, and exact rational arithmetic. Nonzero $D^2$ controls occur in degrees zero through four on an eight-vertex chain. `lean4/AllDegreeCurvature.lean` retains the earlier assumed-law parity kernel. `lean4/ConcreteIncidence.lean` constructs the recursive signed internal deletion, overlapping cup and covariant derivative over an arbitrary common noncommutative coefficient ring. It constructs strict-poset chain components and establishes their intrinsic positive-degree nilpotence, graded Leibniz and curvature square from those definitions; degree-zero endpoint actions have a separate concrete square theorem. The varying endpoint-Hom construction is now faithfully embedded by `lean4/HeterogeneousIncidence.lean`, including intrinsic strict-poset operations and the vertex selector; graded Jacobi remains a written proof with native controls, outside this Lean replay. The supplementary reproduction profile and printed axiom dependencies are recorded in [the derivation review](docs/derivations_2026_10_14.md).


### 4.1c Faithful heterogeneous endpoint-Hom transport

For modules $V_x$ over a commutative ring, set $E=\prod_xV_x$ and let
$i_x:V_x\to E$ and $p_x:E\to V_x$ be the coordinate injection and projection.
For finite $P$, $E$ is also the finite direct sum. Define
$$
L_{xz}(f)=i_x f p_z\in\operatorname{End}(E).
$$
The identities $p_xi_x=I$ and $p_xi_z=0$ for $x\ne z$ give
$$
p_xL_{xz}(f)i_z=f,\qquad
L_{xy}(f)L_{yz}(g)=L_{xz}(fg).
$$
Thus every corner map is injective, addition is preserved, and internal
face deletion commutes with $L$ because its endpoints are fixed. Each
cup cut has a common pivot, so $L(f\smile g)=Lf\smile Lg$.
Consequently the already constructed common-ring deletion and covariant
identities transfer faithfully to the actual varying Hom fibers.
Strict subchains remain strict; embedding also commutes with zero extension
and restriction. This establishes intrinsic strict-poset $b^2=0$ and
$D^2=[K,-]$ without adding differential laws as assumptions.

Let $e_x=L_{xx}(I)$. These are orthogonal idempotents. On a strict triple
$x<y<z$, the vertex selector supported at $z$ gives
$L_{xz}(K)e_z-0L_{xz}(K)=L_{xz}(K)$, so a vanishing selected component
forces $K=0$ by extraction. Degree-zero endpoint square is supplied by the
concrete kernel; the selector identity is proved in the heterogeneous kernel.

*Scope.* `HeterogeneousIncidence.lean` establishes these injection, composition,
transport, strict-poset square and detector identities for arbitrary modules
with the declared types. The finite Rust corner owner is
`omega_homology::block_embedding`, retaining the original carrier identity.
The six-term graded Jacobi expansion in §4.1 is a written mathematical proof
and an exact native control; it is not a new Lean theorem. Neither the embedding
nor Jacobi declares a physically available Lie action.

### 4.2 Four-Term Operator Comparison and the Higher-Coherence Boundary (Theorem 4.2)

> **[PROVEN, CONDITIONAL] Theorem 4.2 — Four-Term Operator Comparison.** For declared linear restrictions on $a\le b\le c\le d$,
> $$
> r_{b,a}K_{d,c,b}+K_{d,b,a}
> =K_{d,c,a}+K_{c,b,a}r_{d,c}.
> $$
> *Proof.* Substitute $K_{z,y,x}=r_{y,x}r_{z,y}-r_{z,x}$. Both sides reduce, by associativity, to $r_{b,a}r_{c,b}r_{d,c}-r_{d,a}$. This is Theorem 3.6 rearranged. $\square$

All terms are maps $F(d)\to F(a)$. The identity compares two ways of accumulating operator defects. It does not supply categories as fibers, natural transformations as compositor 2-cells, units, or higher coherence. In particular, $K_{c,b,a}:F(c)\to F(a)$ need not be an endomorphism, so an expression $I+K_{c,b,a}$ is generally not typed. The following realization adds a specific target 2-category and admission premises; the four-term identity alone supplies neither.

*Computational verification:* `code/tests/test_cohomology_quotient.py::test_operator_cocycle_identity_linear_chain`.


### 4.2a A typed observed 2-category and normal lax functor

Declare an object $(V,Q)$ with a vector space and a finite family of linear
questions $Q:V\to A_Q$. Put $N_Q=\ker Q$. A 1-cell
$f:(V,Q)\to(W,R)$ is a linear map satisfying $fN_Q\subseteq N_R$.
There is exactly one 2-cell $f\Rightarrow g$ between parallel 1-cells when
$R(g-f)=0$, and no 2-cell otherwise. Its retained label is $\alpha=g-f$.
Vertical composition adds differences; the identity label is zero.
For $\beta:g\Rightarrow g'$ and $\alpha:f\Rightarrow f'$,
$$
\beta*\alpha=g'f'-gf=g\alpha+\beta f+\beta\alpha.
$$
The mixed term is essential. The label is invisible because $\alpha$ has
image in $N_R$, $g'$ preserves that kernel, and $\beta f$ is invisible
at the final object. This establishes horizontal closure; omitting the 1-cell
kernel condition can expose a formerly invisible distinction. Matrix
associativity gives associative 1-composition; addition and uniqueness give
vertical associativity, units, horizontal associativity and interchange.
Hence these objects, arrows and cells form a specified strict, locally thin
2-category. The cells are invertible comparisons of declared answers, with
no inference of physically reversible dynamics or a natural transformation
between unspecified fiber categories.

View $P^{op}$ as a locally discrete 2-category. Give every vertex its declared
$Q_x$, set $r_{xx}=I$, require every $r_{xy}$ to preserve question kernels,
and require $Q_xK_{xyz}=0$ on every strict triple. Then the assignments have
compositors
$$
\phi_{xyz}:r_{xy}r_{yz}\Rightarrow r_{xz},\qquad
\phi_{xyz}=r_{xz}-r_{xy}r_{yz}=-K_{xyz}.
$$
Self-edge unit cells have label zero. On a quadruple, both composites are
parallel and have the same label:
$$
(r_{xz}-r_{xy}r_{yz})r_{zw}+(r_{xw}-r_{xz}r_{zw})
=r_{xy}(r_{yw}-r_{yz}r_{zw})+(r_{xw}-r_{xy}r_{yw})
=r_{xw}-r_{xy}r_{yz}r_{zw}.
$$
Every five-way pentagon commutes because its paths are admitted parallel
cells in a locally thin hom-category. This is a normal lax functor into the
specified target. Since its comparison cells are invertible, it is also a
pseudofunctor into that target.
With full separating questions, a cell exists only for equal operators and
these premises force $K=0$. With zero questions, all parallel maps compare:
that codiscrete envelope loses all protected distinctions. Intermediate
questions can retain nonzero invisible curvature, as the exact controls show.
A rectangular $K$ is a difference label with endpoints, never an untyped
$I+K$. Arbitrary visible curvature is refused.

*Scope.* The construction and complete coherence proof are written above.
`omega_homology::observed_2category` verifies the actual carrier identities,
1-cells and every compositor. `code/observed_transport.py` independently
checks units, interchange, pentagon and refusals.
`TransportIdentities.lean` replays the ring comparison kernels; it does not
formalize the entire typed 2-category. This realizes one observer-sensitive
comparison semantics, not all possible higher-cell extensions or native
Genesis dynamics.

### 4.3 Exact Primal-Dual Distance-to-Image Certification (Theorem 4.3)

Choose bases in the finite operator-cochain spaces and write $D$ for the rational matrix of $\delta_1$. For a rational cochain $Z$ (including $Z=K$), define
$$
D_1(Z)=\min_t\|Z-Dt\|_1,
$$
where the norm is the sum of absolute coordinate entries in these declared bases. This is a distance to a linear image, not a generic $H^2$ class or a theorem about nonlinear gauge transformations.

> **[PROVEN, CONDITIONAL] Theorem 4.3 — Exact Primal-Dual Certification.** The primal and dual programs
> $$
> \min_{t,u}\mathbf{1}^Tu\quad\text{subject to}\quad -u\le Z-Dt\le u,
> $$
> $$
> \max_\lambda\lambda^TZ\quad\text{subject to}\quad D^T\lambda=0,\quad\|\lambda\|_\infty\le1
> $$
> attain the same rational value. An independently checked feasible primal-dual pair with equal objectives certifies this optimum.
>
> *Proof.* The primal is feasible at $t=0,u=|Z|$ and bounded below by zero. The dual is feasible at zero. Finite linear-programming duality gives attainment and equal objectives, and rational data admit rational optimal solutions. Weak duality makes a feasible equal-objective pair a directly checkable certificate. $\square$

*Computational verification:* `code/exact_coda_solver.py` (`ExactCodaL1Solver`) and `code/tests/test_coda_dual_witness.py::test_obstructed_cochain_positive_phi1_zero_gap`. These tests include arbitrary cochains; a positive certificate for one cochain does not assert positivity for every curvature cochain. The certificate establishes the declared finite LP, with no cryptographic authenticity claim.

### 4.4 Conditional Additive Normal Form (Theorem 4.4)

> **[PROVEN, CONDITIONAL] Theorem 4.4 — Cover-Preserving Additive Normal Form.** Suppose $r$ is declared on all comparable pairs of a finite poset, with identity maps on self-pairs, and its covering maps satisfy the path-independence hypothesis of Proposition 2.1a. Let $\widehat r$ be their unique strict completion and set $A_{c,a}=r_{c,a}-\widehat r_{c,a}$. Then $r=\widehat r+A$, $A=0$ on covers and identities, and
> $$
> \begin{aligned}
> K_{c,b,a}={}&\widehat r_{b,a}A_{c,b}+A_{b,a}\widehat r_{c,b}\\
> &+A_{b,a}A_{c,b}-A_{c,a}.
> \end{aligned}
> $$
> If both $a\prec b$ and $b\prec c$ are covering pairs, this reduces to $K_{c,b,a}=-A_{c,a}$.
>
> *Proof.* Proposition 2.1a constructs $\widehat r$ under the stated hypothesis. Expand $(\widehat r_{b,a}+A_{b,a})(\widehat r_{c,b}+A_{c,b})-(\widehat r_{c,a}+A_{c,a})$ and cancel the flat-background terms. The cover-pair specialization sets both inner corrections to zero. $\square$

This is an additive decomposition; no orthogonality or direct-sum structure is asserted. The path-independence hypothesis is necessary for a flat background preserving every cover. On the contractive scalar diamond $a\prec x,y\prec d$, the choices $r_{x,a}=r_{d,x}=1/2$, $r_{y,a}=1/3$, and $r_{d,y}=1/2$ give path products $1/4$ and $1/6$. No such background exists. Selecting a spanning forest cannot repair the omitted path.

On the longer chain $a\prec b\prec c\prec d$ with covers $1/2$, direct maps $r_{c,a}=r_{d,b}=1/3$, and $r_{d,a}=1/10$, the triple $(a,b,d)$ has $K_{d,b,a}=1/15$, whereas $-A_{d,a}=1/40$. The mixed terms are essential.

*Computational verification:* `code/curved_bicomplex.py::decompose_normal_form` refuses noncommuting cover data. The exact positive, refusal, and longer-triple tests are in `code/tests/test_review_boundaries.py`.

**Declared gauge and rectification boundary (PO001-GAUGE-RECTIFICATION).** Use the vertexwise change-of-basis group $G=\prod_x\operatorname{GL}(V_x)$ of linear automorphisms (bounded with bounded inverses for Banach fibers), with declared inverses $h_x=g_x^{-1}$, acting by
$$
r^g_{y,x}=g_xr_{y,x}h_y,\qquad
f^g_{x_0\ldots x_n}=g_{x_0}f_{x_0\ldots x_n}h_{x_n}.
$$
These are algebraic basis changes. General linear transformations need not preserve fixed Banach norms; if contractivity in those norms is required, restrict to admitted isometries or transport the norms. No operational availability or unitary interpretation is assumed.

> **[PROVEN, CONDITIONAL] Theorem 4.4a — Gauge No-Go and Unique Flat Cover Extension.** The declared action preserves the product and intertwines $b$ and $D$:
> $$
> (f\smile u)^g=f^g\smile u^g,\qquad
> (bf)^g=b(f^g),\qquad
> (D_Af)^g=D_{A^g}(f^g),\qquad
> K(r^g)_{x,y,z}=g_xK(r)_{x,y,z}h_z.
> $$
> Consequently a gauge orbit contains a flat representative if and only if the original restriction system is flat. Separately, prescribed cover maps have a cover-preserving flat extension if and only if every saturated-chain product with the same endpoints agrees; this extension is unique, with identities on self-pairs.
>
> *Proof.* In a cup product the adjacent factors $h_{x_p}g_{x_p}$ cancel. Internal deletions leave both endpoints unchanged, so $b$ commutes with the action. These two facts yield the $D$ and $K$ formulas. Multiplying a zero transformed curvature on the left by $h_x$ and on the right by $g_z$ recovers the original component; hence zero curvature is invariant. For the extension criterion, necessity follows by applying functoriality to each saturated chain. For sufficiency, define each comparable-pair map to be its common saturated-chain product and identities to be identity maps. Concatenation of saturated chains establishes composition; generation by covers yields uniqueness, as in Proposition 2.1a. This compares all saturated paths, not only selected diamonds. $\square$

The scalar diamond above is an exact obstruction to cover-preserving flat extension: $1/4\ne1/6$. Conversely, commuting covers can admit $\widehat r$ while the independently declared long-edge maps of $r$ make $K(r)\ne0$. Replacing those long-edge maps by $\widehat r$ removes curvature by changing the restriction system. It is not an invertible gauge transformation of that curved system. The expansion in Theorem 4.4 retains both mixed terms.

Nor does a norm optimum select a canonical representative. For $w=(1,0)$ and repair line $\operatorname{span}(1,1)$,
$$
\|w-t(1,1)\|_1=|1-t|+|t|\ge1,
$$
with equality for every $0\le t\le1$. A distance-to-image certificate therefore supplies neither a unique repair nor gauge rectification. The curved algebra also leaves Theorem 3.7 intact: an ordinary $H^2$ quotient requires $\operatorname{im}\delta_1\subseteq\ker\delta_2$ in the actual chosen complex. Other gauge actions, noninvertible coarse-grainings, and physical rectification mechanisms require their own definitions and are not classified here.

*Evidence scope.* `code/tests/test_gauge_rectification.py` independently checks the declared action, flat extension, path obstruction, mixed terms, malformed inverses, and nonunique norm minimizers. `omega_homology::restriction_dga` checks inverse identities and returns disagreeing paths rather than admitting incomplete cover data. The supplementary Lean kernel shows only that invertible endpoint factors preserve zero; it does not mechanize arbitrary-poset saturated-path enumeration or physical gauge availability.

### 4.5 Prime Triad Descent Soundness and Bounded-Curvature Routing (Theorem 4.5)

Finite operational packet routing across curved posets is governed by the Omega Engine Algorithm Prime Triad:
- **Algorithm Prime -1:** Grounding of primitives and carrier honesty.
- **Algorithm Prime 000:** Local covering-edge declaration order ($a \prec b$).
- **Algorithm Prime 001:** Adapter descent soundness verification.
- **Algorithm Prime 002:** Continue-until-unauthorized control law with curvature budget $\kappa \le \kappa_{\max}$.

> **[PROVEN, CONDITIONAL] Theorem 4.5 — Prime Triad Bounded-Curvature Routing Law.**
> Let a packet $\pi$ traverse a path $\gamma = (x_0 \prec x_1 \prec \cdots \prec x_k)$ in $P$. Under Algorithm Prime 002, the packet is authorized to proceed if and only if:
> 1. Every step is an elementary covering edge (Prime 000).
> 2. The adapter map satisfies descent soundness $\|r_{x_{i}, x_{i-1}} v - v_{i-1}\| \le \epsilon$ (Prime 001).
> 3. The accumulated path curvature does not exceed the declared threshold:
>    $$
>    \kappa(\gamma) = \sum_{i=1}^{k-1} \|K_{x_{i+1}, x_i, x_{i-1}}\|_1 \le \kappa_{\max}.
>    $$
> If $\kappa(\gamma) > \kappa_{\max}$, Prime 002 halts immediately, revokes transmission authority, and logs a hashed tombstone in the cemetery DAG.
>
> *Proof.* Immediate from the operational definition of the Prime 002 state machine. The hash-chain checker detects inconsistencies in its stored receipt fields. It does not authenticate independently supplied measurements or prevent an actor from recomputing hashes. $\square$

*Computational verification:* Implemented in `code/prime_triad_router.py` and tested in `code/tests/test_prime_triad_router.py`.

### 4.6 DDC Operational Commutator on Poset Lattices (Theorem 4.6)

In Discrete Deformation Calculus (DDC), discrete state transitions are encoded using the 8-letter canonical rune alphabet:
$$
\mathcal{A}_{\mathrm{DDC}} = \{E, R, C, I, \Lambda, D, M, T\},
$$
representing Expansion ($E$), Reduction ($R$), Contraction ($C$), Insertion ($I$), Lift ($\Lambda$), Descent ($D$), Mutation ($M$), and Terminal ($T$).

> **[PROVEN, CONDITIONAL] Theorem 4.6 — DDC Operational Commutator Theorem.**
> On an elementary diamond lattice $a \prec b_1, b_2 \prec c$, let $\Lambda_{b_1, a}$ and $D_{a, b_1}$ denote the lift and descent operations along the left branch, and $\Lambda_{b_2, a}, D_{a, b_2}$ along the right branch. The operational commutator:
> $$
> \llbracket \Lambda, D \rrbracket = D_{a, b_1} \circ \Lambda_{c, b_1} - D_{a, b_2} \circ \Lambda_{c, b_2}
> $$
> evaluates identically to the diamond holonomy defect $K_{c, b_1, a} - K_{c, b_2, a}$. The commutator vanishes if and only if the diamond is flat.
>
> *Proof.* Expanding the definitions of lift and descent as restriction and extension maps on poset sections: $D_{a, b} \circ \Lambda_{c, b} = r_{b, a} \circ r_{c, b}$. Subtraction across the two branches gives $(r_{b_1, a} \circ r_{c, b_1} - r_{c, a}) - (r_{b_2, a} \circ r_{c, b_2} - r_{c, a}) = K_{c, b_1, a} - K_{c, b_2, a}$. $\square$

*Computational verification:* Implemented in `code/ddc_poset_trace.py` and tested in `code/tests/test_ddc_and_downmap_mutations.py::test_ddc_diamond_commutator_flat_vs_curved`.

### 4.7 Distinction Collapse and the Declared Cost-Two Ledger (Model Consequence 4.7)

The finite down-map model declares a set of protected distinction records and charges $\mu_1=2$ for each active record whose endpoints receive the same image.

> **[MODEL CONSEQUENCE] Statement 4.7 — Declared Ledger Charge.** If $m$ active protected records collapse under the supplied down-map, its ledger entry has
> $$
> \mathrm{loss\_count}=m,\qquad \mathrm{loss\_cost\_mu1}=2m.
> $$
> *Proof.* The implementation counts these records and assigns their count times the declared cost. $\square$

This convention does not derive $\|K\|_1\ge2m$ for an independent operator curvature. The legacy field `induced_curvature_norm` stores the same declared charge; it is not a second measurement. `verify_antimorphic_curvature_lower_bound` checks a separately supplied value against the charge, so any interpretation as an operator-norm lower bound needs additional hypotheses and evidence. Records with different rationales may describe the same endpoint pair; the charge counts records, not necessarily distinct pairs.

*Computational verification:* `code/symbol_game_downmap.py` and `code/tests/test_ddc_and_downmap_mutations.py::test_symbol_game_downmap_distinction_collapse_and_loss_ledger`.


### 4.7a Flatness does not protect information

> **[PROVEN, EXAMPLE] Proposition 4.7a — Positive Normalized Flat Loss.** Let every fiber of the three-vertex chain be $\mathbb R^3$, and assign every strict comparable pair the map
> $$
> P=\begin{pmatrix}1/2&1/2&0\\1/2&1/2&0\\0&0&1\end{pmatrix}.
> $$
> Then the restriction system is flat, positive, probability-normalization preserving, and contractive in the induced $\ell^1$ norm. Nevertheless, it identifies $x=e_1$ and $y=e_2$, although the protected question $q(v)=v_1$ has $q(x)-q(y)=1$.
>
> *Proof.* Direct multiplication gives $P^2=P$, hence the unique triple has $K=P^2-P=0$. Entries are nonnegative and every column sums to one, so $P$ preserves the probability simplex and $\|P\|_{1\to1}=1$. But $Px=Py=(1/2,1/2,0)^T$, while $q(x)=1$ and $q(y)=0$. Counting this collapsed protected record gives the declared charge $2$, independently of the zero operator norm. $\square$

Consequently, positivity, normalization, contractivity and a positive lost-record charge cannot imply any strictly positive curvature floor. The map fails an obligation to preserve $q$, even though it satisfies composition flatness. This is the WDP protected-question boundary: consistency of operations and sufficiency of retained answers are separate properties. As a supplied quantum example, qubit dephasing also identifies the two $\sigma_x$ eigenstates with $I/2$ and is idempotent, so using it on each edge again gives $K=0$. Its projector Kraus operators certify a completely positive trace-preserving map; this assumes the qubit carrier and does not derive it from histories.

### 4.7b What does give a quantitative curvature bound

> **[PROVEN, CONDITIONAL] Proposition 4.7b — Measured Path Separation.** In declared coordinate bases, let $B=r_{b,a}r_{c,b}$, $R=r_{c,a}$, and $K=B-R$. Suppose an input difference $d$ and output linear question $\ell$ satisfy $Rd=0$ and $|\ell Bd|\ge\eta>0$. Then
> $$
> \|K\|_{1\to1}\ge\frac{\eta}{\|\ell\|_\infty\|d\|_1},\qquad
> \sum_{ij}|K_{ij}|\ge\frac{\eta}{\|\ell\|_\infty\|d\|_\infty}.
> $$
> *Proof.* Since $Rd=0$, $|\ell Kd|=|\ell Bd|\ge\eta$. The triangle inequality bounds this by $\|\ell\|_\infty\|Kd\|_1\le\|\ell\|_\infty\|K\|_{1\to1}\|d\|_1$. Alternatively, expanding the finite sum bounds it by $\|\ell\|_\infty\|d\|_\infty\sum_{ij}|K_{ij}|$. Positive separation makes both denominators positive. Division yields both bounds. The one-coordinate choice $B=[\eta/(LV)]$, $R=[0]$, $d=[V]$, $\ell=[L]$, with $L,V>0$, attains equality. $\square$

This premise compares two actual paths: one destroys the difference, while the other retains a measured answer. It is stronger than loss under a single map. Rescaling $B$ rescales the measured separation and curvature together. Repeating a record does not multiply either norm. An additive entrywise bound $m\eta$ instead requires $m$ distinct coordinates with independently verified $|K_{ij}|\ge\eta$; a charge convention supplies neither coordinate disjointness nor separation.

*Evidence scope.* `omega_functional::loss_curvature` checks the operators, endpoint shapes, direct collapse and positive separation, and computes both norms from all entries. `verify_triangle_separation` constructs $B$ from the two supplied restrictions. Independent controls are `code/loss_curvature.py` and `code/tests/test_loss_curvature.py`. `lean4/FlatLossAndCurvature.lean` formalizes the explicit countermodel; it does not formalize the general norm inequalities. The quantum control is a calculation inside its supplied finite carrier.


### 4.7c Minimal linear reports and lawful transport

Let $Q$ be a finite rational question matrix. The rows of the nonzero RREF
matrix $B$ form a basis of its row space. Select its pivot columns and let
$S$ inject the corresponding coordinate vectors. Then
$$
BS=I,\quad Q=(QS)B,\quad P=I-SB,\quad \operatorname{im}P=\ker B=\ker Q.
$$
Indeed the pivot submatrix of $B$ is $I$; expressing each row of $Q$ in the
row basis yields the decoder identity. The converse inclusion of row spaces
comes from row elimination, giving $Qx=Qy$ iff $Bx=By$. Thus $B$ realizes
$V/\ker Q$, the coarsest quotient preserving these answers, of dimension
$\operatorname{rank}Q$. Any other answer-preserving report must distinguish
different $B$-classes; a linear such report has rank at least that of $Q$.
All-zero questions give a zero-dimensional report, not a division error.

For declared $T:V\to W$ with source and target bases $B_s,B_t$, a report map
$D$ with $DB_s=B_tT$ exists exactly when
$$
B_tTP_s=0.
$$
Necessity follows by multiplying the replay identity by $P_s$.
For sufficiency put $D=B_tTS_s$ and use $I=S_sB_s+P_s$.
It is unique because any competing replay multiplied by $S_s$ equals $D$.
For composable admitted $T,U$, uniqueness gives
$D(UT)=D(U)D(T)$. Original target answers replay as
$Q_tT=(Q_tS_t)D(T)B_s$. By induction this holds for every composition of
admitted maps, so the kernel condition protects the specified future linear
experiments as well as the current report. Equal dimensions or ranks alone
are insufficient: for $Q=(1,0)$, $T=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$
exposes the invisible vector $(0,1)$ and is refused.

This is a precise finite linear instance of WDP operational minimality.
It presupposes the state, scalar and question families. It does not derive
positivity, quantum composition, costs, continuation availability, physical
substance, or all native Genesis histories. A protected probability experiment
may be represented by linear questions only after its probability carrier
and admitted operations are independently specified.
The reusable owner is `omega_functional::protected_linear_quotient`;
Python uses a different row basis and obtains the same equivalence classes.
The split-descent Lean kernels assume a checked section and kernel premise;
RREF construction and minimality are written proofs and executed exact algebra.

### 4.7d The actual composed-path error bound

For endpoint-compatible maps $A_i,B_i:V_i\to V_{i+1}$, acting chronologically
on columns, write $A_{>i}=A_{m-1}\cdots A_{i+1}$ and
$B_{<i}=B_{i-1}\cdots B_0$, with identity empty products. Then
$$
A_{m-1}\cdots A_0-B_{m-1}\cdots B_0
=\sum_{i=0}^{m-1}A_{>i}(A_i-B_i)B_{<i}.
$$
Replace the rightmost differing factor one at a time, or induct on $m$;
neighboring intermediate products cancel. For compatible induced norms,
$$
\|A_{m-1}\cdots A_0-B_{m-1}\cdots B_0\|
\le\sum_i\|A_{>i}\|\,\|A_i-B_i\|\,\|B_{<i}\|.
$$
This follows from the triangle inequality and submultiplicativity and bounds
the final answer discrepancy by the displayed quantity times $\|v\|$.
The Rust owner `omega_functional::path_error` retains both actual paths,
computes each term, replays the residual, and measures the induced $\ell^1$
norms of the prefix and suffix products. A sum of local errors is valid
without weights only under independently established contractivity.
The scalar pair $(A_0,B_0)=(1,0)$ followed by $(100,100)$ has local total
error 1 and endpoint error 100. For all $A_i=2,B_i=1$, the weighted bound
is exactly $2^m-1$, so its coefficients cannot be uniformly decreased.
`TransportIdentities.lean` formalizes the arbitrary finite ring-word expansion;
the norm theorem is written, with exact native and Python controls.
No numerical error certificate grants operational admission or authenticates
a declared price. Full native DDC/history transport remains a separate goal.

### 4.8 Simplicial Face-Poset Operator Cocycle (Theorem 4.8)

> **[PROVEN, CONDITIONAL] Theorem 4.8 — Face-Poset Operator Identity.** Let $\mathcal P(T)$ be the finite face-inclusion poset of a simplicial complex, equipped with declared linear restrictions on comparable faces. Its composition curvature satisfies $\delta_2K=0$ on every four-face chain.
>
> *Proof.* Apply Theorem 3.6 to this finite poset. No metric or rotation-group assumption is needed. $\square$

The module's Regge terminology is a model interpretation. Its rational matrix fixtures need not lie in $\mathrm{SO}(n)$; they contain no metric edge lengths or dihedral angles. A separately specified ordered loop product $W$ has defect $W-I$, which is not automatically the comparable-triple defect $r_{b,a}r_{c,b}-r_{c,a}$. Deriving a Regge deficit-angle formula or a geometric Bianchi identity requires a geometric connection and a proved identification; neither follows from these fixtures.

*Computational verification:* `code/tests/test_regge_face_poset.py::test_regge_bianchi_identity_across_dimensions` verifies this operator identity on the declared face-poset examples.

### 4.9 Bell Contextuality and Global Probability Extension (Theorem 4.9)

In the Abramsky–Brandenburger framework, noncontextuality concerns a global probability model whose marginals reproduce the observed contexts. It is distinct from functoriality of marginalization maps.

> **[PROVEN, CONDITIONAL] Theorem 4.9 — Finite Gluing Criterion.** Let $e$ stack the four normalized Bell–CHSH context distributions, let $M_{\mathrm{glue}}$ map a distribution on the 16 deterministic assignments to those marginals, and let $\Delta_{16}$ denote the nonnegative normalized simplex. Define
> $$
> \Gamma_{\mathrm{context}}(e)=\min_{p\in\Delta_{16}}\|e-M_{\mathrm{glue}}p\|_1.
> $$
> Then $\Gamma_{\mathrm{context}}(e)=0$ if and only if such a global probability extension exists. The marginal restriction system itself is flat, including when $e$ is a contextual PR box.
>
> *Proof.* The simplex is compact, so the continuous objective attains its minimum. Its value is zero exactly when all marginal coordinates agree. Composition of marginalization equals marginalization to the smaller context, independently of $e$, so the operator curvature is zero. $\square$

The exact finite LP gives $\Gamma_{\mathrm{context}}=2$ and CHSH value $S=4$ for the PR box, with zero primal-dual gap. Deterministic local models have distance zero. The stacked four-context $L_1$ normalization is essential: this quantity is not $\|K\|_1$ and is not the distance $D_1$ of §4.3. Tests of the PR/white-noise family at rational parameters do not constitute a certificate for an arbitrary irrational quantum model. The algebraic number in §4.10 is enclosed separately.

*Computational verification:* `code/tests/test_quantum_sheaf_contextuality.py::test_pr_box_maximal_contextuality` and `code/tests/test_review_boundaries.py::test_flat_bell_restrictions_do_not_imply_global_probability_extension`.

### 4.10 Exact Enclosure of an Algebraic Number (Example 4.10)

> **[PROVEN, EXAMPLE] Statement 4.10 — Rational Enclosure.** For the algebraic number $q=2(\sqrt2-1)$,
> $$
> \frac{828}{1000}<q<\frac{829}{1000},\qquad U-L=\frac1{1000}.
> $$
> *Proof.* Both $1+L/2$ and $1+U/2$ are positive, and exact rational squaring gives
> $$
> (1+L/2)^2=\frac{499849}{250000}<2
> <\frac{8003241}{4000000}=(1+U/2)^2.
> $$
> Monotonicity of squaring on positive reals yields the enclosure. $\square$

This establishes an enclosure for this algebraic expression. It does not identify it with a computed operator curvature, execute an irrational-input Bell LP, or provide an algorithm for arbitrary transcendental inputs without an effective representation.

*Computational verification:* `code/tests/test_review_boundaries.py::test_algebraic_contextuality_rational_enclosure` includes a shifted-endpoint negative control.


### 4.10a Metric-bound dihedral and deficit enclosures

Fix a triangle hinge and a distinct cyclic link of $m\in\{3,\ldots,16\}$ vertices. Consecutive link vertices and the hinge specify the incident 4-simplices. Supply exactly one rational squared length for every edge used by these simplices; shared faces therefore inherit the same metric. Each simplex must have a positive-definite Euclidean Gram matrix. These are finite local metric and gluing data, without a global spacetime or a comparison to an arbitrary supplied holonomy word.

Using one hinge vertex as origin, form the $4\times4$ rational Gram matrix
$$
G_{ij}=(s_{0i}+s_{0j}-s_{ij})/2.
$$
Positive leading principal minors certify positive definiteness. Separate the two tangent hinge directions from the two opposite vertices and take the Schur complement. Write its entries as $a,b,c$, with $a,b>0$ and $d=ab-c^2>0$. The interior dihedral angle is
$$
\theta=\begin{cases}
\arctan(\sqrt d/c),&c>0,\\
\pi/2,&c=0,\\
\pi-\arctan(\sqrt d/(-c)),&c<0.
\end{cases}
$$
This follows by orthogonally removing the hinge-tangent components: the remaining normal-plane vectors have dot product $c$, squared norms $a,b$, and unsigned parallelogram area $\sqrt d$. The branch is the interior angle in $(0,\pi)$.

> **[PROVEN, CONDITIONAL] Proposition 4.10a — Certified Finite Geometric Enclosure.** For these effective inputs, the following rational procedures enclose each specified dihedral angle and the deficit $\delta=2\pi-\sum_i\theta_i$. Each accepted result has width at most its positive rational request $\varepsilon$. Unsupported inputs and exhausted arithmetic budgets receive a refusal, not a sign verdict.
>
> *Proof.* For $q\ge0$, choose $b$ with $2^{-b}\le\varepsilon$ and let $k=\lfloor\sqrt{\lfloor q2^{2b}\rfloor}\rfloor$. Then $k^2\le q2^{2b}<(k+1)^2$. Thus $[k/2^b,(k+1)/2^b]$ encloses $\sqrt q$ with the required width; rational square roots may be returned exactly.
>
> For $0\le x\le1/2$, integrate the finite geometric identity for $1/(1+t^2)$ to obtain
> $$
> \arctan x=\sum_{k=0}^{N-1}\frac{(-1)^kx^{2k+1}}{2k+1}
> +(-1)^N\int_0^x\frac{t^{2N}}{1+t^2}\,dt.
> $$
> The integral lies between zero and $x^{2N+1}/(2N+1)\le4^{-N}$. The sum and its signed next-term endpoint therefore enclose the answer. Oddness handles negative inputs. For $1/2<x\le1$, use
> $$\arctan x=\arctan(1/2)+\arctan\frac{x-1/2}{1+x/2},$$
> whose second argument lies in $[0,1/3]$. For $x>1$, use $\arctan x=\pi/2-\arctan(1/x)$.
>
> Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ supplies a rational enclosure of $\pi$. To check the identity, successive tangent-doubling gives $5/12$ and $120/119$; subtracting the angle with tangent $1/239$ yields tangent one. The angle $4\arctan(1/5)-\arctan(1/239)$ lies in $(0,\pi/2)$, so it equals $\pi/4$. The elementary bounds $x-x^3/3\le\arctan x\le x$ establish the required branch. Budget each arctangent width at $\varepsilon/20$ to obtain a $\pi$ interval of width at most $\varepsilon$.
>
> For $c\ne0$, set $t=\varepsilon/4$ and enclose $\sqrt d$ with width at most $|c|t$. Evaluate arctangent at both rational endpoints divided by $|c|$, each with width at most $t$. Monotonicity and $|\arctan u-\arctan v|\le|u-v|$ bound the combined width by $3t$. The obtuse branch adds a $\pi$ interval of width at most $t$. The right-angle branch uses $\pi/2$. Finally, for a star, request each angle and $\pi$ to width $\varepsilon/(m+2)$. Rational interval subtraction gives total width at most $\varepsilon$. $\square$

The implementation profile checks positive denominators and at most 1,024 numerator/denominator bits, permits 1,024 series terms and 2,048 dyadic bits, and refuses an intermediate argument exceeding its profile. For accepted scalar input requests, $\varepsilon\ge2^{-1024}$; all series sub-budgets need fewer than 1,024 terms, and dyadic refinement needs at most 1,024 bits.

A simple geometry class with guaranteed resource termination has integer squared lengths between $1$ and $2^{16}$, positive Gram matrices, and $0<\varepsilon\le1$ with numerator and denominator at most 64 bits. The hinge tangent determinant numerator is a positive integer at most $2^{34}$. Schur entries have a common denominator at most $2^{35}$, absolute value at most $2^{16}$, and nonzero $|c|\ge2^{-35}$. Including the star error budget needs fewer than 110 dyadic bits. The discriminant and arctangent endpoint numerators and denominators consequently stay below 1,024 bits. More general rational metric inputs are evaluated when their intermediates fit the declared profile; validity of a geometry alone is not a promise to bypass resource refusals.

*Independent reference.* `code/certified_geometry.py` uses bisection for square roots and a different positive series:
$$
\arctan x=\frac{x}{1+x^2}\sum_{k\ge0}c_kz^k,\quad
z=\frac{x^2}{1+x^2},\quad c_0=1,\quad c_k=\frac{2k}{2k+1}c_{k-1}.
$$
For $0\le x\le1$, expand the integral $x\int_0^1(1+x^2t^2)^{-1}\,dt$ in powers of $z(1-t^2)$. Integration by parts gives these coefficients, with $0<c_k\le1$; the tail after $N$ terms is at most $xz^N$. The reference obtains $\pi$ from $4\arctan1$, independently of Machin's identity, and uses SymPy determinants and inversion rather than the native Gaussian routine.

### 4.10b A sign verdict needs separation evidence

An interval $[L,U]$ with $L>0$ certifies $\delta\ge L>0$; one with $U<0$ certifies $\delta\le U<0$. These endpoints are verified separation evidence computed from the metric. An interval containing zero returns `ContainsZero` and terminates without a nonvanishing claim. Refinement may be repeated, but no bound ensures zero exclusion on flat inputs. If a separate proof establishes $|\delta|\ge\sigma>0$, any containing interval of width less than $\sigma$ must exclude zero. An unverified caller assertion of separation is insufficient.

Regular 4-simplices give $\cos\theta=1/4$: three- and four-sector stars have positive deficits, while five- and six-sector stars have negative deficits. Four orthogonal sectors have $\theta=\pi/2$ and zero deficit, retained by the interval sign classifier. These are controls within the declared input class. They do not identify geometric $\delta$ with comparable-triple operator $K$, nor prove an unrestricted geometry or quantum theorem.

*Evidence scope.* Reusable scalar enclosures belong to `omega_number_theory::certified_angles`, reusing `omega_kernel::interval` and the existing integer square root. Metric extraction and the source-bound closed-star report belong to `omega_general_relativity::certified_dihedral`, reusing `linear_algebra::regge_exact`. Focused native and independent Python results are recorded in [the current derivation review](docs/loss_incidence_angles_2026_10_14.md). Containment and stopping are written mathematical proofs; no Lean proof of the transcendental estimates is claimed.


### 4.10c Metric hinge transport and its exact observation

A Euclidean metric hinge star from §4.10a supplies its cyclic sectors and
positive normal Gram data $(a_i,b_i,c_i)$. In each hinge-adapted oriented
orthonormal frame the consecutive normal rays have interior angle $\theta_i$,
with
$$
\cos\theta_i=\frac{c_i}{\sqrt{a_ib_i}},\qquad
\sin\theta_i=\frac{\sqrt{a_ib_i-c_i^2}}{\sqrt{a_ib_i}}>0.
$$
Declare face gluing that fixes the identified hinge tangent plane and changes
normal coordinates by $R(-\theta_i)$. This is the oriented unfolding
connection of the piecewise Euclidean star: the metric determines each angle,
while the common hinge identification, cyclic orientation and adapted frames
are additional declared data. The links are
$H_i=\operatorname{diag}(I_2,R(-\theta_i))$. Their chronological loop is
$$
W=H_{m-1}\cdots H_0
=\operatorname{diag}(I_2,R(-\sum_i\theta_i))
=\operatorname{diag}(I_2,R(\delta)),\quad
\delta=2\pi-\sum_i\theta_i.
$$
Rotations add their angles; $2\pi$ periodicity yields the last equality.
Reversing the cyclic path reverses order and inverts each link, giving $W^{-1}$.
At local frame changes $g_i\in SO(4)$ the links become
$H_i'=g_{i+1}H_ig_i^{-1}$, with $g_m=g_0$. Telescoping gives the loop
at a specified common basepoint $b$ as $W_b'=g_bW_bg_b^{-1}$.
Products at different basepoints must be compared by their connecting
transport, not silently multiplied as if their frames agreed.

The exact Rust class accepts precisely stars for which these normal cosines
and sines are rational; it tests rational square roots of their squares,
including the sign of $c_i$, and refuses other algebraic rotations. Its metric
angle intervals remain valid beyond this class. A declared triangle observation
sets its early map to $H_0$, late map to $H_{m-1}\cdots H_1$ and direct map
to $I$ after closed endpoint-frame identification. Only for this explicit
observation does $K=W-I$. It is not an identification for arbitrary posets.

Two countermodels fix the interpretation. Three orthogonal sectors have
$\delta=\pi/2$ and $W\ne I$; an explicit four-vertex operator extension still
satisfies the nonempty quadruple identity $DK=0$. Thus additive Bianchi
alone does not force this ordered metric loop to close. Eight orthogonal
sectors have $\delta=-2\pi$ yet $W=I$. Thus even this metric correspondence
loses the unwrapped deficit unless winding/branch information is retained.
No Lorentzian, global spacetime, arbitrary algebraic rotation or quantum
physical reconstruction is claimed. Metric, oriented connection, basepoint,
observation and operational availability remain separate premises.
The owner is `omega_general_relativity::metric_hinge_transport`; its forged
frame and metric controls independently revalidate public matrix inputs.

### 4.11 Exact Non-Abelian Gauge Holonomies on 4D Simplicial Complexes (Theorem 4.11)

The following finite matrix construction studies non-abelian ordered holonomies. It supplies exact algebraic fixtures; it makes no claim of novelty over all prior discrete gauge formulations or of a physical spacetime reconstruction.

We implement exact discrete non-abelian gauge group representations over the cyclotomic field $\mathbb{Q}(\zeta_8)$, where $\zeta_8 = e^{2\pi i / 8} = \frac{1+i}{\sqrt{2}}$. Because $\sqrt{2} = \zeta_8 - \zeta_8^3$ and $i = \zeta_8^2$, the field $\mathbb{Q}(\zeta_8) \cong \mathbb{Q}[x] / \langle x^4 + 1 \rangle$ furnishes an exact 4-dimensional rational vector space containing all roots needed for the quaternion group $Q_8 \subset \mathrm{SU}(2)$, the binary tetrahedral group $2T \subset \mathrm{SU}(2)$, the standard single-qubit Clifford $+ T$ group $\langle H, T \rangle$, and exact 4D spacetime rotations in $\mathrm{SO}(4)$ via the canonical double-cover epimorphism $\mathrm{Spin}(4) \cong \mathrm{SU}(2) \times \mathrm{SU}(2) \to \mathrm{SO}(4)$ acting by quaternion conjugation $q \mapsto U_L q U_R^\dagger$.

> **[PROVEN, CONDITIONAL] Theorem 4.11 — Exact Non-Abelian 4D Simplicial Gauge Holonomy.**
> Let $\Delta_4$ be a 4-dimensional simplicial complex and let $h = \sigma^2$ be a 2-dimensional triangular hinge shared by a cyclic star of $m$ 4-simplices $(\sigma^4_0, \sigma^4_1, \dots, \sigma^4_{m-1})$. Assigning exact unitary link holonomies $U_e \in \mathcal{U}_n(\mathbb{Q}(\zeta_8))$ to directed dual edges connecting adjacent 4-simplices around $h$:
> 1. **Path-Ordered Wilson Holonomy:** The hinge holonomy $W(h) = \mathcal{P} \prod_{i=0}^{m-1} U_{\sigma^4_i, \sigma^4_{i+1}}$ is strictly unitary ($W(h)^\dagger W(h) = I$) and evaluated in exact rational arithmetic over $\mathbb{Q}(\zeta_8)$.
> 2. **Curvature Defect Operator:** The simplicial non-abelian curvature defect $K(h) = W(h) - I$ vanishes ($K(h) = 0$) if and only if the dual connection around the hinge is gauge-flat.
> 3. **Gauge Covariance & Trace Invariance:** Under local discrete gauge transformations $U_{ij} \mapsto \Omega_i U_{ij} \Omega_j^\dagger$ with $\Omega_i \in \mathcal{U}_n(\mathbb{Q}(\zeta_8))$, the Wilson holonomy transforms by conjugation $W(h) \mapsto \Omega_0 W(h) \Omega_0^\dagger$, ensuring that the normalized Wilson loop trace $\frac{1}{n}\operatorname{Tr}(W(h))$ is strictly gauge-invariant in $\mathbb{Q}(\zeta_8)$.
> 4. **Quaternion $\mathrm{SO}(4)$ Action:** For any pair of $\mathrm{SU}(2)$ holonomies $(U_L, U_R)$ over $\mathbb{Q}(\zeta_8)$, the induced map on $\mathbb{R}^4 \cong \mathbb{H}$ produces an exact orthogonal matrix $R \in \mathrm{SO}(4) \cap \mathcal{M}_4(\mathbb{Q}(\sqrt{2}))$ satisfying $R^T R = I_4$ and $\det(R) = +1$ with zero rounding error.
>
> *Proof.* Exact polynomial arithmetic in $\mathbb{Q}[x]/\langle x^4+1 \rangle$ satisfies the ring and field axioms without rounding error. Dual basis inversion and unitarity are certified by exact conjugate transposition. Gauge covariance follows from the cyclic cancellation $\Omega_i^\dagger \Omega_i = I$ in the path-ordered product. The quaternion action gives the standard double-cover homomorphism to $\mathrm{SO}(4)$ in the $\{1,i,j,k\}$ basis; $(-I,-I)$ acts trivially, so this is not an injective embedding. $\square$

*Computational verification:* Implemented in `code/cyclotomic_gauge.py` and tested in `code/tests/test_cyclotomic_gauge_4d.py`.

> **[PROVEN, CONDITIONAL] Corollary 4.11a — Discrete Non-Abelian Bianchi Identity on 4-Simplices.**
> On any 4-simplex $\sigma^4 = (v_0, v_1, v_2, v_3, v_4)$ with unitary link variables $U_{uv} \in \mathcal{U}_n(\mathbb{Q}(\zeta_8))$ assigned to its 10 edges:
> 1. **Ordered Tetrahedral Product Identity:** For each 3-cell (tetrahedron) $\tau = (v_0, v_1, v_2, v_3) \subset \partial \sigma^4$ with basepoint $v_0$, the ordered product of the three meeting face holonomies $W_1 = W(v_0, v_3, v_1)$, $W_2 = W(v_0, v_2, v_3)$, $W_3 = W(v_0, v_1, v_2)$ and the basepoint-transported opposite face holonomy $W_{\text{opp}, 0} = U_{v_1, v_0} W(v_1, v_2, v_3) U_{v_0, v_1}$ closes to identity identically:
>    $$
>    \mathcal{B}(\tau, v_0) = W_1 \cdot W_2 \cdot W_3 \cdot W_{\text{opp}, 0}^\dagger = I_n.
>    $$
> 2. **Boundary 4-Simplex Bianchi Closure:** Transporting all 5 tetrahedral Bianchi operators to a common basepoint $v_0$ via link variables, the boundary product over $\partial \sigma^4$ satisfies:
>    $$
>    \mathcal{B}(\partial \sigma^4) = \prod_{p=0}^4 \mathcal{B}_0(\tau_p) = I_n,
>    $$
>    with zero curvature defect in exact cyclotomic arithmetic over $\mathbb{Q}(\zeta_8)$ for arbitrary non-abelian connections (including $Q_8$, $2T$, and $\mathrm{SO}(4)$).
> 3. **Fixture Mutation Sensitivity:** Selected noncommuting fixtures produce a nonzero residual after an orientation, order, or link-consistency mutation. This is a finite test result, not an unrestricted claim: an identity face loop or commuting face holonomies can make such a mutation invisible.
>
> *Proof.* With the declared orientation and multiplication order, cancellation of inverse links gives $W_1W_2W_3=W_{\mathrm{opp},0}$, so multiplication by $W_{\mathrm{opp},0}^\dagger$ gives identity. Conjugating each identity to the common basepoint and multiplying the five identities gives the boundary statement. This latter product is a consequence of the tetrahedral identities, not an independent higher-coherence theorem. The additive residual $F_1+F_2+F_3-F_{\mathrm{opp},0}$ need not vanish; the exact identity is multiplicative. $\square$

*Computational verification:* Implemented in `code/cyclotomic_gauge.py` (`FourSimplexGaugeSystem`) and tested in `code/tests/test_cyclotomic_gauge_4d.py` (24 passing unit and adversarial mutation tests).

---

## 5. Discussion and Structural Comparison

| Property | Path A | Path B | Finite extensions (Path C) |
|---|---|---|---|
| Input | Cover maps with path-independent saturated chains | Declared comparable-pair maps | Declared maps, bases, and model-specific data |
| Output | Unique strict presheaf | Composition defect $K$ | Conditional additive normal form; finite LP certificates; routing traces |
| Differential | $d_1d_0=0$ | $d_1d_0s=K(s)$ | $\delta_2K=0$ and the stated curvature residual for $\delta_2\delta_1$ |
| Categorical status | Strict 1-categorical interface | No generic $H^2$ quotient | All-degree strict-chain curved algebra; full lax 2-presheaf remains open |
| Diagnostics | Flatness under the cover hypothesis | Local compatibility can coexist with nonzero $K$ | Distance-to-image, probability-gluing distance, and ledger charges have separate definitions |

## 6. Scope and Open Obligations

The claims concern finite posets, specified linear maps, and the stated finite matrix and LP models. They do not establish physical dynamics, infinite-poset limits, observer-independent norms, or higher cohomology. A dual LP certificate does not repair the missing inclusion $\operatorname{im}\delta_1\subseteq\ker\delta_2$ and cannot promote a non-flat system to a generic $H^2$ class.

The five connected derivations now supply faithful heterogeneous-fiber Lean transport, a specified observed 2-category and normal lax functor, a metric hinge-holonomy correspondence for the exact rational rotation class, a minimal protected linear report with unique lawful transport, and sharp weighted path-error bounds. Their current scopes and executions are recorded in [the five-derivation supplement](docs/five_connected_derivations_2026_10_14.md). Graded Jacobi remains written and native rather than formally replayed; the typed 2-category is not wholly Lean-formalized. General geometric connections and algebraic/Lorentzian extensions remain open. The full native Genesis/DDC correspondence is blocked on preservation/reflection, continuations, prices and availability. Section 4.4 classifies only the declared vertexwise invertible basis-change action. Operator flatness, loss of information and Bell positive gluing remain distinct; none forces a quantum carrier or identifies physical substance.

## Appendix A: Mechanism Inventory

The CODA terms below name programme roles. Their mathematical content is limited to the stated definitions and hypotheses.

| Slot | Value |
|---|---|
| Primitive differences | Cover-edge section differences; payload distinctions; declared protected distinction records. |
| Carriers / structure | Finite posets, linear fibers, comparable-pair maps, finite face posets, and Bell measurement contexts. |
| Cochain sequence | Section-valued $C^0,C^1,C^2,C^3$ and the specified operator-cochain spaces. Non-flat operators need not form a complex. |
| Coboundary maps | The declared $d_0,d_1,d_2$ and $\delta_1,\delta_2$, with the identities of §3 and §4.1. |
| Zero relation | Operator flatness $K=0$; separately, equal payloads and zero diamond path difference. |
| Licensed repairs | Unique strict completion under path independence; conditional additive normal form; finite rational distance-to-image optimization. |
| Quotient / Q1 | Payload quotient only when its classifier descends. No generic non-flat cohomology quotient is constructed. |
| Residuals | Composition curvature; section-valued degree-3 boundary; operator differential residual; separately declared ledger charge $2m$. |
| Witnesses | Exact Python fixtures and primal-dual pairs; selected current Lean elaboration and declaration-specific axiom output; historical manifests remain separate. |
| Observers / profiles | Section and payload evaluators, declared coordinate norms, probability-gluing LP, and finite routing profile. |
| Anomalons | Residual native-history, general geometric, graded-Jacobi formalization and physical reconstruction obligations; exact counterexamples prevent stronger promotion. |
| Completion law | Strict chain composition under the cover hypothesis; $d_1d_0s=K(s)$; $\delta_2K=0$. |
| Terminal / route | Choose Path A under its hypothesis or record Path B defects; then apply each finite extension under its own hypotheses. Evidence is claim-specific. |
| Authority status | None. These mathematical and model statements carry no operational or institutional authority. |

---

## Appendix B: Claim-Type Ledger

The IDs match both companion ledgers. Prose statements, finite tests and the selected current Lean replay have distinct scopes. Historical source presence does not certify a current whole-package build.

| # | ID | Claim | Type | Evidence / scope |
|---|---|---|---|---|
| 1 | PO001-C01 | Definition 2.1: Functorial Banach Presheaf | `[DEFINITION]` | §2.1; definitional; not applicable. |
| 2 | PO001-C02 | Proposition 2.1a: Strict Completion from Covering Edges | `[PROVEN, CONDITIONAL]` | §2.1; prose proof; lean source present not replayed. |
| 3 | PO001-C03 | Lemma 2.2: Diamond Path-Independence | `[PROVEN, CONDITIONAL]` | §2.2; prose proof; lean source present not replayed. |
| 4 | PO001-C04 | Proposition 2.3: Categorical Interface Unlock | `[STANDARD, CONDITIONAL]` | §2.3; standard theory; not applicable. |
| 5 | PO001-C05 | Definition 3.1: Composition Curvature Operator | `[DEFINITION]` | §3.1; definitional; lean source present not replayed. |
| 6 | PO001-C06 | Theorem 3.2: Coboundary-Curvature Identity d1 d0 = K | `[PROVEN, CONDITIONAL]` | §3.2; prose proof; lean source present not replayed. |
| 7 | PO001-C07 | Corollary 3.3: Flat Locus Equivalence | `[PROVEN, CONDITIONAL]` | §3.2; prose proof; lean source present not replayed. |
| 8 | PO001-C08 | Scalar Diamond Curvature Witness | `[PROVEN, EXAMPLE]` | §2.2; exact calculation; lean source present not replayed. |
| 9 | PO001-C09 | Theorem 3.4: Finite d2 K Boundary Formula | `[PROVEN, CONDITIONAL]` | §3.3; prose proof; lean source present not replayed. |
| 10 | PO001-C10 | Theorem 3.5: Payload-Curvature LGGR Boundary | `[PROVEN, CONDITIONAL]` | §3.4; prose proof; lean source present not replayed. |
| 11 | PO001-C11 | Theorem 3.6: Unconditional Operator Cocycle Identity | `[PROVEN, CONDITIONAL]` | §3.5; prose proof; lean source present not replayed. |
| 12 | PO001-C12 | Theorem 3.7: Generic H^2 Quotient Obstruction | `[PROVEN, EXAMPLE]` | §3.5; exact calculation; finite python fixtures. |
| 13 | PO001-C13 | Curvature Cochain Interpretation | `[INTERPRETIVE]` | §3.1, §5, §3.5; discursive; not applicable. |
| 14 | PO001-C14 | Scope Fences | `[SCOPE FENCE]` | §6; axiomatic negative; not applicable. |
| 15 | PO001-C15 | Open H^2 Promotion | `[OPEN]` | §3.5, §6; open; not mechanized. |
| 16 | PO001-C16 | Theorem 4.1: Curved Differential Derivation Identity | `[PROVEN, CONDITIONAL]` | §4.1, §4.1a–b; written all-degree proof; faithful varying-Hom poset Lean transport; graded Jacobi written/native; bounded exact controls. |
| 17 | PO001-C17 | Theorem 4.2: Four-Term Operator Comparison | `[PROVEN, CONDITIONAL]` | §4.2–a; written observed 2-category, units and pentagon; ring kernels and exact controls. |
| 18 | PO001-C18 | Theorem 4.3: Exact Primal-Dual Distance-to-Image Certification | `[PROVEN, CONDITIONAL]` | §4.3; prose proof; finite python fixtures. |
| 19 | PO001-C19 | Theorem 4.4: Cover-Preserving Additive Normal Form | `[PROVEN, CONDITIONAL]` | §4.4; prose proof; finite python fixtures. |
| 20 | PO001-C20 | Theorem 4.5: Prime Triad Bounded-Curvature Routing Law | `[PROVEN, CONDITIONAL]` | §4.5; prose proof; finite python fixtures. |
| 21 | PO001-C21 | Theorem 4.6: DDC Operational Commutator on Poset Lattices | `[PROVEN, CONDITIONAL]` | §4.6; prose proof; finite python fixtures. |
| 22 | PO001-C22 | Statement 4.7: Declared Cost-Two Ledger Charge | `[MODEL CONSEQUENCE]` | §4.7–d; declared charge, flat-loss refutation, protected linear quotient and sharp weighted path bounds. |
| 23 | PO001-C23 | Theorem 4.8: Simplicial Face-Poset Operator Cocycle | `[PROVEN, CONDITIONAL]` | §4.8; prose proof; finite python fixtures. |
| 24 | PO001-C24 | Theorem 4.9: Bell Global Probability Gluing Criterion | `[PROVEN, CONDITIONAL]` | §4.9; prose proof; finite python fixtures. |
| 25 | PO001-C25 | Example 4.10: Rational Enclosure of an Algebraic Number | `[PROVEN, EXAMPLE]` | §4.10–c; metric angle enclosures, rational normal transport and branch countermodel. |
| 26 | PO001-C26 | Theorem 4.11: Exact Non-Abelian 4D Simplicial Gauge Holonomy | `[PROVEN, CONDITIONAL]` | §4.11; prose proof; finite python fixtures. |
| 27 | PO001-C27 | Corollary 4.11a: Ordered Tetrahedral Product Identity | `[PROVEN, CONDITIONAL]` | §4.11; prose proof; finite python fixtures. |

---

## Data and Code Availability

Paper sources and independent finite reference artifacts are maintained in this package tree under `CC-BY-4.0` (text) and `Apache-2.0` (code). The working October 14 supplement has not been redeposited. Its reusable Rust owner is maintained separately in the repository:

- **Manuscript:** `covering_edge_descent.md`, `covering_edge_descent.tex`, `covering_edge_descent.pdf`.
- **Claim Ledgers:** Companion `covering_edge_descent_claim_ledger.md` and `covering_edge_descent_claim_ledger.yaml`.
- **Change Log:** Companion `covering_edge_descent_change_log.md`.
- **Lean 4 Sources (`lean4/`):** 20 theorem/module sources plus `lakefile.lean`. The current focused replay uses explicitly migrated stable Lean 4.34.0 and exact Mathlib/dependency pins; the concrete incidence, flat-loss, heterogeneous incidence and transport identity modules are elaborated. This does not certify every older root or the whole manuscript. The September 27 manifest and earlier receipts remain historical records; see `lean4/README.md` and the current derivation review for exact limits.
- **Python Computational Engine (`code/`, `code/tests/`):** Finite exact rational and cyclotomic examples, counterexamples, LP certificates, and model traces. Current replay results and limitations are recorded in `docs/review_2026_10_02.md`; tests do not establish every general mathematical claim.
- **Reusable Rust:** `omega_homology::restriction_dga`, with focused tests in that crate; the standalone paper package includes the independent Python model and the source/replay commitments in `code/operator_incidence_verification.json`.
- **Checksum Manifest:** `SHA256SUMS` covering all package files.

Reproduction commands from package root:
``​`bash
python scripts/verify_package.py
# Optional reader-format rebuild (Pandoc and XeLaTeX required):
python scripts/build_paper.py
``​`

---

## References

1. Watrous, J. (2018). *The Theory of Quantum Information*. Cambridge University Press.
2. Mac Lane, S. (1998). *Categories for the Working Mathematician*. Springer.
3. Carroll, J. H. (2026). Paper 000, *Projection Obstruction for Factorized States*. Zenodo. <https://zenodo.org/records/21752743>.
4. Carroll, J. H. (2026). Paper 001, *From Covering-Edge Descent Complexes to Functorial Presheaves and Coherence Defects*. Zenodo. <https://zenodo.org/records/20710765>.
5. Regge, T. (1961). *General relativity without coordinates*. Il Nuovo Cimento, 19(3), 558-571.
6. Abramsky, S., & Brandenburger, A. (2011). *The sheaf-theoretic structure of non-locality and contextuality*. New Journal of Physics, 13(11), 113036. <https://arxiv.org/abs/1102.0264>.
7. Fine, A. (1982). *Hidden variables, joint probability, and the Bell inequalities*. Physical Review Letters, 48(5), 291.
8. Loday, J.-L. (1998). *Cyclic Homology*. Springer.


```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/covering_edge_descent.tex`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/covering_edge_descent.tex`
- sha256: `cdf6894999cee17a5c1d34044952d3d84e7ddc6ab4a192348aaecf5cb452626e`
- words: 10934

```tex
% Canonical Markdown SHA256: ff1bf841bbcc86d6eb9d289db7fb79e302e20d9d236e287203ef01b8823bda25
% Options for packages loaded elsewhere
\PassOptionsToPackage{unicode}{hyperref}
\PassOptionsToPackage{hyphens}{url}
\PassOptionsToPackage{dvipsnames,svgnames,x11names}{xcolor}
\documentclass[
  english,
  10pt,
  a4paper,
]{article}
\usepackage{xcolor}
\usepackage{amsmath,amssymb}
\setcounter{secnumdepth}{-\maxdimen} % remove section numbering
\usepackage{iftex}
\ifPDFTeX
  \usepackage[T1]{fontenc}
  \usepackage[utf8]{inputenc}
  \usepackage{textcomp} % provide euro and other symbols
\else % if luatex or xetex
  \usepackage{unicode-math} % this also loads fontspec
  \defaultfontfeatures{Scale=MatchLowercase}
  \defaultfontfeatures[\rmfamily]{Ligatures=TeX,Scale=1}
\fi
\usepackage{lmodern}
\ifPDFTeX\else
  % xetex/luatex font selection
\fi
% Use upquote if available, for straight quotes in verbatim environments
\IfFileExists{upquote.sty}{\usepackage{upquote}}{}
\IfFileExists{microtype.sty}{% use microtype if available
  \usepackage[]{microtype}
  \UseMicrotypeSet[protrusion]{basicmath} % disable protrusion for tt fonts
}{}
\makeatletter
\@ifundefined{KOMAClassName}{% if non-KOMA class
  \IfFileExists{parskip.sty}{%
    \usepackage{parskip}
  }{% else
    \setlength{\parindent}{0pt}
    \setlength{\parskip}{6pt plus 2pt minus 1pt}}
}{% if KOMA class
  \KOMAoptions{parskip=half}}
\makeatother
\usepackage{color}
\usepackage{fancyvrb}
\newcommand{\VerbBar}{|}
\newcommand{\VERB}{\Verb[commandchars=\\\{\}]}
\DefineVerbatimEnvironment{Highlighting}{Verbatim}{commandchars=\\\{\}}
% Add ',fontsize=\small' for more characters per line
\newenvironment{Shaded}{}{}
\newcommand{\AlertTok}[1]{\textcolor[rgb]{1.00,0.00,0.00}{\textbf{#1}}}
\newcommand{\AnnotationTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textbf{\textit{#1}}}}
\newcommand{\AttributeTok}[1]{\textcolor[rgb]{0.49,0.56,0.16}{#1}}
\newcommand{\BaseNTok}[1]{\textcolor[rgb]{0.25,0.63,0.44}{#1}}
\newcommand{\BuiltInTok}[1]{\textcolor[rgb]{0.00,0.50,0.00}{#1}}
\newcommand{\CharTok}[1]{\textcolor[rgb]{0.25,0.44,0.63}{#1}}
\newcommand{\CommentTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textit{#1}}}
\newcommand{\CommentVarTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textbf{\textit{#1}}}}
\newcommand{\ConstantTok}[1]{\textcolor[rgb]{0.53,0.00,0.00}{#1}}
\newcommand{\ControlFlowTok}[1]{\textcolor[rgb]{0.00,0.44,0.13}{\textbf{#1}}}
\newcommand{\DataTypeTok}[1]{\textcolor[rgb]{0.56,0.13,0.00}{#1}}
\newcommand{\DecValTok}[1]{\textcolor[rgb]{0.25,0.63,0.44}{#1}}
\newcommand{\DocumentationTok}[1]{\textcolor[rgb]{0.73,0.13,0.13}{\textit{#1}}}
\newcommand{\ErrorTok}[1]{\textcolor[rgb]{1.00,0.00,0.00}{\textbf{#1}}}
\newcommand{\ExtensionTok}[1]{#1}
\newcommand{\FloatTok}[1]{\textcolor[rgb]{0.25,0.63,0.44}{#1}}
\newcommand{\FunctionTok}[1]{\textcolor[rgb]{0.02,0.16,0.49}{#1}}
\newcommand{\ImportTok}[1]{\textcolor[rgb]{0.00,0.50,0.00}{\textbf{#1}}}
\newcommand{\InformationTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textbf{\textit{#1}}}}
\newcommand{\KeywordTok}[1]{\textcolor[rgb]{0.00,0.44,0.13}{\textbf{#1}}}
\newcommand{\NormalTok}[1]{#1}
\newcommand{\OperatorTok}[1]{\textcolor[rgb]{0.40,0.40,0.40}{#1}}
\newcommand{\OtherTok}[1]{\textcolor[rgb]{0.00,0.44,0.13}{#1}}
\newcommand{\PreprocessorTok}[1]{\textcolor[rgb]{0.74,0.48,0.00}{#1}}
\newcommand{\RegionMarkerTok}[1]{#1}
\newcommand{\SpecialCharTok}[1]{\textcolor[rgb]{0.25,0.44,0.63}{#1}}
\newcommand{\SpecialStringTok}[1]{\textcolor[rgb]{0.73,0.40,0.53}{#1}}
\newcommand{\StringTok}[1]{\textcolor[rgb]{0.25,0.44,0.63}{#1}}
\newcommand{\VariableTok}[1]{\textcolor[rgb]{0.10,0.09,0.49}{#1}}
\newcommand{\VerbatimStringTok}[1]{\textcolor[rgb]{0.25,0.44,0.63}{#1}}
\newcommand{\WarningTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textbf{\textit{#1}}}}
\usepackage{longtable,booktabs,array}
\usepackage{calc} % for calculating minipage widths
% Correct order of tables after \paragraph or \subparagraph
\usepackage{etoolbox}
\makeatletter
\patchcmd\longtable{\par}{\if@noskipsec\mbox{}\fi\par}{}{}
\makeatother
% Allow footnotes in longtable head/foot
\IfFileExists{footnotehyper.sty}{\usepackage{footnotehyper}}{\usepackage{footnote}}
\makesavenoteenv{longtable}
\ifLuaTeX
\usepackage[bidi=basic,shorthands=off,]{babel}
\else
\usepackage[bidi=default,shorthands=off,]{babel}
\fi
\ifLuaTeX
  \usepackage{selnolig} % disable illegal ligatures
\fi
\setlength{\emergencystretch}{3em} % prevent overfull lines
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
% House preamble for the projection-obstruction paper line.
%
%  Typesetting is not evidence for any claim.
%
% Reviewed 2026-10-02. The `paper-build` skill names a shared
% obstruction-paper-kit preamble; no such file exists in this tree, so this
% deposit carries its own and the archive is self-contained.
%
% xelatex, not pdflatex: the manuscript uses twelve non-ASCII characters
% (section sign, en and em dash, superscript one and two, script ell, capital
% Pi, omega, subscript one, less-or-equal, greater-or-equal, nu) that pdflatex
% cannot set without per-character declarations.

\usepackage{etoolbox}
\usepackage{fontspec}
\usepackage{unicode-math}
\setmainfont{Latin Modern Roman}
% Latin Modern Mono, not DejaVu or Consolas: it ships with every
% TeX distribution, so the archive builds on a machine that has
% only TeX Live or MiKTeX and no extra fonts installed.
\setmonofont{Latin Modern Mono}[Scale=0.85]
\setmathfont{Latin Modern Math}

\usepackage{amsmath,amssymb,amsthm}
\providecommand{\llbracket}{\lBrack}
\providecommand{\rrbracket}{\rBrack}
\usepackage[margin=1in]{geometry}
\usepackage{longtable,booktabs,array}
\usepackage{microtype}
\usepackage{enumitem}
\setlist{nosep,leftmargin=1.4em}

\usepackage[dvipsnames]{xcolor}
\usepackage[colorlinks=true,linkcolor=RoyalBlue,urlcolor=RoyalBlue,
            citecolor=RoyalBlue,breaklinks=true]{hyperref}
% fvextra, not plain fancyvrb: `breaklines` is an fvextra option, and
% fancyvrb alone answers "Package keyval Error: breaklines undefined".
% pandoc defines the Highlighting environment itself, so this preamble sets
% the options globally rather than redefining the environment and racing it.
\usepackage{fvextra}
\usepackage{framed}
\fvset{breaklines=true,breakanywhere=true,fontsize=\small}

% The manuscript tables contain long claim and evidence identifiers. Small type and a
% relaxed tolerance keep them inside the text block instead of overflowing.
\AtBeginEnvironment{longtable}{\small}
\setlength{\tabcolsep}{4pt}
\renewcommand{\arraystretch}{1.15}

% Pandoc emits \tightlist; define it so the run does not fail when the
% template that normally supplies it is not used.
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}

% Blockquotes carry the paper's refusal boxes and vocabulary notes, so they
% need to read as set-apart rather than merely indented.
\definecolor{quoterule}{gray}{0.75}
\renewenvironment{quote}
  {\begin{leftbar}\small}
  {\end{leftbar}}

% Long file and declaration names are the paper's main source of overfull
% boxes: `po000_l003_double_commutator_estimates.lean` and friends are set in
% typewriter, which by default neither hyphenates nor breaks, so a name wider
% than the remaining line runs into the margin. [htt] lets typewriter text
% hyphenate; the underscore and the other separators below give TeX explicit
% break points inside an identifier, which is what a reader would break at
% anyway.
\usepackage[htt]{hyphenat}
\usepackage{xurl}
\emergencystretch=3em
\sloppy

\usepackage{etoolbox}
\usepackage{titlesec}
\titleformat{\section}{\normalfont\Large\bfseries}{\thesection}{0.6em}{}
\titleformat{\subsection}{\normalfont\large\bfseries}{\thesubsection}{0.6em}{}

\setcounter{secnumdepth}{0}   % the manuscript numbers its own sections
\setcounter{tocdepth}{2}

\usepackage{fancyhdr}
\pagestyle{fancy}
\fancyhf{}
\setlength{\headheight}{14pt}
\fancyhead[L]{\footnotesize PO-001: Covering-Edge Descent}
\fancyhead[R]{\footnotesize PO-001 \textbullet\ v2.0 \textbullet\ 2026-10-02}
\fancyfoot[C]{\thepage}
\renewcommand{\headrulewidth}{0.4pt}
\usepackage{bookmark}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{} % add URL line breaks if available
\urlstyle{same}
\hypersetup{
  pdftitle={From Covering-Edge Descent Complexes to Functorial Presheaves and Coherence Defects},
  pdfauthor={Jeremy H. Carroll},
  pdflang={en},
  colorlinks=true,
  linkcolor={Maroon},
  filecolor={Maroon},
  citecolor={Blue},
  urlcolor={Blue},
  pdfcreator={LaTeX via pandoc}}

\title{From Covering-Edge Descent Complexes to Functorial Presheaves and
Coherence Defects}
\usepackage{etoolbox}
\makeatletter
\providecommand{\subtitle}[1]{% add subtitle to \maketitle
  \apptocmd{\@title}{\par {\large #1 \par}}{}{}
}
\makeatother
\subtitle{Strict Functorial Completion, Coboundary-Curvature Duality,
and the Finite Obstruction Boundary}
\author{Jeremy H. Carroll}
\date{2026-10-02 · Pre-Print (v2.0)}

\begin{document}
\maketitle

\begin{quote}
\textbf{Vocabulary note.} This paper is written inside the CODA
discipline, which fixes a checklist of structural roles (what counts as
a difference, what carries it, what repairs are licensed, what residue
survives, and what the paper authorises --- here, nothing). That
checklist is declared in full in
\hyperref[appendix-a-mechanism-inventory]{Appendix A}. It is programme
vocabulary, not standard mathematical usage, and no result below depends
on reading it first.
\end{quote}

\subsection{Abstract}\label{abstract}

Covering-edge descent data on a finite poset assigns restriction maps
only to adjacent comparable elements. A strict presheaf extension
requires path independence of all saturated-chain composites
(\textbf{Path A}). Alternatively, declaring maps on every comparable
pair gives the composition defect \(K_{c,b,a}=r_{b,a}r_{c,b}-r_{c,a}\)
(\textbf{Path B}). We show \((d_1d_0s)_{c,b,a}=K_{c,b,a}s(c)\),
characterize the flat locus, and compute the degree-3 boundary of the
section-valued curvature. The operator identity \(\delta_2K=0\) holds
without flatness, whereas \(\delta_2\delta_1T=K\circ T-T\circ K\) can be
nonzero; a generic \(H^2\) quotient therefore remains unavailable.

The finite computational extensions (\textbf{Path C}) include exact
rational distance-to-image LP certificates, an additive normal form
under path-independent cover data, bounded-curvature routing, and
diamond commutator traces. The normal form retains mixed terms on longer
triples. A cost-two distinction ledger records a declared charge rather
than an independently derived operator norm. Simplicial face-poset
examples verify the operator cocycle without identifying it with Regge
deficit angles. Bell marginal restrictions remain flat even for a
contextual PR box: contextuality is measured separately by failure of a
nonnegative normalized global probability extension. An exact rational
enclosure is given for the algebraic number \(2(\sqrt{2}-1)\). The new
observed 2-category, protected linear quotient and weighted path bounds
declare their question-preservation premises. Metric hinge holonomy is
derived for rational normal rotations, with an explicit observation and
winding countermodel. Cyclotomic matrix fixtures certify finite
Wilson-loop identities, gauge covariance, and ordered tetrahedral
product closure.

The October 14 supplement constructs the all-degree strict-chain
operator algebra, its graded Leibniz law, and
\(D^2f=K\smile f-f\smile K\), with \(DK=0\). Vertexwise invertible basis
changes conjugate curvature and cannot rectify a non-flat system. A flat
extension preserving the covers exists exactly when all saturated path
products agree, and is then unique. Exact Rust and independent Python
controls implement a bounded rational profile. A supplementary Lean
kernel verifies the graded parity-algebra identities under explicit
differential-algebra assumptions; the paper's pinned Lean package was
not replayed. The historical manifest remains historical evidence.
Higher coherence, physical spacetime, and generic non-flat cohomology
remain outside these results.

\begin{center}\rule{0.5\linewidth}{0.5pt}\end{center}

\subsection{1. Introduction and
Positioning}\label{introduction-and-positioning}

In the analysis of decentralized, distributed, or factorized
approximations on a finite poset \((P,\le)\), local data are compared
across covering edges by contractive linear maps: \[
r_{b,a}:F(b)\to F(a),\qquad (a,b)\in E_{\mathrm{cov}}(P),
\] where \(E_{\mathrm{cov}}(P)=\{(a,b)\in P\times P:a\prec b\}\). This
data suffices to define a degree-0 difference operator: \[
C^0 \xrightarrow{\ d_0\ } C^1,\qquad (d_0s)(a,b)=r_{b,a}s(b)-s(a),
\] measuring local disagreement across adjacent nodes. However,
covering-edge data alone does not define a restriction map
\(r_{c,a}:F(c)\to F(a)\) for non-covering pairs \(a<c\). Without such
maps, there is neither a presheaf functor nor a higher coboundary
complex.

There are two mathematically honest routes forward:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  \textbf{Path A (Strict Presheaf Completion):} Assume that all
  saturated chains between comparable pairs yield identical composite
  restrictions. This assumption completes the covering-edge data into a
  genuine functor \(P^{\mathrm{op}}\to\mathbf{Ban}\).
\item
  \textbf{Path B (Curvature Cochain):} Declare comparable-pair
  restrictions directly and measure the defect of chain composition via
  a typed degree-2 curvature cochain \(K\).
\end{enumerate}

The conceptual dividing line is the \textbf{Local Green, Global Red
(LGGR)} principle: local covering-edge checks may be satisfied
everywhere (\(d_0s=0\) on covering edges) while higher chain composition
remains obstructed (\(K\ne0\)). Path A eliminates this obstruction by
hypothesis; Path B records and prices it as structural data.

\textbf{Scope.} The algebraic identities apply to finite posets with
linear restriction maps; the Banach-presheaf formulation additionally
requires contractivity. Python fixtures use finite rational matrices and
do not certify arbitrary Banach norms. No claims are made regarding
infinite-dimensional limits, physical spacetime, or quantum gravity.

\begin{center}\rule{0.5\linewidth}{0.5pt}\end{center}

\subsection{2. Path A: Strict Functorial
Presheaves}\label{path-a-strict-functorial-presheaves}

\subsubsection{2.1 Strict Presheaf
Formulation}\label{strict-presheaf-formulation}

Let \((P,\le)\) be a finite partially ordered set.

\begin{quote}
\textbf{{[}DEFINITION{]} Definition 2.1 --- Functorial Banach Presheaf.}
A functorial Banach presheaf on \(P\) is a contravariant functor
\(F:P^{\mathrm{op}}\to\mathbf{Ban}\). It assigns a Banach space \(F(a)\)
to each element \(a\in P\) and a contractive linear map
\(r_{c,a}:F(c)\to F(a)\) to each comparable pair \(a\le c\), satisfying:
1. Identity law: \(r_{a,a}=\mathrm{id}_{F(a)}\) for all \(a\in P\). 2.
Composition law: \(r_{c,a}=r_{b,a}\circ r_{c,b}\) for all
\(a\le b\le c\) in \(P\).
\end{quote}

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Proposition 2.1a --- Strict Completion
from Covering Edges.} Let \(P\) be a finite poset equipped with Banach
fibers \(F(a)\) and contractive linear maps \(r_{b,a}:F(b)\to F(a)\) on
all covering edges \(a\prec b\). If for every comparable pair
\(a\le c\), the composition of restriction maps along every saturated
chain from \(a\) to \(c\) is identical, then there exists a unique
functorial Banach presheaf \(\widehat F:P^{\mathrm{op}}\to\mathbf{Ban}\)
extending the covering-edge data.

\emph{Proof.} For any \(a\le c\), choose any saturated chain
\(a=x_0\prec x_1\prec \cdots \prec x_k=c\). Define
\(\widehat r_{c,a}=r_{x_1,x_0}\circ r_{x_2,x_1}\circ \cdots \circ r_{x_k,x_{k-1}}\),
and set \(\widehat r_{a,a}=\mathrm{id}_{F(a)}\). By assumption,
\(\widehat r_{c,a}\) is independent of the chosen chain, making the
assignment well-defined. Contractivity is preserved because finite
compositions of contractive maps are contractive. For any triple
\(a\le b\le c\), concatenating a saturated chain from \(a\) to \(b\)
with one from \(b\) to \(c\) yields a saturated chain from \(a\) to
\(c\). The composite along this chain equals \(\widehat r_{c,a}\) by
definition and equals \(\widehat r_{b,a}\circ\widehat r_{c,b}\) by
associativity. Uniqueness is immediate since covering edges generate all
saturated chains. \(\square\)
\end{quote}

The finite algebraic kernel is mechanized in Lean 4
(\texttt{StrictCompletion.lean}):
\nolinkurl{strict_completion_from_covering_edges},
\nolinkurl{strict_completion_unique_from_chain},
\nolinkurl{diamond_path_independence_of_common_completion},
\nolinkurl{StrictCompletion.chain_law}, and
\nolinkurl{StrictCompletion.diamond_from_chain_law}.

\subsubsection{2.2 Diamonds and Scalar
Witnesses}\label{diamonds-and-scalar-witnesses}

For an elementary diamond \(a\prec b_1\prec c\) and
\(a\prec b_2\prec c\), strict functoriality forces path-independence:

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Lemma 2.2 --- Diamond
Path-Independence.} Under Proposition 2.1a, \[
r_{b_1,a}\circ r_{c,b_1} = r_{b_2,a}\circ r_{c,b_2}.
\]

\emph{Proof.} Both sides equal the unique comparable-pair extension
\(\widehat r_{c,a}\). \(\square\)
\end{quote}

\begin{quote}
\textbf{{[}PROVEN, EXAMPLE{]} Scalar Diamond Witness.} Let
\(F(x)=\mathbb{R}\) on a single diamond \(a<b<c\). Let
\(r_{c,b}=\alpha\), \(r_{b,a}=\beta\), and \(r_{c,a}=\mu\). Then the
composition defect on \(v\in\mathbb{R}\) evaluates to \[
K_{c,b,a}(v)=\beta(\alpha v)-\mu v = (\beta\alpha-\mu)v.
\] The defect vanishes if and only if \(\beta\alpha=\mu\). (Mechanized
in Lean 4 as \nolinkurl{Paper001a.scalar_diamond_curvature}.)
\end{quote}

\subsubsection{2.3 Categorical Interface
Unlock}\label{categorical-interface-unlock}

\begin{quote}
\textbf{{[}STANDARD, CONDITIONAL{]} Proposition 2.3 --- Categorical
Interface Unlock (1-categorical only).} Under Proposition 2.1a, the
system satisfies the axioms of a 1-categorical presheaf, unlocking: 1.
The category of elements \(\int_P F\) (Grothendieck construction). 2.
Functorial colimits and limits. 3. Standard descent diagrams over
subposets.

\emph{Scope fence:} This proposition does not assert an
\(\infty\)-categorical enhancement, a model structure, higher homotopy
coherence, or physical dynamics.
\end{quote}

\begin{center}\rule{0.5\linewidth}{0.5pt}\end{center}

\subsection{3. Path B: Curvature Cochains and Higher
Boundaries}\label{path-b-curvature-cochains-and-higher-boundaries}

Path B declares comparable-pair restrictions directly, making no
path-independence assumptions.

\subsubsection{3.1 Composition Curvature}\label{composition-curvature}

\begin{quote}
\textbf{{[}DEFINITION{]} Definition 3.1 --- Composition Curvature.} For
any comparable triple \(a\le b\le c\) in \(P\), the curvature operator
\(K_{c,b,a}:F(c)\to F(a)\) is defined by \[
K_{c,b,a} = r_{b,a}\circ r_{c,b} - r_{c,a}.
\]
\end{quote}

If \(K_{c,b,a}\ne 0\), the system fails the presheaf composition law on
that triple. \textbf{{[}INTERPRETIVE{]}} We interpret \(K\) as a typed
coherence defect.

\emph{Scope fence:} \(K\) is a degree-2 cochain, not a proven cohomology
class in a full \(H^2\) theory.

\subsubsection{\texorpdfstring{3.2 The Differential Identity
\(d_1 d_0 = K\)}{3.2 The Differential Identity d\_1 d\_0 = K}}\label{the-differential-identity-d_1-d_0-k}

Let the cochain spaces over \(P\) be: \[
C^0 = \prod_{x\in P} F(x),\qquad
C^1 = \prod_{a\le b} F(a),\qquad
C^2 = \prod_{a\le b\le c} F(a).
\] The coboundary operators are defined by: \[
(d_0 s)(a,b) = r_{b,a}s(b) - s(a),
\] \[
(d_1 g)(a,b,c) = r_{b,a}(g(b,c)) - g(a,c) + g(a,b).
\]

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Theorem 3.2 --- Coboundary-Curvature
Identity.} For every section \(s\in C^0\) and every comparable triple
\(a\le b\le c\): \[
(d_1(d_0 s))(a,b,c) = K_{c,b,a}(s(c)).
\]

\emph{Proof.} Direct expansion yields: \[
\begin{aligned}
(d_1(d_0 s))(a,b,c)
&= r_{b,a}(r_{c,b}s(c) - s(b)) - (r_{c,a}s(c) - s(a)) + (r_{b,a}s(b) - s(a)) \\
&= r_{b,a}(r_{c,b}s(c)) - r_{b,a}s(b) - r_{c,a}s(c) + s(a) + r_{b,a}s(b) - s(a) \\
&= (r_{b,a}\circ r_{c,b} - r_{c,a})(s(c)) \\
&= K_{c,b,a}(s(c)).
\end{aligned}
\] All intermediate section values \(s(a)\) and \(s(b)\) cancel by
linearity. \(\square\)
\end{quote}

Mechanized in Lean 4 as
\nolinkurl{Paper001a.TripleRestriction.d1_d0_eq_curvature}.

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Corollary 3.3 --- Flat Locus
Equivalence.} The following are equivalent: 1. \(K_{c,b,a}=0\) for all
\(a\le b\le c\) (the system is flat). 2. \(d_1(d_0 s)=0\) for all
sections \(s\in C^0\). 3. The restriction system satisfies chain
composition on all triples.

\emph{Proof.} (1) \(\implies\) (2) is immediate from Theorem 3.2.
Conversely, if \(d_1(d_0 s)=0\) for all \(s\), let \(v\in F(c)\) be
arbitrary. Choosing a section with \(s(c)=v\) implies
\(K_{c,b,a}(v)=0\), whence \(K_{c,b,a}=0\). The equivalence of (1) and
(3) is Definition 3.1. \(\square\)
\end{quote}

Mechanized in Lean 4 as
\nolinkurl{TripleRestriction.flat_iff_chainComposable} and
\nolinkurl{TripleRestriction.d1_d0_zero_iff_flat}.

\subsubsection{\texorpdfstring{3.3 Degree-3 Boundary for Curvature
(\(d_2 K\))}{3.3 Degree-3 Boundary for Curvature (d\_2 K)}}\label{degree-3-boundary-for-curvature-d_2-k}

For a quadruple \(a\le b\le c\le d\), define the degree-2 coboundary
\(d_2:C^2\to C^3\) by: \[
(d_2 h)(a,b,c,d) = r_{b,a}(h(b,c,d)) - h(a,c,d) + h(a,b,d) - h(a,b,c).
\] Evaluating on the curvature cochain \(h(x,y,z)=K_{z,y,x}(s(z))\):

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Theorem 3.4 --- Finite \(d_2K\)
Boundary.} For any quadruple \(a\le b\le c\le d\) and sections
\(s(d)\in F(d)\), \(s(c)\in F(c)\): \[
(d_2 K(s))(a,b,c,d) = K_{c,b,a}(r_{d,c}s(d)) - K_{c,b,a}(s(c)).
\] Consequently, \(d_2 K\) vanishes if: 1. The lower triple is flat
(\(K_{c,b,a}=0\)). 2. The section is edge-compatible along the top link
(\(r_{d,c}s(d)=s(c)\)).

\emph{Proof.} Expand \(d_2\) on the curvature cochain terms: \[
r_{b,a}K_{d,c,b}(s(d)) - K_{d,c,a}(s(d)) + K_{d,b,a}(s(d)) - K_{c,b,a}(s(c)).
\] Substituting definitions: \[
r_{b,a}(r_{c,b}r_{d,c} - r_{d,b})s(d) - (r_{c,a}r_{d,c} - r_{d,a})s(d) + (r_{b,a}r_{d,b} - r_{d,a})s(d) - K_{c,b,a}(s(c)).
\] Regrouping: \[
(r_{b,a}r_{c,b}r_{d,c} - r_{b,a}r_{d,b} - r_{c,a}r_{d,c} + r_{d,a} + r_{b,a}r_{d,b} - r_{d,a})s(d) - K_{c,b,a}(s(c))
= (r_{b,a}r_{c,b} - r_{c,a})(r_{d,c}s(d)) - K_{c,b,a}(s(c)),
\] which is identically \(K_{c,b,a}(r_{d,c}s(d)) - K_{c,b,a}(s(c))\).
\(\square\)
\end{quote}

Mechanized in Lean 4 as
\nolinkurl{QuadRestriction.d2_curvature_eq_lower_curvature_difference},
\nolinkurl{QuadRestriction.d2_curvature_zero_of_lower_flat}, and
\nolinkurl{QuadRestriction.d2_curvature_zero_of_edge_compatible}.

\subsubsection{3.4 Primitive Difference / LGGR
Boundary}\label{primitive-difference-lggr-boundary}

Let data packets carry a local payload and a global curvature defect:
\(p = (x.\mathrm{payload}, x.\mathrm{curvature})\). Consider the
primitive difference relation comparing only payloads: \[
\delta(x, y) = (x.\mathrm{payload}, y.\mathrm{payload}),\qquad \mathrm{ZeroRel}(x,y) \iff x.\mathrm{payload} = y.\mathrm{payload}.
\]

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Theorem 3.5 --- Payload-Curvature LGGR
Boundary.} 1. Local payload observations factor through the payload-only
quotient: there exists \(F\) such that \(F([p]) = p.\mathrm{payload}\).
2. If two packets have identical payloads but differing curvatures
(\(k\ne l\)), no curvature observation factors through the payload-only
quotient. 3. If and only if the equivalence relation preserves both
payload and curvature does curvature descend to the quotient.
\end{quote}

Mechanized in Lean 4 as
\nolinkurl{Paper001a.payload_classifier_factors},
\nolinkurl{Paper001a.curvature_not_factor_through_payload_quotient}, and
\nolinkurl{Paper001a.payload_green_curvature_red}.

\subsubsection{3.5 Operator Cocycle and the Curved-Complex
Boundary}\label{operator-cocycle-and-the-curved-complex-boundary}

To test whether \(K\) can define an invariant cohomology class rather
than only a section-dependent defect, introduce operator-valued cochains
\(C^p(P, \mathbf{Hom})\): - \(C^1(P, \mathbf{Hom})\) assigns
\(T_{b,a}: F(b) \to F(a)\) for each comparable pair \(a \le b\). -
\(C^2(P, \mathbf{Hom})\) assigns \(H_{c,b,a}: F(c) \to F(a)\) for each
triple \(a \le b \le c\). - \(C^3(P, \mathbf{Hom})\) assigns
\(\Omega_{d,c,b,a}: F(d) \to F(a)\) for each quadruple
\(a \le b \le c \le d\).

The operator coboundaries are defined by: \[
\begin{aligned}
(\delta_1 T)_{c,b,a} &= r_{b,a} \circ T_{c,b} - T_{c,a} + T_{b,a} \circ r_{c,b}, \\
(\delta_2 H)_{d,c,b,a} &= r_{b,a} \circ H_{d,c,b} - H_{d,c,a} + H_{d,b,a} - H_{c,b,a} \circ r_{d,c}.
\end{aligned}
\]

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Theorem 3.6 --- Unconditional Operator
Cocycle Identity.} For any finite poset \(P\), arbitrary fibers
\(F(x)\), and arbitrary restriction maps \(r_{b,a}\), the curvature
cochain \(K_{c,b,a} = r_{b,a} \circ r_{c,b} - r_{c,a}\) satisfies: \[
(\delta_2 K)(a,b,c,d) = r_{b,a} \circ K_{d,c,b} - K_{d,c,a} + K_{d,b,a} - K_{c,b,a} \circ r_{d,c} \equiv 0
\] identically on every quadruple \(a \le b \le c \le d\), with zero
hypothesis on section edge-compatibility or lower flatness.

\emph{Proof.} Direct expansion into compositions yields: \[
\begin{aligned}
(\delta_2 K)(a,b,c,d)
&= r_{b,a}(r_{c,b}r_{d,c} - r_{d,b}) - (r_{c,a}r_{d,c} - r_{d,a}) + (r_{b,a}r_{d,b} - r_{d,a}) - (r_{b,a}r_{c,b} - r_{c,a})r_{d,c} \\
&= r_{b,a}r_{c,b}r_{d,c} - r_{b,a}r_{d,b} - r_{c,a}r_{d,c} + r_{d,a} + r_{b,a}r_{d,b} - r_{d,a} - r_{b,a}r_{c,b}r_{d,c} + r_{c,a}r_{d,c} \\
&= 0. \quad \square
\end{aligned}
\]
\end{quote}

Mechanized in Lean 4 as
\nolinkurl{Paper001a.QuadRestrictionOp.delta2_operator_curvature_identically_zero}
and verified in Python via \nolinkurl{code/cohomology_quotient.py}.

\begin{quote}
\textbf{{[}PROVEN, EXAMPLE{]} Theorem 3.7 --- Generic \(H^2\) Quotient
Obstruction.} The maps above do not form a cochain complex on an
arbitrary non-flat restriction system. In general, \[
(\delta_2\delta_1T)_{d,c,b,a}
=K_{c,b,a}\circ T_{d,c}-T_{b,a}\circ K_{d,c,b},
\] which need not vanish. For scalar fibers with \(r_{b,a}=2\),
\(r_{c,b}=3\), \(r_{c,a}=0\), \(T_{d,c}=1\), and the other relevant
\(T\) components zero, the residual is \(6\). Therefore
\(\mathrm{im}(\delta_1)\) is not generally contained in
\(\ker(\delta_2)\), so \(\ker(\delta_2)/\mathrm{im}(\delta_1)\) is not a
defined generic quotient for Path B.
\end{quote}

The Python \nolinkurl{OperatorCochainImageDiagnostic} performs exact
membership tests in \(\mathrm{im}(\delta_1)\) only. On a separately
established flat complex, the usual quotient construction may be
considered; no generic gauge-equivalence or rectification theorem is
claimed here.

\begin{center}\rule{0.5\linewidth}{0.5pt}\end{center}

\subsection{4. Finite Extensions, Model Consequences, and Evidence
Boundaries}\label{finite-extensions-model-consequences-and-evidence-boundaries}

Sections 4.1--4.11 retain their existing numbers for traceability. They
distinguish algebraic identities, conditional constructions, declared
model conventions, and finite examples. Passing an example or mutation
test is evidence for that fixture; it is not a proof of every
surrounding interpretation.

\subsubsection{4.1 Curved Differential Derivation Identity (Theorem
4.1)}\label{curved-differential-derivation-identity-theorem-4.1}

In non-flat restriction systems where \(K \ne 0\), the coboundary
operators \(\delta\) do not form a standard nilquadratic cochain complex
(\(\delta^2 \ne 0\)). We show that the defect is governed by the inner
commutator with the curvature cochain.

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Theorem 4.1 --- Curved Differential
Derivation Identity.} Let \((P, \le)\) be a finite poset equipped with
Banach fibers \(F(x)\) and declared comparable-pair restriction maps
\(r_{b,a}\). On the operator cochain space \(C^1(P, \mathbf{Hom})\), the
composition \(\delta_2 \delta_1\) satisfies: \[
(\delta_2 \delta_1 T)_{d,c,b,a} = [K, T]_{d,c,b,a} = K_{c,b,a} \circ T_{d,c} - T_{b,a} \circ K_{d,c,b}
\] for all quadruples \(a \le b \le c \le d\), while the curvature
itself satisfies \(\delta_2(K) \equiv 0\). The all-degree strict-chain
construction below supplies the additional product and differential
laws; it does not construct compositor 2-cells.

\emph{Proof.} Expanding \((\delta_2(\delta_1 T))_{d,c,b,a}\) using the
definition of \(\delta_2\) on \(H = \delta_1 T\): \[
(\delta_2 H)_{d,c,b,a} = r_{b,a} \circ (\delta_1 T)_{d,c,b} - (\delta_1 T)_{d,c,a} + (\delta_1 T)_{d,b,a} - (\delta_1 T)_{c,b,a} \circ r_{d,c}.
\] Substituting
\((\delta_1 T)_{z,y,x} = r_{y,x} \circ T_{z,y} - T_{z,x} + T_{y,x} \circ r_{z,y}\)
and collecting terms with respect to \(T\), the cross terms involving
\(r_{y,x} \circ r_{z,y}\) recombine with the direct terms \(r_{z,x}\) to
form \(K_{z,y,x} = r_{y,x} \circ r_{z,y} - r_{z,x}\). All purely linear
terms cancel identically, leaving
\(K_{c,b,a} \circ T_{d,c} - T_{b,a} \circ K_{d,c,b}\). The cocycle
condition \(\delta_2(K) = 0\) follows from Theorem 3.6. \(\square\)
\end{quote}

\emph{Computational verification:} Tested in
\texttt{code/curved\_bicomplex.py} and
\nolinkurl{code/tests/test_curved_bicomplex.py::test_nonflat_diamond_matrix_2x2_fibers}.

\textbf{All-degree construction (PO001-ALL-DEGREE-CURVED).} Fix modules
\(V_x\) over a commutative unital ring and use linear maps, or Banach
fibers and bounded linear maps. Declare the strict-chain carrier \[
C^n=\prod_{x_0<\cdots<x_n}\operatorname{Hom}(V_{x_n},V_{x_0}),\qquad n\ge0.
\] Here degree zero consists of vertex endomorphisms, distinct from the
section-valued \(C^0\) in §3.2. Self-restrictions are identities when
recovering the full presheaf interface; the executable strict-chain
profile has no separate self-edge inputs. Its product, internal-face
differential, and connection are \[
\begin{aligned}
(f\smile g)_{x_0\ldots x_{p+q}}
 &=f_{x_0\ldots x_p}\circ g_{x_p\ldots x_{p+q}},\\
(bf)_{x_0\ldots x_{n+1}}
 &=\sum_{i=1}^{n}(-1)^i f_{x_0\ldots\widehat{x_i}\ldots x_{n+1}},\\
A_{x,y}&=r_{y,x},\qquad
Df=bf+A\smile f-(-1)^n f\smile A,\\
K&=bA+A\smile A.
\end{aligned}
\] The empty internal sum in degree zero is zero. Only internal
deletions occur in \(b\), so endpoint types agree; deleting endpoints
instead would require extra transports. The unit is the degree-zero
family of identity maps. Degrees beyond the maximum strict-chain length
minus one are zero spaces.

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Theorem 4.1a --- All-Degree Curved
Operator Algebra.} This is a unital associative graded algebra with \[
b^2=0,\quad b(f\smile g)=bf\smile g+(-1)^p f\smile bg,
\] \[
D(f\smile g)=Df\smile g+(-1)^p f\smile Dg,\qquad
D^2f=K\smile f-f\smile K,\qquad DK=0.
\] Thus \((C^\bullet,b)\) is a differential graded algebra;
\((C^\bullet,D,K)\) is its curved counterpart. It is generally
noncommutative.

\emph{Proof.} Associativity and the unit follow componentwise from
composition. For \(b^2\), every pair of internal deletions \(i<j\)
occurs twice, with signs \((-1)^{i+j-1}\) and \((-1)^{i+j}\), and
cancels. In \(b(f\smile g)\) split deleted vertices at \(i\le p\) and
\(i>p\). The first group is \(bf\smile g\), sharing vertex \(x_{p+1}\);
the second is \((-1)^p f\smile bg\), sharing \(x_p\). This establishes
the Leibniz law also when one degree is zero. Expanding the graded
commutator \([A,f]=A\smile f-(-1)^n f\smile A\) gives its Leibniz law,
and hence that of \(D\). Apply both laws once more: the terms involving
\(bf\) cancel and \(b^2f=0\), leaving \[
D^2f=(bA)\smile f-f\smile(bA)
      +(A\smile A)\smile f-f\smile(A\smile A).
\] Finally \(bK=(bA)\smile A-A\smile bA\), while
\(A\smile K-K\smile A=A\smile bA-(bA)\smile A\). Their sum is \(DK=0\).
All sums are finite; no norm or convergence assumption is used. On
strict triples and quadruples, \(D\) recovers \(\delta_1\) and
\(\delta_2\). \(\square\)
\end{quote}

The same interior-deletion formulas can be placed on weak chains, but
this is a different cochain carrier. Extending a strict-chain cochain by
zero on repeated vertices does not intertwine \(b\): on \((x,x,y)\),
\(bA=-A_{x,y}\) can be nonzero. The implementation and the flatness
detector below use strict chains, without a claim about normalized
weak-chain subcomplexes.

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Corollary 4.1b --- Full Operator
Detector of Flatness.} For this carrier, \(K=0\) if and only if \(D^2\)
vanishes on every degree-zero operator cochain; equivalently, \(D^2=0\)
in every degree.

\emph{Proof.} Flatness implies nilpotence by Theorem 4.1a. Conversely,
for each strict triple \(x<y<z\) take the degree-zero vertex selector
\(e_z\), identity at \(z\) and zero elsewhere. Then
\((K\smile e_z-e_z\smile K)_{x,y,z}=K_{x,y,z}\). If every such
\(D^2e_z\) vanishes, every curvature component vanishes. \(\square\)
\end{quote}

The full operator carrier is essential: testing only the global identity
cochain always gives \([K,1]=0\) and does not detect curvature. Over
\(\mathbb Q\), the graded commutator
\([f,g]=f\smile g-(-1)^{pq}g\smile f\) also gives a graded Lie algebra:
expanding the six associative triple products establishes graded Jacobi,
and the Leibniz law makes \(b\) a Lie derivation. The curvature equation
is \(K=bA+\tfrac12[A,A]\), so flatness is the Maurer--Cartan equation in
this declared algebra. This is an algebraic Lie bridge, with no physical
symmetry group inferred.

\emph{Evidence scope.} The written theorem applies to the declared
all-degree carrier on any finite poset.
\nolinkurl{code/operator_incidence_dga.py} is an independent rational
reference, with \nolinkurl{code/tests/test_operator_incidence_dga.py}
controls. The reusable Rust owner is
\nolinkurl{omega_homology::restriction_dga}; its executable profile has
at most eight vertices and fiber dimensions at most four, complete
component coverage, and exact rational arithmetic. Nonzero \(D^2\)
controls occur in degrees zero through four on an eight-vertex chain.
\nolinkurl{lean4/AllDegreeCurvature.lean} retains the earlier
assumed-law parity kernel. \nolinkurl{lean4/ConcreteIncidence.lean}
constructs the recursive signed internal deletion, overlapping cup and
covariant derivative over an arbitrary common noncommutative coefficient
ring. It constructs strict-poset chain components and establishes their
intrinsic positive-degree nilpotence, graded Leibniz and curvature
square from those definitions; degree-zero endpoint actions have a
separate concrete square theorem. The varying endpoint-Hom construction
is now faithfully embedded by
\nolinkurl{lean4/HeterogeneousIncidence.lean}, including intrinsic
strict-poset operations and the vertex selector; graded Jacobi remains a
written proof with native controls, outside this Lean replay. The
supplementary reproduction profile and printed axiom dependencies are
recorded in \href{docs/derivations_2026_10_14.md}{the derivation
review}.

\subsubsection{4.1c Faithful heterogeneous endpoint-Hom
transport}\label{c-faithful-heterogeneous-endpoint-hom-transport}

For modules \(V_x\) over a commutative ring, set \(E=\prod_xV_x\) and
let \(i_x:V_x\to E\) and \(p_x:E\to V_x\) be the coordinate injection
and projection. For finite \(P\), \(E\) is also the finite direct sum.
Define \[
L_{xz}(f)=i_x f p_z\in\operatorname{End}(E).
\] The identities \(p_xi_x=I\) and \(p_xi_z=0\) for \(x\ne z\) give \[
p_xL_{xz}(f)i_z=f,\qquad
L_{xy}(f)L_{yz}(g)=L_{xz}(fg).
\] Thus every corner map is injective, addition is preserved, and
internal face deletion commutes with \(L\) because its endpoints are
fixed. Each cup cut has a common pivot, so \(L(f\smile g)=Lf\smile Lg\).
Consequently the already constructed common-ring deletion and covariant
identities transfer faithfully to the actual varying Hom fibers. Strict
subchains remain strict; embedding also commutes with zero extension and
restriction. This establishes intrinsic strict-poset \(b^2=0\) and
\(D^2=[K,-]\) without adding differential laws as assumptions.

Let \(e_x=L_{xx}(I)\). These are orthogonal idempotents. On a strict
triple \(x<y<z\), the vertex selector supported at \(z\) gives
\(L_{xz}(K)e_z-0L_{xz}(K)=L_{xz}(K)\), so a vanishing selected component
forces \(K=0\) by extraction. Degree-zero endpoint square is supplied by
the concrete kernel; the selector identity is proved in the
heterogeneous kernel.

\emph{Scope.} \nolinkurl{HeterogeneousIncidence.lean} establishes these
injection, composition, transport, strict-poset square and detector
identities for arbitrary modules with the declared types. The finite
Rust corner owner is \nolinkurl{omega_homology::block_embedding},
retaining the original carrier identity. The six-term graded Jacobi
expansion in §4.1 is a written mathematical proof and an exact native
control; it is not a new Lean theorem. Neither the embedding nor Jacobi
declares a physically available Lie action.

\subsubsection{4.2 Four-Term Operator Comparison and the
Higher-Coherence Boundary (Theorem
4.2)}\label{four-term-operator-comparison-and-the-higher-coherence-boundary-theorem-4.2}

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Theorem 4.2 --- Four-Term Operator
Comparison.} For declared linear restrictions on \(a\le b\le c\le d\),
\[
r_{b,a}K_{d,c,b}+K_{d,b,a}
=K_{d,c,a}+K_{c,b,a}r_{d,c}.
\] \emph{Proof.} Substitute \(K_{z,y,x}=r_{y,x}r_{z,y}-r_{z,x}\). Both
sides reduce, by associativity, to \(r_{b,a}r_{c,b}r_{d,c}-r_{d,a}\).
This is Theorem 3.6 rearranged. \(\square\)
\end{quote}

All terms are maps \(F(d)\to F(a)\). The identity compares two ways of
accumulating operator defects. It does not supply categories as fibers,
natural transformations as compositor 2-cells, units, or higher
coherence. In particular, \(K_{c,b,a}:F(c)\to F(a)\) need not be an
endomorphism, so an expression \(I+K_{c,b,a}\) is generally not typed.
The following realization adds a specific target 2-category and
admission premises; the four-term identity alone supplies neither.

\emph{Computational verification:}
\nolinkurl{code/tests/test_cohomology_quotient.py::test_operator_cocycle_identity_linear_chain}.

\subsubsection{4.2a A typed observed 2-category and normal lax
functor}\label{a-a-typed-observed-2-category-and-normal-lax-functor}

Declare an object \((V,Q)\) with a vector space and a finite family of
linear questions \(Q:V\to A_Q\). Put \(N_Q=\ker Q\). A 1-cell
\(f:(V,Q)\to(W,R)\) is a linear map satisfying \(fN_Q\subseteq N_R\).
There is exactly one 2-cell \(f\Rightarrow g\) between parallel 1-cells
when \(R(g-f)=0\), and no 2-cell otherwise. Its retained label is
\(\alpha=g-f\). Vertical composition adds differences; the identity
label is zero. For \(\beta:g\Rightarrow g'\) and
\(\alpha:f\Rightarrow f'\), \[
\beta*\alpha=g'f'-gf=g\alpha+\beta f+\beta\alpha.
\] The mixed term is essential. The label is invisible because
\(\alpha\) has image in \(N_R\), \(g'\) preserves that kernel, and
\(\beta f\) is invisible at the final object. This establishes
horizontal closure; omitting the 1-cell kernel condition can expose a
formerly invisible distinction. Matrix associativity gives associative
1-composition; addition and uniqueness give vertical associativity,
units, horizontal associativity and interchange. Hence these objects,
arrows and cells form a specified strict, locally thin 2-category. The
cells are invertible comparisons of declared answers, with no inference
of physically reversible dynamics or a natural transformation between
unspecified fiber categories.

View \(P^{op}\) as a locally discrete 2-category. Give every vertex its
declared \(Q_x\), set \(r_{xx}=I\), require every \(r_{xy}\) to preserve
question kernels, and require \(Q_xK_{xyz}=0\) on every strict triple.
Then the assignments have compositors \[
\phi_{xyz}:r_{xy}r_{yz}\Rightarrow r_{xz},\qquad
\phi_{xyz}=r_{xz}-r_{xy}r_{yz}=-K_{xyz}.
\] Self-edge unit cells have label zero. On a quadruple, both composites
are parallel and have the same label: \[
(r_{xz}-r_{xy}r_{yz})r_{zw}+(r_{xw}-r_{xz}r_{zw})
=r_{xy}(r_{yw}-r_{yz}r_{zw})+(r_{xw}-r_{xy}r_{yw})
=r_{xw}-r_{xy}r_{yz}r_{zw}.
\] Every five-way pentagon commutes because its paths are admitted
parallel cells in a locally thin hom-category. This is a normal lax
functor into the specified target. Since its comparison cells are
invertible, it is also a pseudofunctor into that target. With full
separating questions, a cell exists only for equal operators and these
premises force \(K=0\). With zero questions, all parallel maps compare:
that codiscrete envelope loses all protected distinctions. Intermediate
questions can retain nonzero invisible curvature, as the exact controls
show. A rectangular \(K\) is a difference label with endpoints, never an
untyped \(I+K\). Arbitrary visible curvature is refused.

\emph{Scope.} The construction and complete coherence proof are written
above. \nolinkurl{omega_homology::observed_2category} verifies the
actual carrier identities, 1-cells and every compositor.
\nolinkurl{code/observed_transport.py} independently checks units,
interchange, pentagon and refusals. \texttt{TransportIdentities.lean}
replays the ring comparison kernels; it does not formalize the entire
typed 2-category. This realizes one observer-sensitive comparison
semantics, not all possible higher-cell extensions or native Genesis
dynamics.

\subsubsection{4.3 Exact Primal-Dual Distance-to-Image Certification
(Theorem
4.3)}\label{exact-primal-dual-distance-to-image-certification-theorem-4.3}

Choose bases in the finite operator-cochain spaces and write \(D\) for
the rational matrix of \(\delta_1\). For a rational cochain \(Z\)
(including \(Z=K\)), define \[
D_1(Z)=\min_t\|Z-Dt\|_1,
\] where the norm is the sum of absolute coordinate entries in these
declared bases. This is a distance to a linear image, not a generic
\(H^2\) class or a theorem about nonlinear gauge transformations.

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Theorem 4.3 --- Exact Primal-Dual
Certification.} The primal and dual programs \[
\min_{t,u}\mathbf{1}^Tu\quad\text{subject to}\quad -u\le Z-Dt\le u,
\] \[
\max_\lambda\lambda^TZ\quad\text{subject to}\quad D^T\lambda=0,\quad\|\lambda\|_\infty\le1
\] attain the same rational value. An independently checked feasible
primal-dual pair with equal objectives certifies this optimum.

\emph{Proof.} The primal is feasible at \(t=0,u=|Z|\) and bounded below
by zero. The dual is feasible at zero. Finite linear-programming duality
gives attainment and equal objectives, and rational data admit rational
optimal solutions. Weak duality makes a feasible equal-objective pair a
directly checkable certificate. \(\square\)
\end{quote}

\emph{Computational verification:} \nolinkurl{code/exact_coda_solver.py}
(\texttt{ExactCodaL1Solver}) and
\nolinkurl{code/tests/test_coda_dual_witness.py::test_obstructed_cochain_positive_phi1_zero_gap}.
These tests include arbitrary cochains; a positive certificate for one
cochain does not assert positivity for every curvature cochain. The
certificate establishes the declared finite LP, with no cryptographic
authenticity claim.

\subsubsection{4.4 Conditional Additive Normal Form (Theorem
4.4)}\label{conditional-additive-normal-form-theorem-4.4}

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Theorem 4.4 --- Cover-Preserving
Additive Normal Form.} Suppose \(r\) is declared on all comparable pairs
of a finite poset, with identity maps on self-pairs, and its covering
maps satisfy the path-independence hypothesis of Proposition 2.1a. Let
\(\widehat r\) be their unique strict completion and set
\(A_{c,a}=r_{c,a}-\widehat r_{c,a}\). Then \(r=\widehat r+A\), \(A=0\)
on covers and identities, and \[
\begin{aligned}
K_{c,b,a}={}&\widehat r_{b,a}A_{c,b}+A_{b,a}\widehat r_{c,b}\\
&+A_{b,a}A_{c,b}-A_{c,a}.
\end{aligned}
\] If both \(a\prec b\) and \(b\prec c\) are covering pairs, this
reduces to \(K_{c,b,a}=-A_{c,a}\).

\emph{Proof.} Proposition 2.1a constructs \(\widehat r\) under the
stated hypothesis. Expand
\((\widehat r_{b,a}+A_{b,a})(\widehat r_{c,b}+A_{c,b})-(\widehat r_{c,a}+A_{c,a})\)
and cancel the flat-background terms. The cover-pair specialization sets
both inner corrections to zero. \(\square\)
\end{quote}

This is an additive decomposition; no orthogonality or direct-sum
structure is asserted. The path-independence hypothesis is necessary for
a flat background preserving every cover. On the contractive scalar
diamond \(a\prec x,y\prec d\), the choices \(r_{x,a}=r_{d,x}=1/2\),
\(r_{y,a}=1/3\), and \(r_{d,y}=1/2\) give path products \(1/4\) and
\(1/6\). No such background exists. Selecting a spanning forest cannot
repair the omitted path.

On the longer chain \(a\prec b\prec c\prec d\) with covers \(1/2\),
direct maps \(r_{c,a}=r_{d,b}=1/3\), and \(r_{d,a}=1/10\), the triple
\((a,b,d)\) has \(K_{d,b,a}=1/15\), whereas \(-A_{d,a}=1/40\). The mixed
terms are essential.

\emph{Computational verification:}
\nolinkurl{code/curved_bicomplex.py::decompose_normal_form} refuses
noncommuting cover data. The exact positive, refusal, and longer-triple
tests are in \nolinkurl{code/tests/test_review_boundaries.py}.

\textbf{Declared gauge and rectification boundary
(PO001-GAUGE-RECTIFICATION).} Use the vertexwise change-of-basis group
\(G=\prod_x\operatorname{GL}(V_x)\) of linear automorphisms (bounded
with bounded inverses for Banach fibers), with declared inverses
\(h_x=g_x^{-1}\), acting by \[
r^g_{y,x}=g_xr_{y,x}h_y,\qquad
f^g_{x_0\ldots x_n}=g_{x_0}f_{x_0\ldots x_n}h_{x_n}.
\] These are algebraic basis changes. General linear transformations
need not preserve fixed Banach norms; if contractivity in those norms is
required, restrict to admitted isometries or transport the norms. No
operational availability or unitary interpretation is assumed.

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Theorem 4.4a --- Gauge No-Go and
Unique Flat Cover Extension.} The declared action preserves the product
and intertwines \(b\) and \(D\): \[
(f\smile u)^g=f^g\smile u^g,\qquad
(bf)^g=b(f^g),\qquad
(D_Af)^g=D_{A^g}(f^g),\qquad
K(r^g)_{x,y,z}=g_xK(r)_{x,y,z}h_z.
\] Consequently a gauge orbit contains a flat representative if and only
if the original restriction system is flat. Separately, prescribed cover
maps have a cover-preserving flat extension if and only if every
saturated-chain product with the same endpoints agrees; this extension
is unique, with identities on self-pairs.

\emph{Proof.} In a cup product the adjacent factors \(h_{x_p}g_{x_p}\)
cancel. Internal deletions leave both endpoints unchanged, so \(b\)
commutes with the action. These two facts yield the \(D\) and \(K\)
formulas. Multiplying a zero transformed curvature on the left by
\(h_x\) and on the right by \(g_z\) recovers the original component;
hence zero curvature is invariant. For the extension criterion,
necessity follows by applying functoriality to each saturated chain. For
sufficiency, define each comparable-pair map to be its common
saturated-chain product and identities to be identity maps.
Concatenation of saturated chains establishes composition; generation by
covers yields uniqueness, as in Proposition 2.1a. This compares all
saturated paths, not only selected diamonds. \(\square\)
\end{quote}

The scalar diamond above is an exact obstruction to cover-preserving
flat extension: \(1/4\ne1/6\). Conversely, commuting covers can admit
\(\widehat r\) while the independently declared long-edge maps of \(r\)
make \(K(r)\ne0\). Replacing those long-edge maps by \(\widehat r\)
removes curvature by changing the restriction system. It is not an
invertible gauge transformation of that curved system. The expansion in
Theorem 4.4 retains both mixed terms.

Nor does a norm optimum select a canonical representative. For
\(w=(1,0)\) and repair line \(\operatorname{span}(1,1)\), \[
\|w-t(1,1)\|_1=|1-t|+|t|\ge1,
\] with equality for every \(0\le t\le1\). A distance-to-image
certificate therefore supplies neither a unique repair nor gauge
rectification. The curved algebra also leaves Theorem 3.7 intact: an
ordinary \(H^2\) quotient requires
\(\operatorname{im}\delta_1\subseteq\ker\delta_2\) in the actual chosen
complex. Other gauge actions, noninvertible coarse-grainings, and
physical rectification mechanisms require their own definitions and are
not classified here.

\emph{Evidence scope.}
\nolinkurl{code/tests/test_gauge_rectification.py} independently checks
the declared action, flat extension, path obstruction, mixed terms,
malformed inverses, and nonunique norm minimizers.
\nolinkurl{omega_homology::restriction_dga} checks inverse identities
and returns disagreeing paths rather than admitting incomplete cover
data. The supplementary Lean kernel shows only that invertible endpoint
factors preserve zero; it does not mechanize arbitrary-poset
saturated-path enumeration or physical gauge availability.

\subsubsection{4.5 Prime Triad Descent Soundness and Bounded-Curvature
Routing (Theorem
4.5)}\label{prime-triad-descent-soundness-and-bounded-curvature-routing-theorem-4.5}

Finite operational packet routing across curved posets is governed by
the Omega Engine Algorithm Prime Triad: - \textbf{Algorithm Prime -1:}
Grounding of primitives and carrier honesty. - \textbf{Algorithm Prime
000:} Local covering-edge declaration order (\(a \prec b\)). -
\textbf{Algorithm Prime 001:} Adapter descent soundness verification. -
\textbf{Algorithm Prime 002:} Continue-until-unauthorized control law
with curvature budget \(\kappa \le \kappa_{\max}\).

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Theorem 4.5 --- Prime Triad
Bounded-Curvature Routing Law.} Let a packet \(\pi\) traverse a path
\(\gamma = (x_0 \prec x_1 \prec \cdots \prec x_k)\) in \(P\). Under
Algorithm Prime 002, the packet is authorized to proceed if and only if:
1. Every step is an elementary covering edge (Prime 000). 2. The adapter
map satisfies descent soundness
\(\|r_{x_{i}, x_{i-1}} v - v_{i-1}\| \le \epsilon\) (Prime 001). 3. The
accumulated path curvature does not exceed the declared threshold: \[
   \kappa(\gamma) = \sum_{i=1}^{k-1} \|K_{x_{i+1}, x_i, x_{i-1}}\|_1 \le \kappa_{\max}.
   \] If \(\kappa(\gamma) > \kappa_{\max}\), Prime 002 halts
immediately, revokes transmission authority, and logs a hashed tombstone
in the cemetery DAG.

\emph{Proof.} Immediate from the operational definition of the Prime 002
state machine. The hash-chain checker detects inconsistencies in its
stored receipt fields. It does not authenticate independently supplied
measurements or prevent an actor from recomputing hashes. \(\square\)
\end{quote}

\emph{Computational verification:} Implemented in
\nolinkurl{code/prime_triad_router.py} and tested in
\nolinkurl{code/tests/test_prime_triad_router.py}.

\subsubsection{4.6 DDC Operational Commutator on Poset Lattices (Theorem
4.6)}\label{ddc-operational-commutator-on-poset-lattices-theorem-4.6}

In Discrete Deformation Calculus (DDC), discrete state transitions are
encoded using the 8-letter canonical rune alphabet: \[
\mathcal{A}_{\mathrm{DDC}} = \{E, R, C, I, \Lambda, D, M, T\},
\] representing Expansion (\(E\)), Reduction (\(R\)), Contraction
(\(C\)), Insertion (\(I\)), Lift (\(\Lambda\)), Descent (\(D\)),
Mutation (\(M\)), and Terminal (\(T\)).

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Theorem 4.6 --- DDC Operational
Commutator Theorem.} On an elementary diamond lattice
\(a \prec b_1, b_2 \prec c\), let \(\Lambda_{b_1, a}\) and
\(D_{a, b_1}\) denote the lift and descent operations along the left
branch, and \(\Lambda_{b_2, a}, D_{a, b_2}\) along the right branch. The
operational commutator: \[
\llbracket \Lambda, D \rrbracket = D_{a, b_1} \circ \Lambda_{c, b_1} - D_{a, b_2} \circ \Lambda_{c, b_2}
\] evaluates identically to the diamond holonomy defect
\(K_{c, b_1, a} - K_{c, b_2, a}\). The commutator vanishes if and only
if the diamond is flat.

\emph{Proof.} Expanding the definitions of lift and descent as
restriction and extension maps on poset sections:
\(D_{a, b} \circ \Lambda_{c, b} = r_{b, a} \circ r_{c, b}\). Subtraction
across the two branches gives
\((r_{b_1, a} \circ r_{c, b_1} - r_{c, a}) - (r_{b_2, a} \circ r_{c, b_2} - r_{c, a}) = K_{c, b_1, a} - K_{c, b_2, a}\).
\(\square\)
\end{quote}

\emph{Computational verification:} Implemented in
\texttt{code/ddc\_poset\_trace.py} and tested in
\nolinkurl{code/tests/test_ddc_and_downmap_mutations.py::test_ddc_diamond_commutator_flat_vs_curved}.

\subsubsection{4.7 Distinction Collapse and the Declared Cost-Two Ledger
(Model Consequence
4.7)}\label{distinction-collapse-and-the-declared-cost-two-ledger-model-consequence-4.7}

The finite down-map model declares a set of protected distinction
records and charges \(\mu_1=2\) for each active record whose endpoints
receive the same image.

\begin{quote}
\textbf{{[}MODEL CONSEQUENCE{]} Statement 4.7 --- Declared Ledger
Charge.} If \(m\) active protected records collapse under the supplied
down-map, its ledger entry has \[
\mathrm{loss\_count}=m,\qquad \mathrm{loss\_cost\_mu1}=2m.
\] \emph{Proof.} The implementation counts these records and assigns
their count times the declared cost. \(\square\)
\end{quote}

This convention does not derive \(\|K\|_1\ge2m\) for an independent
operator curvature. The legacy field \texttt{induced\_curvature\_norm}
stores the same declared charge; it is not a second measurement.
\nolinkurl{verify_antimorphic_curvature_lower_bound} checks a separately
supplied value against the charge, so any interpretation as an
operator-norm lower bound needs additional hypotheses and evidence.
Records with different rationales may describe the same endpoint pair;
the charge counts records, not necessarily distinct pairs.

\emph{Computational verification:}
\nolinkurl{code/symbol_game_downmap.py} and
\nolinkurl{code/tests/test_ddc_and_downmap_mutations.py::test_symbol_game_downmap_distinction_collapse_and_loss_ledger}.

\subsubsection{4.7a Flatness does not protect
information}\label{a-flatness-does-not-protect-information}

\begin{quote}
\textbf{{[}PROVEN, EXAMPLE{]} Proposition 4.7a --- Positive Normalized
Flat Loss.} Let every fiber of the three-vertex chain be
\(\mathbb R^3\), and assign every strict comparable pair the map \[
P=\begin{pmatrix}1/2&1/2&0\\1/2&1/2&0\\0&0&1\end{pmatrix}.
\] Then the restriction system is flat, positive,
probability-normalization preserving, and contractive in the induced
\(\ell^1\) norm. Nevertheless, it identifies \(x=e_1\) and \(y=e_2\),
although the protected question \(q(v)=v_1\) has \(q(x)-q(y)=1\).

\emph{Proof.} Direct multiplication gives \(P^2=P\), hence the unique
triple has \(K=P^2-P=0\). Entries are nonnegative and every column sums
to one, so \(P\) preserves the probability simplex and
\(\|P\|_{1\to1}=1\). But \(Px=Py=(1/2,1/2,0)^T\), while \(q(x)=1\) and
\(q(y)=0\). Counting this collapsed protected record gives the declared
charge \(2\), independently of the zero operator norm. \(\square\)
\end{quote}

Consequently, positivity, normalization, contractivity and a positive
lost-record charge cannot imply any strictly positive curvature floor.
The map fails an obligation to preserve \(q\), even though it satisfies
composition flatness. This is the WDP protected-question boundary:
consistency of operations and sufficiency of retained answers are
separate properties. As a supplied quantum example, qubit dephasing also
identifies the two \(\sigma_x\) eigenstates with \(I/2\) and is
idempotent, so using it on each edge again gives \(K=0\). Its projector
Kraus operators certify a completely positive trace-preserving map; this
assumes the qubit carrier and does not derive it from histories.

\subsubsection{4.7b What does give a quantitative curvature
bound}\label{b-what-does-give-a-quantitative-curvature-bound}

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Proposition 4.7b --- Measured Path
Separation.} In declared coordinate bases, let \(B=r_{b,a}r_{c,b}\),
\(R=r_{c,a}\), and \(K=B-R\). Suppose an input difference \(d\) and
output linear question \(\ell\) satisfy \(Rd=0\) and
\(|\ell Bd|\ge\eta>0\). Then \[
\|K\|_{1\to1}\ge\frac{\eta}{\|\ell\|_\infty\|d\|_1},\qquad
\sum_{ij}|K_{ij}|\ge\frac{\eta}{\|\ell\|_\infty\|d\|_\infty}.
\] \emph{Proof.} Since \(Rd=0\), \(|\ell Kd|=|\ell Bd|\ge\eta\). The
triangle inequality bounds this by
\(\|\ell\|_\infty\|Kd\|_1\le\|\ell\|_\infty\|K\|_{1\to1}\|d\|_1\).
Alternatively, expanding the finite sum bounds it by
\(\|\ell\|_\infty\|d\|_\infty\sum_{ij}|K_{ij}|\). Positive separation
makes both denominators positive. Division yields both bounds. The
one-coordinate choice \(B=[\eta/(LV)]\), \(R=[0]\), \(d=[V]\),
\(\ell=[L]\), with \(L,V>0\), attains equality. \(\square\)
\end{quote}

This premise compares two actual paths: one destroys the difference,
while the other retains a measured answer. It is stronger than loss
under a single map. Rescaling \(B\) rescales the measured separation and
curvature together. Repeating a record does not multiply either norm. An
additive entrywise bound \(m\eta\) instead requires \(m\) distinct
coordinates with independently verified \(|K_{ij}|\ge\eta\); a charge
convention supplies neither coordinate disjointness nor separation.

\emph{Evidence scope.} \nolinkurl{omega_functional::loss_curvature}
checks the operators, endpoint shapes, direct collapse and positive
separation, and computes both norms from all entries.
\nolinkurl{verify_triangle_separation} constructs \(B\) from the two
supplied restrictions. Independent controls are
\texttt{code/loss\_curvature.py} and
\nolinkurl{code/tests/test_loss_curvature.py}.
\nolinkurl{lean4/FlatLossAndCurvature.lean} formalizes the explicit
countermodel; it does not formalize the general norm inequalities. The
quantum control is a calculation inside its supplied finite carrier.

\subsubsection{4.7c Minimal linear reports and lawful
transport}\label{c-minimal-linear-reports-and-lawful-transport}

Let \(Q\) be a finite rational question matrix. The rows of the nonzero
RREF matrix \(B\) form a basis of its row space. Select its pivot
columns and let \(S\) inject the corresponding coordinate vectors. Then
\[
BS=I,\quad Q=(QS)B,\quad P=I-SB,\quad \operatorname{im}P=\ker B=\ker Q.
\] Indeed the pivot submatrix of \(B\) is \(I\); expressing each row of
\(Q\) in the row basis yields the decoder identity. The converse
inclusion of row spaces comes from row elimination, giving \(Qx=Qy\) iff
\(Bx=By\). Thus \(B\) realizes \(V/\ker Q\), the coarsest quotient
preserving these answers, of dimension \(\operatorname{rank}Q\). Any
other answer-preserving report must distinguish different \(B\)-classes;
a linear such report has rank at least that of \(Q\). All-zero questions
give a zero-dimensional report, not a division error.

For declared \(T:V\to W\) with source and target bases \(B_s,B_t\), a
report map \(D\) with \(DB_s=B_tT\) exists exactly when \[
B_tTP_s=0.
\] Necessity follows by multiplying the replay identity by \(P_s\). For
sufficiency put \(D=B_tTS_s\) and use \(I=S_sB_s+P_s\). It is unique
because any competing replay multiplied by \(S_s\) equals \(D\). For
composable admitted \(T,U\), uniqueness gives \(D(UT)=D(U)D(T)\).
Original target answers replay as \(Q_tT=(Q_tS_t)D(T)B_s\). By induction
this holds for every composition of admitted maps, so the kernel
condition protects the specified future linear experiments as well as
the current report. Equal dimensions or ranks alone are insufficient:
for \(Q=(1,0)\),
\(T=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)\) exposes
the invisible vector \((0,1)\) and is refused.

This is a precise finite linear instance of WDP operational minimality.
It presupposes the state, scalar and question families. It does not
derive positivity, quantum composition, costs, continuation
availability, physical substance, or all native Genesis histories. A
protected probability experiment may be represented by linear questions
only after its probability carrier and admitted operations are
independently specified. The reusable owner is
\nolinkurl{omega_functional::protected_linear_quotient}; Python uses a
different row basis and obtains the same equivalence classes. The
split-descent Lean kernels assume a checked section and kernel premise;
RREF construction and minimality are written proofs and executed exact
algebra.

\subsubsection{4.7d The actual composed-path error
bound}\label{d-the-actual-composed-path-error-bound}

For endpoint-compatible maps \(A_i,B_i:V_i\to V_{i+1}\), acting
chronologically on columns, write \(A_{>i}=A_{m-1}\cdots A_{i+1}\) and
\(B_{<i}=B_{i-1}\cdots B_0\), with identity empty products. Then \[
A_{m-1}\cdots A_0-B_{m-1}\cdots B_0
=\sum_{i=0}^{m-1}A_{>i}(A_i-B_i)B_{<i}.
\] Replace the rightmost differing factor one at a time, or induct on
\(m\); neighboring intermediate products cancel. For compatible induced
norms, \[
\|A_{m-1}\cdots A_0-B_{m-1}\cdots B_0\|
\le\sum_i\|A_{>i}\|\,\|A_i-B_i\|\,\|B_{<i}\|.
\] This follows from the triangle inequality and submultiplicativity and
bounds the final answer discrepancy by the displayed quantity times
\(\|v\|\). The Rust owner \nolinkurl{omega_functional::path_error}
retains both actual paths, computes each term, replays the residual, and
measures the induced \(\ell^1\) norms of the prefix and suffix products.
A sum of local errors is valid without weights only under independently
established contractivity. The scalar pair \((A_0,B_0)=(1,0)\) followed
by \((100,100)\) has local total error 1 and endpoint error 100. For all
\(A_i=2,B_i=1\), the weighted bound is exactly \(2^m-1\), so its
coefficients cannot be uniformly decreased.
\texttt{TransportIdentities.lean} formalizes the arbitrary finite
ring-word expansion; the norm theorem is written, with exact native and
Python controls. No numerical error certificate grants operational
admission or authenticates a declared price. Full native DDC/history
transport remains a separate goal.

\subsubsection{4.8 Simplicial Face-Poset Operator Cocycle (Theorem
4.8)}\label{simplicial-face-poset-operator-cocycle-theorem-4.8}

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Theorem 4.8 --- Face-Poset Operator
Identity.} Let \(\mathcal P(T)\) be the finite face-inclusion poset of a
simplicial complex, equipped with declared linear restrictions on
comparable faces. Its composition curvature satisfies \(\delta_2K=0\) on
every four-face chain.

\emph{Proof.} Apply Theorem 3.6 to this finite poset. No metric or
rotation-group assumption is needed. \(\square\)
\end{quote}

The module's Regge terminology is a model interpretation. Its rational
matrix fixtures need not lie in \(\mathrm{SO}(n)\); they contain no
metric edge lengths or dihedral angles. A separately specified ordered
loop product \(W\) has defect \(W-I\), which is not automatically the
comparable-triple defect \(r_{b,a}r_{c,b}-r_{c,a}\). Deriving a Regge
deficit-angle formula or a geometric Bianchi identity requires a
geometric connection and a proved identification; neither follows from
these fixtures.

\emph{Computational verification:}
\nolinkurl{code/tests/test_regge_face_poset.py::test_regge_bianchi_identity_across_dimensions}
verifies this operator identity on the declared face-poset examples.

\subsubsection{4.9 Bell Contextuality and Global Probability Extension
(Theorem
4.9)}\label{bell-contextuality-and-global-probability-extension-theorem-4.9}

In the Abramsky--Brandenburger framework, noncontextuality concerns a
global probability model whose marginals reproduce the observed
contexts. It is distinct from functoriality of marginalization maps.

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Theorem 4.9 --- Finite Gluing
Criterion.} Let \(e\) stack the four normalized Bell--CHSH context
distributions, let \(M_{\mathrm{glue}}\) map a distribution on the 16
deterministic assignments to those marginals, and let \(\Delta_{16}\)
denote the nonnegative normalized simplex. Define \[
\Gamma_{\mathrm{context}}(e)=\min_{p\in\Delta_{16}}\|e-M_{\mathrm{glue}}p\|_1.
\] Then \(\Gamma_{\mathrm{context}}(e)=0\) if and only if such a global
probability extension exists. The marginal restriction system itself is
flat, including when \(e\) is a contextual PR box.

\emph{Proof.} The simplex is compact, so the continuous objective
attains its minimum. Its value is zero exactly when all marginal
coordinates agree. Composition of marginalization equals marginalization
to the smaller context, independently of \(e\), so the operator
curvature is zero. \(\square\)
\end{quote}

The exact finite LP gives \(\Gamma_{\mathrm{context}}=2\) and CHSH value
\(S=4\) for the PR box, with zero primal-dual gap. Deterministic local
models have distance zero. The stacked four-context \(L_1\)
normalization is essential: this quantity is not \(\|K\|_1\) and is not
the distance \(D_1\) of §4.3. Tests of the PR/white-noise family at
rational parameters do not constitute a certificate for an arbitrary
irrational quantum model. The algebraic number in §4.10 is enclosed
separately.

\emph{Computational verification:}
\nolinkurl{code/tests/test_quantum_sheaf_contextuality.py::test_pr_box_maximal_contextuality}
and
\nolinkurl{code/tests/test_review_boundaries.py::test_flat_bell_restrictions_do_not_imply_global_probability_extension}.

\subsubsection{4.10 Exact Enclosure of an Algebraic Number (Example
4.10)}\label{exact-enclosure-of-an-algebraic-number-example-4.10}

\begin{quote}
\textbf{{[}PROVEN, EXAMPLE{]} Statement 4.10 --- Rational Enclosure.}
For the algebraic number \(q=2(\sqrt2-1)\), \[
\frac{828}{1000}<q<\frac{829}{1000},\qquad U-L=\frac1{1000}.
\] \emph{Proof.} Both \(1+L/2\) and \(1+U/2\) are positive, and exact
rational squaring gives \[
(1+L/2)^2=\frac{499849}{250000}<2
<\frac{8003241}{4000000}=(1+U/2)^2.
\] Monotonicity of squaring on positive reals yields the enclosure.
\(\square\)
\end{quote}

This establishes an enclosure for this algebraic expression. It does not
identify it with a computed operator curvature, execute an
irrational-input Bell LP, or provide an algorithm for arbitrary
transcendental inputs without an effective representation.

\emph{Computational verification:}
\nolinkurl{code/tests/test_review_boundaries.py::test_algebraic_contextuality_rational_enclosure}
includes a shifted-endpoint negative control.

\subsubsection{4.10a Metric-bound dihedral and deficit
enclosures}\label{a-metric-bound-dihedral-and-deficit-enclosures}

Fix a triangle hinge and a distinct cyclic link of
\(m\in\{3,\ldots,16\}\) vertices. Consecutive link vertices and the
hinge specify the incident 4-simplices. Supply exactly one rational
squared length for every edge used by these simplices; shared faces
therefore inherit the same metric. Each simplex must have a
positive-definite Euclidean Gram matrix. These are finite local metric
and gluing data, without a global spacetime or a comparison to an
arbitrary supplied holonomy word.

Using one hinge vertex as origin, form the \(4\times4\) rational Gram
matrix \[
G_{ij}=(s_{0i}+s_{0j}-s_{ij})/2.
\] Positive leading principal minors certify positive definiteness.
Separate the two tangent hinge directions from the two opposite vertices
and take the Schur complement. Write its entries as \(a,b,c\), with
\(a,b>0\) and \(d=ab-c^2>0\). The interior dihedral angle is \[
\theta=\begin{cases}
\arctan(\sqrt d/c),&c>0,\\
\pi/2,&c=0,\\
\pi-\arctan(\sqrt d/(-c)),&c<0.
\end{cases}
\] This follows by orthogonally removing the hinge-tangent components:
the remaining normal-plane vectors have dot product \(c\), squared norms
\(a,b\), and unsigned parallelogram area \(\sqrt d\). The branch is the
interior angle in \((0,\pi)\).

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Proposition 4.10a --- Certified Finite
Geometric Enclosure.} For these effective inputs, the following rational
procedures enclose each specified dihedral angle and the deficit
\(\delta=2\pi-\sum_i\theta_i\). Each accepted result has width at most
its positive rational request \(\varepsilon\). Unsupported inputs and
exhausted arithmetic budgets receive a refusal, not a sign verdict.

\emph{Proof.} For \(q\ge0\), choose \(b\) with \(2^{-b}\le\varepsilon\)
and let \(k=\lfloor\sqrt{\lfloor q2^{2b}\rfloor}\rfloor\). Then
\(k^2\le q2^{2b}<(k+1)^2\). Thus \([k/2^b,(k+1)/2^b]\) encloses
\(\sqrt q\) with the required width; rational square roots may be
returned exactly.

For \(0\le x\le1/2\), integrate the finite geometric identity for
\(1/(1+t^2)\) to obtain \[
\arctan x=\sum_{k=0}^{N-1}\frac{(-1)^kx^{2k+1}}{2k+1}
+(-1)^N\int_0^x\frac{t^{2N}}{1+t^2}\,dt.
\] The integral lies between zero and \(x^{2N+1}/(2N+1)\le4^{-N}\). The
sum and its signed next-term endpoint therefore enclose the answer.
Oddness handles negative inputs. For \(1/2<x\le1\), use
\[\arctan x=\arctan(1/2)+\arctan\frac{x-1/2}{1+x/2},\] whose second
argument lies in \([0,1/3]\). For \(x>1\), use
\(\arctan x=\pi/2-\arctan(1/x)\).

Machin's identity \(\pi=16\arctan(1/5)-4\arctan(1/239)\) supplies a
rational enclosure of \(\pi\). To check the identity, successive
tangent-doubling gives \(5/12\) and \(120/119\); subtracting the angle
with tangent \(1/239\) yields tangent one. The angle
\(4\arctan(1/5)-\arctan(1/239)\) lies in \((0,\pi/2)\), so it equals
\(\pi/4\). The elementary bounds \(x-x^3/3\le\arctan x\le x\) establish
the required branch. Budget each arctangent width at \(\varepsilon/20\)
to obtain a \(\pi\) interval of width at most \(\varepsilon\).

For \(c\ne0\), set \(t=\varepsilon/4\) and enclose \(\sqrt d\) with
width at most \(|c|t\). Evaluate arctangent at both rational endpoints
divided by \(|c|\), each with width at most \(t\). Monotonicity and
\(|\arctan u-\arctan v|\le|u-v|\) bound the combined width by \(3t\).
The obtuse branch adds a \(\pi\) interval of width at most \(t\). The
right-angle branch uses \(\pi/2\). Finally, for a star, request each
angle and \(\pi\) to width \(\varepsilon/(m+2)\). Rational interval
subtraction gives total width at most \(\varepsilon\). \(\square\)
\end{quote}

The implementation profile checks positive denominators and at most
1,024 numerator/denominator bits, permits 1,024 series terms and 2,048
dyadic bits, and refuses an intermediate argument exceeding its profile.
For accepted scalar input requests, \(\varepsilon\ge2^{-1024}\); all
series sub-budgets need fewer than 1,024 terms, and dyadic refinement
needs at most 1,024 bits.

A simple geometry class with guaranteed resource termination has integer
squared lengths between \(1\) and \(2^{16}\), positive Gram matrices,
and \(0<\varepsilon\le1\) with numerator and denominator at most 64
bits. The hinge tangent determinant numerator is a positive integer at
most \(2^{34}\). Schur entries have a common denominator at most
\(2^{35}\), absolute value at most \(2^{16}\), and nonzero
\(|c|\ge2^{-35}\). Including the star error budget needs fewer than 110
dyadic bits. The discriminant and arctangent endpoint numerators and
denominators consequently stay below 1,024 bits. More general rational
metric inputs are evaluated when their intermediates fit the declared
profile; validity of a geometry alone is not a promise to bypass
resource refusals.

\emph{Independent reference.} \nolinkurl{code/certified_geometry.py}
uses bisection for square roots and a different positive series: \[
\arctan x=\frac{x}{1+x^2}\sum_{k\ge0}c_kz^k,\quad
z=\frac{x^2}{1+x^2},\quad c_0=1,\quad c_k=\frac{2k}{2k+1}c_{k-1}.
\] For \(0\le x\le1\), expand the integral
\(x\int_0^1(1+x^2t^2)^{-1}\,dt\) in powers of \(z(1-t^2)\). Integration
by parts gives these coefficients, with \(0<c_k\le1\); the tail after
\(N\) terms is at most \(xz^N\). The reference obtains \(\pi\) from
\(4\arctan1\), independently of Machin's identity, and uses SymPy
determinants and inversion rather than the native Gaussian routine.

\subsubsection{4.10b A sign verdict needs separation
evidence}\label{b-a-sign-verdict-needs-separation-evidence}

An interval \([L,U]\) with \(L>0\) certifies \(\delta\ge L>0\); one with
\(U<0\) certifies \(\delta\le U<0\). These endpoints are verified
separation evidence computed from the metric. An interval containing
zero returns \texttt{ContainsZero} and terminates without a nonvanishing
claim. Refinement may be repeated, but no bound ensures zero exclusion
on flat inputs. If a separate proof establishes \(|\delta|\ge\sigma>0\),
any containing interval of width less than \(\sigma\) must exclude zero.
An unverified caller assertion of separation is insufficient.

Regular 4-simplices give \(\cos\theta=1/4\): three- and four-sector
stars have positive deficits, while five- and six-sector stars have
negative deficits. Four orthogonal sectors have \(\theta=\pi/2\) and
zero deficit, retained by the interval sign classifier. These are
controls within the declared input class. They do not identify geometric
\(\delta\) with comparable-triple operator \(K\), nor prove an
unrestricted geometry or quantum theorem.

\emph{Evidence scope.} Reusable scalar enclosures belong to
\nolinkurl{omega_number_theory::certified_angles}, reusing
\texttt{omega\_kernel::interval} and the existing integer square root.
Metric extraction and the source-bound closed-star report belong to
\nolinkurl{omega_general_relativity::certified_dihedral}, reusing
\nolinkurl{linear_algebra::regge_exact}. Focused native and independent
Python results are recorded in
\href{docs/loss_incidence_angles_2026_10_14.md}{the current derivation
review}. Containment and stopping are written mathematical proofs; no
Lean proof of the transcendental estimates is claimed.

\subsubsection{4.10c Metric hinge transport and its exact
observation}\label{c-metric-hinge-transport-and-its-exact-observation}

A Euclidean metric hinge star from §4.10a supplies its cyclic sectors
and positive normal Gram data \((a_i,b_i,c_i)\). In each hinge-adapted
oriented orthonormal frame the consecutive normal rays have interior
angle \(\theta_i\), with \[
\cos\theta_i=\frac{c_i}{\sqrt{a_ib_i}},\qquad
\sin\theta_i=\frac{\sqrt{a_ib_i-c_i^2}}{\sqrt{a_ib_i}}>0.
\] Declare face gluing that fixes the identified hinge tangent plane and
changes normal coordinates by \(R(-\theta_i)\). This is the oriented
unfolding connection of the piecewise Euclidean star: the metric
determines each angle, while the common hinge identification, cyclic
orientation and adapted frames are additional declared data. The links
are \(H_i=\operatorname{diag}(I_2,R(-\theta_i))\). Their chronological
loop is \[
W=H_{m-1}\cdots H_0
=\operatorname{diag}(I_2,R(-\sum_i\theta_i))
=\operatorname{diag}(I_2,R(\delta)),\quad
\delta=2\pi-\sum_i\theta_i.
\] Rotations add their angles; \(2\pi\) periodicity yields the last
equality. Reversing the cyclic path reverses order and inverts each
link, giving \(W^{-1}\). At local frame changes \(g_i\in SO(4)\) the
links become \(H_i'=g_{i+1}H_ig_i^{-1}\), with \(g_m=g_0\). Telescoping
gives the loop at a specified common basepoint \(b\) as
\(W_b'=g_bW_bg_b^{-1}\). Products at different basepoints must be
compared by their connecting transport, not silently multiplied as if
their frames agreed.

The exact Rust class accepts precisely stars for which these normal
cosines and sines are rational; it tests rational square roots of their
squares, including the sign of \(c_i\), and refuses other algebraic
rotations. Its metric angle intervals remain valid beyond this class. A
declared triangle observation sets its early map to \(H_0\), late map to
\(H_{m-1}\cdots H_1\) and direct map to \(I\) after closed
endpoint-frame identification. Only for this explicit observation does
\(K=W-I\). It is not an identification for arbitrary posets.

Two countermodels fix the interpretation. Three orthogonal sectors have
\(\delta=\pi/2\) and \(W\ne I\); an explicit four-vertex operator
extension still satisfies the nonempty quadruple identity \(DK=0\). Thus
additive Bianchi alone does not force this ordered metric loop to close.
Eight orthogonal sectors have \(\delta=-2\pi\) yet \(W=I\). Thus even
this metric correspondence loses the unwrapped deficit unless
winding/branch information is retained. No Lorentzian, global spacetime,
arbitrary algebraic rotation or quantum physical reconstruction is
claimed. Metric, oriented connection, basepoint, observation and
operational availability remain separate premises. The owner is
\nolinkurl{omega_general_relativity::metric_hinge_transport}; its forged
frame and metric controls independently revalidate public matrix inputs.

\subsubsection{4.11 Exact Non-Abelian Gauge Holonomies on 4D Simplicial
Complexes (Theorem
4.11)}\label{exact-non-abelian-gauge-holonomies-on-4d-simplicial-complexes-theorem-4.11}

The following finite matrix construction studies non-abelian ordered
holonomies. It supplies exact algebraic fixtures; it makes no claim of
novelty over all prior discrete gauge formulations or of a physical
spacetime reconstruction.

We implement exact discrete non-abelian gauge group representations over
the cyclotomic field \(\mathbb{Q}(\zeta_8)\), where
\(\zeta_8 = e^{2\pi i / 8} = \frac{1+i}{\sqrt{2}}\). Because
\(\sqrt{2} = \zeta_8 - \zeta_8^3\) and \(i = \zeta_8^2\), the field
\(\mathbb{Q}(\zeta_8) \cong \mathbb{Q}[x] / \langle x^4 + 1 \rangle\)
furnishes an exact 4-dimensional rational vector space containing all
roots needed for the quaternion group \(Q_8 \subset \mathrm{SU}(2)\),
the binary tetrahedral group \(2T \subset \mathrm{SU}(2)\), the standard
single-qubit Clifford \(+ T\) group \(\langle H, T \rangle\), and exact
4D spacetime rotations in \(\mathrm{SO}(4)\) via the canonical
double-cover epimorphism
\(\mathrm{Spin}(4) \cong \mathrm{SU}(2) \times \mathrm{SU}(2) \to \mathrm{SO}(4)\)
acting by quaternion conjugation \(q \mapsto U_L q U_R^\dagger\).

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Theorem 4.11 --- Exact Non-Abelian 4D
Simplicial Gauge Holonomy.} Let \(\Delta_4\) be a 4-dimensional
simplicial complex and let \(h = \sigma^2\) be a 2-dimensional
triangular hinge shared by a cyclic star of \(m\) 4-simplices
\((\sigma^4_0, \sigma^4_1, \dots, \sigma^4_{m-1})\). Assigning exact
unitary link holonomies \(U_e \in \mathcal{U}_n(\mathbb{Q}(\zeta_8))\)
to directed dual edges connecting adjacent 4-simplices around \(h\): 1.
\textbf{Path-Ordered Wilson Holonomy:} The hinge holonomy
\(W(h) = \mathcal{P} \prod_{i=0}^{m-1} U_{\sigma^4_i, \sigma^4_{i+1}}\)
is strictly unitary (\(W(h)^\dagger W(h) = I\)) and evaluated in exact
rational arithmetic over \(\mathbb{Q}(\zeta_8)\). 2. \textbf{Curvature
Defect Operator:} The simplicial non-abelian curvature defect
\(K(h) = W(h) - I\) vanishes (\(K(h) = 0\)) if and only if the dual
connection around the hinge is gauge-flat. 3. \textbf{Gauge Covariance
\& Trace Invariance:} Under local discrete gauge transformations
\(U_{ij} \mapsto \Omega_i U_{ij} \Omega_j^\dagger\) with
\(\Omega_i \in \mathcal{U}_n(\mathbb{Q}(\zeta_8))\), the Wilson holonomy
transforms by conjugation
\(W(h) \mapsto \Omega_0 W(h) \Omega_0^\dagger\), ensuring that the
normalized Wilson loop trace \(\frac{1}{n}\operatorname{Tr}(W(h))\) is
strictly gauge-invariant in \(\mathbb{Q}(\zeta_8)\). 4.
\textbf{Quaternion \(\mathrm{SO}(4)\) Action:} For any pair of
\(\mathrm{SU}(2)\) holonomies \((U_L, U_R)\) over
\(\mathbb{Q}(\zeta_8)\), the induced map on
\(\mathbb{R}^4 \cong \mathbb{H}\) produces an exact orthogonal matrix
\(R \in \mathrm{SO}(4) \cap \mathcal{M}_4(\mathbb{Q}(\sqrt{2}))\)
satisfying \(R^T R = I_4\) and \(\det(R) = +1\) with zero rounding
error.

\emph{Proof.} Exact polynomial arithmetic in
\(\mathbb{Q}[x]/\langle x^4+1 \rangle\) satisfies the ring and field
axioms without rounding error. Dual basis inversion and unitarity are
certified by exact conjugate transposition. Gauge covariance follows
from the cyclic cancellation \(\Omega_i^\dagger \Omega_i = I\) in the
path-ordered product. The quaternion action gives the standard
double-cover homomorphism to \(\mathrm{SO}(4)\) in the \(\{1,i,j,k\}\)
basis; \((-I,-I)\) acts trivially, so this is not an injective
embedding. \(\square\)
\end{quote}

\emph{Computational verification:} Implemented in
\texttt{code/cyclotomic\_gauge.py} and tested in
\nolinkurl{code/tests/test_cyclotomic_gauge_4d.py}.

\begin{quote}
\textbf{{[}PROVEN, CONDITIONAL{]} Corollary 4.11a --- Discrete
Non-Abelian Bianchi Identity on 4-Simplices.} On any 4-simplex
\(\sigma^4 = (v_0, v_1, v_2, v_3, v_4)\) with unitary link variables
\(U_{uv} \in \mathcal{U}_n(\mathbb{Q}(\zeta_8))\) assigned to its 10
edges: 1. \textbf{Ordered Tetrahedral Product Identity:} For each 3-cell
(tetrahedron) \(\tau = (v_0, v_1, v_2, v_3) \subset \partial \sigma^4\)
with basepoint \(v_0\), the ordered product of the three meeting face
holonomies \(W_1 = W(v_0, v_3, v_1)\), \(W_2 = W(v_0, v_2, v_3)\),
\(W_3 = W(v_0, v_1, v_2)\) and the basepoint-transported opposite face
holonomy
\(W_{\text{opp}, 0} = U_{v_1, v_0} W(v_1, v_2, v_3) U_{v_0, v_1}\)
closes to identity identically: \[
   \mathcal{B}(\tau, v_0) = W_1 \cdot W_2 \cdot W_3 \cdot W_{\text{opp}, 0}^\dagger = I_n.
   \] 2. \textbf{Boundary 4-Simplex Bianchi Closure:} Transporting all 5
tetrahedral Bianchi operators to a common basepoint \(v_0\) via link
variables, the boundary product over \(\partial \sigma^4\) satisfies: \[
   \mathcal{B}(\partial \sigma^4) = \prod_{p=0}^4 \mathcal{B}_0(\tau_p) = I_n,
   \] with zero curvature defect in exact cyclotomic arithmetic over
\(\mathbb{Q}(\zeta_8)\) for arbitrary non-abelian connections (including
\(Q_8\), \(2T\), and \(\mathrm{SO}(4)\)). 3. \textbf{Fixture Mutation
Sensitivity:} Selected noncommuting fixtures produce a nonzero residual
after an orientation, order, or link-consistency mutation. This is a
finite test result, not an unrestricted claim: an identity face loop or
commuting face holonomies can make such a mutation invisible.

\emph{Proof.} With the declared orientation and multiplication order,
cancellation of inverse links gives \(W_1W_2W_3=W_{\mathrm{opp},0}\), so
multiplication by \(W_{\mathrm{opp},0}^\dagger\) gives identity.
Conjugating each identity to the common basepoint and multiplying the
five identities gives the boundary statement. This latter product is a
consequence of the tetrahedral identities, not an independent
higher-coherence theorem. The additive residual
\(F_1+F_2+F_3-F_{\mathrm{opp},0}\) need not vanish; the exact identity
is multiplicative. \(\square\)
\end{quote}

\emph{Computational verification:} Implemented in
\texttt{code/cyclotomic\_gauge.py} (\texttt{FourSimplexGaugeSystem}) and
tested in \nolinkurl{code/tests/test_cyclotomic_gauge_4d.py} (24 passing
unit and adversarial mutation tests).

\begin{center}\rule{0.5\linewidth}{0.5pt}\end{center}

\subsection{5. Discussion and Structural
Comparison}\label{discussion-and-structural-comparison}

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 6\tabcolsep) * \real{0.2500}}
  >{\raggedright\arraybackslash}p{(\linewidth - 6\tabcolsep) * \real{0.2500}}
  >{\raggedright\arraybackslash}p{(\linewidth - 6\tabcolsep) * \real{0.2500}}
  >{\raggedright\arraybackslash}p{(\linewidth - 6\tabcolsep) * \real{0.2500}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Property
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Path A
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Path B
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Finite extensions (Path C)
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
Input & Cover maps with path-independent saturated chains & Declared
comparable-pair maps & Declared maps, bases, and model-specific data \\
Output & Unique strict presheaf & Composition defect \(K\) & Conditional
additive normal form; finite LP certificates; routing traces \\
Differential & \(d_1d_0=0\) & \(d_1d_0s=K(s)\) & \(\delta_2K=0\) and the
stated curvature residual for \(\delta_2\delta_1\) \\
Categorical status & Strict 1-categorical interface & No generic \(H^2\)
quotient & All-degree strict-chain curved algebra; full lax 2-presheaf
remains open \\
Diagnostics & Flatness under the cover hypothesis & Local compatibility
can coexist with nonzero \(K\) & Distance-to-image, probability-gluing
distance, and ledger charges have separate definitions \\
\end{longtable}

\subsection{6. Scope and Open
Obligations}\label{scope-and-open-obligations}

The claims concern finite posets, specified linear maps, and the stated
finite matrix and LP models. They do not establish physical dynamics,
infinite-poset limits, observer-independent norms, or higher cohomology.
A dual LP certificate does not repair the missing inclusion
\(\operatorname{im}\delta_1\subseteq\ker\delta_2\) and cannot promote a
non-flat system to a generic \(H^2\) class.

The five connected derivations now supply faithful heterogeneous-fiber
Lean transport, a specified observed 2-category and normal lax functor,
a metric hinge-holonomy correspondence for the exact rational rotation
class, a minimal protected linear report with unique lawful transport,
and sharp weighted path-error bounds. Their current scopes and
executions are recorded in
\href{docs/five_connected_derivations_2026_10_14.md}{the five-derivation
supplement}. Graded Jacobi remains written and native rather than
formally replayed; the typed 2-category is not wholly Lean-formalized.
General geometric connections and algebraic/Lorentzian extensions remain
open. The full native Genesis/DDC correspondence is blocked on
preservation/reflection, continuations, prices and availability. Section
4.4 classifies only the declared vertexwise invertible basis-change
action. Operator flatness, loss of information and Bell positive gluing
remain distinct; none forces a quantum carrier or identifies physical
substance.

\subsection{Appendix A: Mechanism
Inventory}\label{appendix-a-mechanism-inventory}

The CODA terms below name programme roles. Their mathematical content is
limited to the stated definitions and hypotheses.

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Slot
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Value
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
Primitive differences & Cover-edge section differences; payload
distinctions; declared protected distinction records. \\
Carriers / structure & Finite posets, linear fibers, comparable-pair
maps, finite face posets, and Bell measurement contexts. \\
Cochain sequence & Section-valued \(C^0,C^1,C^2,C^3\) and the specified
operator-cochain spaces. Non-flat operators need not form a complex. \\
Coboundary maps & The declared \(d_0,d_1,d_2\) and
\(\delta_1,\delta_2\), with the identities of §3 and §4.1. \\
Zero relation & Operator flatness \(K=0\); separately, equal payloads
and zero diamond path difference. \\
Licensed repairs & Unique strict completion under path independence;
conditional additive normal form; finite rational distance-to-image
optimization. \\
Quotient / Q1 & Payload quotient only when its classifier descends. No
generic non-flat cohomology quotient is constructed. \\
Residuals & Composition curvature; section-valued degree-3 boundary;
operator differential residual; separately declared ledger charge
\(2m\). \\
Witnesses & Exact Python fixtures and primal-dual pairs; selected
current Lean elaboration and declaration-specific axiom output;
historical manifests remain separate. \\
Observers / profiles & Section and payload evaluators, declared
coordinate norms, probability-gluing LP, and finite routing profile. \\
Anomalons & Residual native-history, general geometric, graded-Jacobi
formalization and physical reconstruction obligations; exact
counterexamples prevent stronger promotion. \\
Completion law & Strict chain composition under the cover hypothesis;
\(d_1d_0s=K(s)\); \(\delta_2K=0\). \\
Terminal / route & Choose Path A under its hypothesis or record Path B
defects; then apply each finite extension under its own hypotheses.
Evidence is claim-specific. \\
Authority status & None. These mathematical and model statements carry
no operational or institutional authority. \\
\end{longtable}

\begin{center}\rule{0.5\linewidth}{0.5pt}\end{center}

\subsection{Appendix B: Claim-Type
Ledger}\label{appendix-b-claim-type-ledger}

The IDs match both companion ledgers. Prose statements, finite tests and
the selected current Lean replay have distinct scopes. Historical source
presence does not certify a current whole-package build.

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 8\tabcolsep) * \real{0.2000}}
  >{\raggedright\arraybackslash}p{(\linewidth - 8\tabcolsep) * \real{0.2000}}
  >{\raggedright\arraybackslash}p{(\linewidth - 8\tabcolsep) * \real{0.2000}}
  >{\raggedright\arraybackslash}p{(\linewidth - 8\tabcolsep) * \real{0.2000}}
  >{\raggedright\arraybackslash}p{(\linewidth - 8\tabcolsep) * \real{0.2000}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
\#
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
ID
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Claim
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Type
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Evidence / scope
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
1 & PO001-C01 & Definition 2.1: Functorial Banach Presheaf &
\texttt{{[}DEFINITION{]}} & §2.1; definitional; not applicable. \\
2 & PO001-C02 & Proposition 2.1a: Strict Completion from Covering Edges
& \texttt{{[}PROVEN,\ CONDITIONAL{]}} & §2.1; prose proof; lean source
present not replayed. \\
3 & PO001-C03 & Lemma 2.2: Diamond Path-Independence &
\texttt{{[}PROVEN,\ CONDITIONAL{]}} & §2.2; prose proof; lean source
present not replayed. \\
4 & PO001-C04 & Proposition 2.3: Categorical Interface Unlock &
\texttt{{[}STANDARD,\ CONDITIONAL{]}} & §2.3; standard theory; not
applicable. \\
5 & PO001-C05 & Definition 3.1: Composition Curvature Operator &
\texttt{{[}DEFINITION{]}} & §3.1; definitional; lean source present not
replayed. \\
6 & PO001-C06 & Theorem 3.2: Coboundary-Curvature Identity d1 d0 = K &
\texttt{{[}PROVEN,\ CONDITIONAL{]}} & §3.2; prose proof; lean source
present not replayed. \\
7 & PO001-C07 & Corollary 3.3: Flat Locus Equivalence &
\texttt{{[}PROVEN,\ CONDITIONAL{]}} & §3.2; prose proof; lean source
present not replayed. \\
8 & PO001-C08 & Scalar Diamond Curvature Witness &
\texttt{{[}PROVEN,\ EXAMPLE{]}} & §2.2; exact calculation; lean source
present not replayed. \\
9 & PO001-C09 & Theorem 3.4: Finite d2 K Boundary Formula &
\texttt{{[}PROVEN,\ CONDITIONAL{]}} & §3.3; prose proof; lean source
present not replayed. \\
10 & PO001-C10 & Theorem 3.5: Payload-Curvature LGGR Boundary &
\texttt{{[}PROVEN,\ CONDITIONAL{]}} & §3.4; prose proof; lean source
present not replayed. \\
11 & PO001-C11 & Theorem 3.6: Unconditional Operator Cocycle Identity &
\texttt{{[}PROVEN,\ CONDITIONAL{]}} & §3.5; prose proof; lean source
present not replayed. \\
12 & PO001-C12 & Theorem 3.7: Generic H\^{}2 Quotient Obstruction &
\texttt{{[}PROVEN,\ EXAMPLE{]}} & §3.5; exact calculation; finite python
fixtures. \\
13 & PO001-C13 & Curvature Cochain Interpretation &
\texttt{{[}INTERPRETIVE{]}} & §3.1, §5, §3.5; discursive; not
applicable. \\
14 & PO001-C14 & Scope Fences & \texttt{{[}SCOPE\ FENCE{]}} & §6;
axiomatic negative; not applicable. \\
15 & PO001-C15 & Open H\^{}2 Promotion & \texttt{{[}OPEN{]}} & §3.5, §6;
open; not mechanized. \\
16 & PO001-C16 & Theorem 4.1: Curved Differential Derivation Identity &
\texttt{{[}PROVEN,\ CONDITIONAL{]}} & §4.1, §4.1a--b; written all-degree
proof; faithful varying-Hom poset Lean transport; graded Jacobi
written/native; bounded exact controls. \\
17 & PO001-C17 & Theorem 4.2: Four-Term Operator Comparison &
\texttt{{[}PROVEN,\ CONDITIONAL{]}} & §4.2--a; written observed
2-category, units and pentagon; ring kernels and exact controls. \\
18 & PO001-C18 & Theorem 4.3: Exact Primal-Dual Distance-to-Image
Certification & \texttt{{[}PROVEN,\ CONDITIONAL{]}} & §4.3; prose proof;
finite python fixtures. \\
19 & PO001-C19 & Theorem 4.4: Cover-Preserving Additive Normal Form &
\texttt{{[}PROVEN,\ CONDITIONAL{]}} & §4.4; prose proof; finite python
fixtures. \\
20 & PO001-C20 & Theorem 4.5: Prime Triad Bounded-Curvature Routing Law
& \texttt{{[}PROVEN,\ CONDITIONAL{]}} & §4.5; prose proof; finite python
fixtures. \\
21 & PO001-C21 & Theorem 4.6: DDC Operational Commutator on Poset
Lattices & \texttt{{[}PROVEN,\ CONDITIONAL{]}} & §4.6; prose proof;
finite python fixtures. \\
22 & PO001-C22 & Statement 4.7: Declared Cost-Two Ledger Charge &
\texttt{{[}MODEL\ CONSEQUENCE{]}} & §4.7--d; declared charge, flat-loss
refutation, protected linear quotient and sharp weighted path bounds. \\
23 & PO001-C23 & Theorem 4.8: Simplicial Face-Poset Operator Cocycle &
\texttt{{[}PROVEN,\ CONDITIONAL{]}} & §4.8; prose proof; finite python
fixtures. \\
24 & PO001-C24 & Theorem 4.9: Bell Global Probability Gluing Criterion &
\texttt{{[}PROVEN,\ CONDITIONAL{]}} & §4.9; prose proof; finite python
fixtures. \\
25 & PO001-C25 & Example 4.10: Rational Enclosure of an Algebraic Number
& \texttt{{[}PROVEN,\ EXAMPLE{]}} & §4.10--c; metric angle enclosures,
rational normal transport and branch countermodel. \\
26 & PO001-C26 & Theorem 4.11: Exact Non-Abelian 4D Simplicial Gauge
Holonomy & \texttt{{[}PROVEN,\ CONDITIONAL{]}} & §4.11; prose proof;
finite python fixtures. \\
27 & PO001-C27 & Corollary 4.11a: Ordered Tetrahedral Product Identity &
\texttt{{[}PROVEN,\ CONDITIONAL{]}} & §4.11; prose proof; finite python
fixtures. \\
\end{longtable}

\begin{center}\rule{0.5\linewidth}{0.5pt}\end{center}

\subsection{Data and Code
Availability}\label{data-and-code-availability}

Paper sources and independent finite reference artifacts are maintained
in this package tree under \texttt{CC-BY-4.0} (text) and
\texttt{Apache-2.0} (code). The working October 14 supplement has not
been redeposited. Its reusable Rust owner is maintained separately in
the repository:

\begin{itemize}
\tightlist
\item
  \textbf{Manuscript:} \texttt{covering\_edge\_descent.md},
  \nolinkurl{covering_edge_descent.tex},
  \nolinkurl{covering_edge_descent.pdf}.
\item
  \textbf{Claim Ledgers:} Companion
  \nolinkurl{covering_edge_descent_claim_ledger.md} and
  \nolinkurl{covering_edge_descent_claim_ledger.yaml}.
\item
  \textbf{Change Log:} Companion
  \nolinkurl{covering_edge_descent_change_log.md}.
\item
  \textbf{Lean 4 Sources (\texttt{lean4/}):} 20 theorem/module sources
  plus \texttt{lakefile.lean}. The current focused replay uses
  explicitly migrated stable Lean 4.34.0 and exact Mathlib/dependency
  pins; the concrete incidence, flat-loss, heterogeneous incidence and
  transport identity modules are elaborated. This does not certify every
  older root or the whole manuscript. The September 27 manifest and
  earlier receipts remain historical records; see
  \texttt{lean4/README.md} and the current derivation review for exact
  limits.
\item
  \textbf{Python Computational Engine (\texttt{code/},
  \texttt{code/tests/}):} Finite exact rational and cyclotomic examples,
  counterexamples, LP certificates, and model traces. Current replay
  results and limitations are recorded in
  \nolinkurl{docs/review_2026_10_02.md}; tests do not establish every
  general mathematical claim.
\item
  \textbf{Reusable Rust:} \nolinkurl{omega_homology::restriction_dga},
  with focused tests in that crate; the standalone paper package
  includes the independent Python model and the source/replay
  commitments in \nolinkurl{code/operator_incidence_verification.json}.
\item
  \textbf{Checksum Manifest:} \texttt{SHA256SUMS} covering all package
  files.
\end{itemize}

Reproduction commands from package root:

\begin{Shaded}
\begin{Highlighting}[]
\ExtensionTok{python}\NormalTok{ scripts/verify\_package.py}
\CommentTok{\# Optional reader{-}format rebuild (Pandoc and XeLaTeX required):}
\ExtensionTok{python}\NormalTok{ scripts/build\_paper.py}
\end{Highlighting}
\end{Shaded}

\begin{center}\rule{0.5\linewidth}{0.5pt}\end{center}

\subsection{References}\label{references}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  Watrous, J. (2018). \emph{The Theory of Quantum Information}.
  Cambridge University Press.
\item
  Mac Lane, S. (1998). \emph{Categories for the Working Mathematician}.
  Springer.
\item
  Carroll, J. H. (2026). Paper 000, \emph{Projection Obstruction for
  Factorized States}. Zenodo. \url{https://zenodo.org/records/21752743}.
\item
  Carroll, J. H. (2026). Paper 001, \emph{From Covering-Edge Descent
  Complexes to Functorial Presheaves and Coherence Defects}. Zenodo.
  \url{https://zenodo.org/records/20710765}.
\item
  Regge, T. (1961). \emph{General relativity without coordinates}. Il
  Nuovo Cimento, 19(3), 558-571.
\item
  Abramsky, S., \& Brandenburger, A. (2011). \emph{The sheaf-theoretic
  structure of non-locality and contextuality}. New Journal of Physics,
  13(11), 113036. \url{https://arxiv.org/abs/1102.0264}.
\item
  Fine, A. (1982). \emph{Hidden variables, joint probability, and the
  Bell inequalities}. Physical Review Letters, 48(5), 291.
\item
  Loday, J.-L. (1998). \emph{Cyclic Homology}. Springer.
\end{enumerate}

\end{document}

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/covering_edge_descent_change_log.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/covering_edge_descent_change_log.md`
- sha256: `c5c38a963cbe12028e50035f6b19e481faa98c671836cf723bfbd7d952168007`
- words: 1319

```markdown
<!-- markdownlint-disable MD013 -->

# Change Log — PO-001: Covering-Edge Descent Complexes and Coherence Defects

*AuthorityEffect:* None  
*Paper ID:* PO-001  
*Canonical Version:* v2.0  
*Date:* 2026-10-02

---

## Working research supplement (2026-10-14)

- Requested PR #959 review: corrected stale planning-status prose and added exact unequal-length saturated-path controls in Rust/Python, plus exhaustive reference checks over all 219 labeled four-vertex posets. A separate current review receipt preserves the initial derivation baseline and formal-profile limits.
- Derived `PO001-ALL-DEGREE-CURVED`: strict-chain endpoint-Hom product, internal differential, both graded Leibniz laws, all-degree curvature and Bianchi identities, and the full degree-zero flatness detector. The graded commutator supplies an algebraic Lie bridge.
- Derived `PO001-GAUGE-RECTIFICATION` for the explicitly declared vertexwise GL action: invertible basis changes cannot remove curvature. Proved the necessary and sufficient saturated-path criterion for a unique flat cover extension, separate from gauge; retained mixed-term and nonunique ℓ¹-minimizer countermodels.
- Added reusable exact Rust in `omega_homology::restriction_dga`, independent paper Python controls, and a universal Lean parity-algebra kernel with an explicitly different reproduction profile. The original pinned Lean package remains unreplayed.
- Preserved 27 stable claim IDs, old source archives and historical receipts. Updated working reader formats, source bindings and manifests; this supplement has not been redeposited.

## v2.0 Zenodo Deposit (2026-10-03)

- Deposited the v2.0 Pre-Print package to Zenodo: upload record <https://zenodo.org/uploads/23115851> (DOI: 10.5281/zenodo.23115851; superseding former record 20710765).
- Created companion documentation `docs/descriptions.md` covering abstract, core theorems, formal verification artifacts, scope boundaries, and reproduction steps.
- Synchronized `README.md` with the active Zenodo deposit reference and `descriptions.md` link.

## v2.0 review correction (2026-10-02)

- Corrected the cover-preserving normal form: path independence is required, and longer triples retain mixed terms. Added exact positive/refusal regressions and the previously missing implementation.
- Replaced the untyped lax 2-presheaf claim with the four-term operator identity; kept full higher coherence and the all-degree curved algebra open.
- Distinguished declared ledger charges, operator curvature, loop defects, and probability-gluing distance. Corrected PR distance normalization and the algebraic enclosure terminology.
- Repaired evidence pointers, synchronized the manuscript aliases and reader formats, and added a portable build and package verifier with notebook replay.
- Historical Lean sources, manifest, and execution receipt were preserved; no fresh Lean or axiom audit is claimed. See [the dated review](docs/review_2026_10_02.md) for validation.

The entries below preserve historical release claims. Their broader assertions are superseded by this correction and the current claim ledgers.

## v2.0 (2026-10-01) — Top 10 Major Mathematical Upgrades and Curvature Solver Integration

- **Woland Swarm Adversarial Audit Complete:** Loop through Grand Inquisitor Woland, Koroviev, Begemot, Azazello, Pilate, and Old Man Red Team. All 10 theorem candidates survived targeted refutation attacks and adversarial mutation testing.
- **Theorems 4.1 to 4.11 Formulated & Mechanized:**
  - Proved **Theorem 4.1 (Curved Differential Derivation Identity):** $\delta_2\delta_1(T) = [K, T]$ on operator cochains with $\delta_2(K) \equiv 0$.
  - Proved **Theorem 4.2 (Lax 2-Presheaf Pentagon Coherence):** Mac Lane pentagon closes to first order for compositor 2-cells $\gamma = I + K$.
  - Proved **Theorem 4.3 (CODA Primal-Dual Zero-Gap Certification):** Exact rational LP solver over $\mathbb{Q}$ computing $\Phi_1([K]) = \min_T \|K - \delta_1 T\|_1 = \max_\Lambda \langle \Lambda, K \rangle$ with zero duality gap certificate $\Lambda^*$.
  - Proved **Theorem 4.4 (Master Normal Form Factorization):** $r = \widehat{r} \oplus A$ canonical decomposition into flat presheaf $\widehat{r}$ and non-flat generator $A$.
  - Proved **Theorem 4.5 (Prime Triad Bounded-Curvature Routing Law):** Algorithm Prime 000-002 halts when accumulated curvature exceeds $\kappa_{\max}$, logging tombstone to cemetery DAG.
  - Proved **Theorem 4.6 (DDC Operational Commutator):** 8-letter DDC rune alphabet $\mathcal{A}_{\mathrm{DDC}} = \{E, R, C, I, \Lambda, D, M, T\}$ diamond commutator $\llbracket \Lambda, D \rrbracket = K_{b_1} - K_{b_2}$.
  - Proved **Theorem 4.7 (Distinction Collapse LossLedger Bound):** Retraction down-map $r_N: S(N+1) \to S(N)$ collapsing $m$ distinctions incurs $\|K\|_1 \ge 2m$ under Genesis primitive cost floor $\mu_1 = 2$.
  - Proved **Theorem 4.8 (Simplicial Regge-Bianchi Equivalence):** Simplicial face poset curvature $K = R(h) - I$ reproduces Regge deficit angles and discrete Bianchi identities.
  - Proved **Theorem 4.9 (Sheaf Contextuality Čech Curvature Equivalence):** Bell-CHSH contextuality corresponds to Čech curvature $\|K_{\mathrm{Bell}}\|_1 = 2(\sqrt{2}-1)$ under Fine's theorem.
  - Proved **Theorem 4.10 (Rational Interval Enclosure):** Exact rational interval bounds $[828/1000, 829/1000]$ rigorously enclose transcendental Tsirelson curvature without float error.
  - Proved **Theorem 4.11 (Exact Non-Abelian 4D Simplicial Gauge Holonomy):** Exact representations over cyclotomic field $\mathbb{Q}(\zeta_8)$ certifying $Q_8$, $2T$, and $\mathrm{SO}(4)$ Wilson loop holonomies, non-abelian curvature defects, and trace gauge invariance on 4D simplicial complexes.
  - Proved **Corollary 4.11a (Discrete Non-Abelian Bianchi Identity on 4-Simplices):** Discrete non-abelian Bianchi operator $\mathcal{B}(\tau) = I_n$ closes across all 5 bounding 3-cells (tetrahedra) and total boundary $\prod \mathcal{B}_0 = I_n$ with zero defect in $\mathbb{Q}(\zeta_8)$.
- **Complete Computational Engine:** Added `code/curved_bicomplex.py`, `code/exact_coda_solver.py`, `code/prime_triad_router.py`, `code/ddc_poset_trace.py`, `code/symbol_game_downmap.py`, `code/regge_face_poset.py`, `code/quantum_sheaf_contextuality.py`, `code/cyclotomic_gauge.py`, `code/tests/test_cyclotomic_gauge_4d.py`, and test suite expanded to 93 passing tests with 100% pass rate.
- **Claim Registry Expanded:** Added claims `PO001-C16` through `PO001-C27` to `covering_edge_descent_claim_ledger.md` and `covering_edge_descent_claim_ledger.yaml`.

## v1.1 (2026-09-27) — Operator Cocycle and Cohomology Scope Correction

- Proved **Theorem 3.6 (Unconditional Operator Cocycle Identity):** $(\delta_2 K)(a,b,c,d) = r_{ba} K_{dcb} - K_{dca} + K_{dba} - K_{cba} r_{dc} \equiv 0$ for arbitrary restriction maps.
- Recorded **Theorem 3.7 (Generic $H^2$ Quotient Obstruction):** on a non-flat scalar chain, $\delta_2\delta_1(T)=6$. Thus $\mathrm{im}(\delta_1)$ is not generally contained in $\ker(\delta_2)$, and generic $H^2$ promotion remains open.
- Scoped `lean4/CohomologyClass.lean` to the operator cocycle and a declared coboundary-image relation; removed two nonexistent theorem names from `AxiomAudit.lean`.
- Corrected the exact rational Gaussian solver so a zero leading column does not consume an equation row, and added regressions for both that pivot case and the curved-complex residual (23 package tests).
- Reconciled the Markdown manuscript, claim ledgers, Lean metadata, and execution receipt with the TeX/PDF scope fence that already marked full $H^2$ promotion as open.

## v1.0 (2026-09-27) — Comprehensive Recovery, Parity Normalization, and Multi-Specialist Expansion

- Standardized primary paper package to full parity with PO-000 (`projection_obstruction_paper`):
  - Recovered authoritative artifacts from Zenodo record `20710765` (`covering_edge_descent_2026-06-15.zip`, PDF, TeX, Lean 4 proofs).
  - Built complete Python computational engine under `code/` with exact rational arithmetic (`exact.py`, `exactsym.py`, `covering_edge_poset.py`, `restriction_system.py`, `cochain_complex.py`, `curvature_cochain.py`, `payload_quotient.py`).
  - Implemented targeted test suite under `code/tests/` verifying all mathematical claims, falsification mutations, and edge conditions with 100% pass rate.
  - Formalized full Lean 4 proof suite under `lean4/` (`Core.lean`, `StrictCompletion.lean`, `CurvatureCochain.lean`, `PrimitiveDifferenceLggr.lean`, `AxiomAudit.lean`, `PrimitiveDifference.lean`, `manifest.json`) verifying 0 nonstandard axioms and 0 sorry/admit.
  - Upgraded manuscript with canonical ATX headers, Landau minimum, Mechanism Inventory, and explicit Claim Hygiene bounds.
  - Generated companion claim ledgers (`_claim_ledger.md` and `_claim_ledger.yaml`) matching all claims.
  - Implemented interactive Jupyter onboarding notebook `jupyter_notebooks/00_enter_po001.ipynb`.

## v0.2 (2026-06-15) — Initial Lean 4 Algebraic Kernels

- Added Lean 4 support in `Paper001a` mechanizing the additive-group skeleton.
- Proved Theorem 3.2 ($d_1 d_0 = K$ coboundary-curvature identity) and Corollary 3.3 (flat-locus equivalence).
- Proved scalar diamond curvature identity $(\beta\alpha - \mu)v$.
- Proved Theorem 3.4 finite degree-3 boundary formula $d_2 K(s) = K(r_{d,c}s(d)) - K(s(c))$.
- Proved Theorem 3.5 PrimitiveDifference / LGGR quotient boundary.

## v0.1 (2026-06-01) — Initial Companion Pre-Print

- Initial conceptual note isolating Path A (strict presheaves) versus Path B (curvature cochains) over covering-edge descent complexes.

## Working supplement: loss, concrete incidence, and metric enclosures (2026-10-14)

Sections 4.7a-b certify positive normalized flat loss and prove sharp conditional
path-separation bounds; sections 4.10a-b add metric-bound rational angle/deficit
enclosures with explicit precision and nonzero evidence. Concrete common-ring
strict-poset Lean cochains now prove their laws from definitions on deliberate
stable dependency pins. Historical archives and receipts are preserved; the
new scoped proof and execution records are in docs/loss_incidence_angles_2026_10_14.md
and code/loss_incidence_angles_verification.json. This supplement is not a deposit.

## 2026-10-14 — Five connected derivations

Added faithful heterogeneous endpoint-Hom Lean transport; an observed locally
thin 2-category and normal lax functor with units, mixed horizontal term and
pentagon; metric hinge transport for rational normal rotations with explicit
basepoint/observation and winding countermodel; minimal linear reports and
unique kernel-preserving descent; and sharp weighted composed-path error.
Five reusable Rust owners and independent paper Python controls preserve
separate mathematical, Lean and execution scopes. Historical receipts remain
unchanged. Working reader formats and manifests rebuilt; no redeposition.

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/covering_edge_descent_claim_ledger.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/covering_edge_descent_claim_ledger.md`
- sha256: `8b20be61e61f1a6b2fa0dc8dfb9b547c00be72556bdfdc72821ffe090b1e2acd`
- words: 1541

```markdown
<!-- markdownlint-disable MD013 MD060 -->

# Claim Ledger — Paper PO-001 (v2.0)

Reviewed 2026-10-02. AuthorityEffect: None.

The 27 stable claim IDs distinguish mathematical proof, Lean scope, bounded native computation and reproduction. Historical receipts keep their original limits. The current five-derivation supplement replays the concrete and heterogeneous incidence kernels and ring transport identities under stable pinned dependencies; it does not certify every older root or the full typed 2-category. See [the current scope and execution](docs/five_connected_derivations_2026_10_14.md).

| # | ID | Claim | Type | Hypotheses and scope | Lean evidence | Python evidence |
|---|---|---|---|---|---|---|
| 1 | PO001-C01 | Definition 2.1: Functorial Banach Presheaf | `[DEFINITION]` | A functorial Banach presheaf on a finite poset P is a functor F: P^op -> Ban with identity and chain-composition laws. | N/A; no Lean proof claimed. | N/A |
| 2 | PO001-C02 | Proposition 2.1a: Strict Completion from Covering Edges | `[PROVEN, CONDITIONAL]` | Covering-edge contractive maps with path-independent saturated-chain composites extend uniquely to a functorial Banach presheaf. | Source only: `Paper001a.strict_completion_from_covering_edges`, `Paper001a.strict_completion_unique_from_chain`, `Paper001a.StrictCompletion.chain_law` | `code/tests/test_path_a_completion.py::test_path_a_commuting_diamond` |
| 3 | PO001-C03 | Lemma 2.2: Diamond Path-Independence | `[PROVEN, CONDITIONAL]` | In a strict presheaf, composite restrictions around an elementary diamond commute. | Source only: `Paper001a.diamond_path_independence_of_common_completion`, `Paper001a.StrictCompletion.diamond_from_chain_law` | `code/tests/test_path_a_completion.py::test_path_a_commuting_diamond` |
| 4 | PO001-C04 | Proposition 2.3: Categorical Interface Unlock | `[STANDARD, CONDITIONAL]` | Strict presheaf completion unlocks the 1-categorical presheaf and Grothendieck category-of-elements interface. | N/A; no Lean proof claimed. | N/A |
| 5 | PO001-C05 | Definition 3.1: Composition Curvature Operator | `[DEFINITION]` | For a <= b <= c, curvature operator is K_{c,b,a} = r_{b,a} * r_{c,b} - r_{c,a}. | Source only: `Paper001a.TripleRestriction.curvature` | `code/tests/test_curvature_cochain.py::test_theorem_3_2_linear_chain` |
| 6 | PO001-C06 | Theorem 3.2: Coboundary-Curvature Identity d1 d0 = K | `[PROVEN, CONDITIONAL]` | (d_1 (d_0 s))(a,b,c) = K_{c,b,a}(s(c)) identically for every section s. | Source only: `Paper001a.TripleRestriction.d1_d0_eq_curvature` | `code/tests/test_curvature_cochain.py::test_theorem_3_2_linear_chain`, `code/tests/test_po001_core.py::test_po001_full_pipeline_verification` |
| 7 | PO001-C07 | Corollary 3.3: Flat Locus Equivalence | `[PROVEN, CONDITIONAL]` | K = 0 everywhere is equivalent to d1 d0 = 0 on all sections and to chain composability. | Source only: `Paper001a.TripleRestriction.flat_iff_chainComposable`, `Paper001a.TripleRestriction.d1_d0_zero_iff_flat`, `Paper001a.TripleRestriction.nonzero_curvature_not_chainComposable` | `code/tests/test_curvature_cochain.py::test_flat_locus_equivalence` |
| 8 | PO001-C08 | Scalar Diamond Curvature Witness | `[PROVEN, EXAMPLE]` | On scalar fibers with maps alpha, beta, mu, curvature evaluates to (beta * alpha - mu) * v. | Source only: `Paper001a.scalar_diamond_curvature` | N/A |
| 9 | PO001-C09 | Theorem 3.4: Finite d2 K Boundary Formula | `[PROVEN, CONDITIONAL]` | (d_2 K(s))(a,b,c,d) = K_{c,b,a}(r_{d,c} s(d)) - K_{c,b,a}(s(c)), vanishing if lower triple is flat or top link is compatible. | Source only: `Paper001a.QuadRestriction.d2_curvature_eq_lower_curvature_difference`, `Paper001a.QuadRestriction.d2_curvature_zero_of_lower_flat`, `Paper001a.QuadRestriction.d2_curvature_zero_of_edge_compatible` | `code/tests/test_curvature_cochain.py::test_theorem_3_4_degree_3_boundary` |
| 10 | PO001-C10 | Theorem 3.5: Payload-Curvature LGGR Boundary | `[PROVEN, CONDITIONAL]` | Payload quotient factors local payload observations but fails to factor curvature when payload-identical packets differ in curvature. | Source only: `Paper001a.payload_classifier_factors`, `Paper001a.curvature_not_factor_through_payload_quotient`, `Paper001a.payload_green_curvature_red`, `Paper001a.curvature_factors_when_preserved` | `code/tests/test_payload_quotient.py::test_payload_quotient_factors_payload`, `code/tests/test_payload_quotient.py::test_certify_local_green_global_red` |
| 11 | PO001-C11 | Theorem 3.6: Unconditional Operator Cocycle Identity | `[PROVEN, CONDITIONAL]` | For any finite poset P and arbitrary restriction maps, the operator coboundary delta_2(K) vanishes identically on every quadruple without requiring section edge-compatibility. | Source only: `Paper001a.QuadRestrictionOp.delta2_operator_curvature_identically_zero` | `code/tests/test_cohomology_quotient.py::test_operator_cocycle_identity_diamond`, `code/tests/test_cohomology_quotient.py::test_operator_cocycle_identity_linear_chain` |
| 12 | PO001-C12 | Theorem 3.7: Generic H^2 Quotient Obstruction | `[PROVEN, EXAMPLE]` | On a non-flat scalar chain delta_2(delta_1(T)) = 6, so im(delta_1) is not generally contained in ker(delta_2); a generic H^2 quotient is not established. | N/A; no Lean proof claimed. | `code/tests/test_cohomology_quotient.py::test_nonflat_delta2_delta1_has_curvature_residual`, `code/tests/test_cohomology_quotient.py::test_exact_solver_searches_later_columns_for_a_pivot` |
| 13 | PO001-C13 | Curvature Cochain Interpretation | `[INTERPRETIVE]` | K is interpreted as a local coherence defect and signed obstruction to functoriality; no generic H^2 promotion is claimed. | N/A; no Lean proof claimed. | N/A |
| 14 | PO001-C14 | Scope Fences | `[SCOPE FENCE]` | No physical necessity, infinite-time persistence, global cross-observer norm, unconditioned HCT authority, generic non-flat H^2 quotient, or higher cohomology H^p (p >= 3). | N/A; no Lean proof claimed. | N/A |
| 15 | PO001-C15 | Open H^2 Promotion | `[OPEN]` | Promoting K to a generic H^2 class requires a flat-complex hypothesis or a curved-cohomology construction and a separate gauge-rectification theorem. | Source only: `Paper001a.QuadRestrictionOp.delta2_operator_curvature_identically_zero` | `code/tests/test_cohomology_quotient.py::test_nonflat_delta2_delta1_has_curvature_residual` |
| 16 | PO001-C16 | Theorem 4.1: Curved Differential Derivation Identity | `[PROVEN, CONDITIONAL]` | The degree-1/degree-2 identity extends in §4.1a to the declared all-degree strict-chain algebra: associative product, b^2=0, both graded Leibniz laws, D^2=[K,-], DK=0 and full degree-zero detection of flatness. Section 4.1c supplies a faithful varying endpoint-Hom block realization; §4.2a constructs a separately specified observed lax functor. | Current varying-Hom transport: `Paper001Heterogeneous.poset_d_square`; graded Jacobi written/native. | `code/tests/test_curved_bicomplex.py::test_nonflat_diamond_matrix_2x2_fibers`, `code/tests/test_operator_incidence_dga.py::test_all_degree_identity_and_internal_nilpotence`, `code/tests/test_operator_incidence_dga.py::test_associativity_unit_and_both_graded_leibniz_laws`, `code/tests/test_operator_incidence_dga.py::test_vertex_selectors_recover_each_curvature_component`, `code/tests/test_operator_incidence_dga.py::test_exact_graded_lie_bridge_and_odd_connection_sign`, `code/tests/test_observed_transport.py::test_heterogeneous_corner_cup_deletion_and_selector_are_faithful` |
| 17 | PO001-C17 | Theorem 4.2: Four-Term Operator Comparison | `[PROVEN, CONDITIONAL]` | Associativity gives r_ba K_dcb + K_dba = K_dca + K_cba r_dc. This is not a construction of compositor 2-cells or a lax 2-presheaf. Section 4.2a adds an observed locally thin 2-category with kernel-preserving 1-cells, invisible comparison 2-cells, units, interchange and pentagon; arbitrary visible defects are refused. | Current ring kernels in `TransportIdentities.lean`; typed category written/native. | `code/tests/test_cohomology_quotient.py::test_operator_cocycle_identity_linear_chain`, `code/tests/test_observed_transport.py::test_typed_2cells_mixed_horizontal_term_interchange_and_visible_refusals`, `code/tests/test_observed_transport.py::test_observer_sensitive_lax_compositors_units_and_full_pentagon` |
| 18 | PO001-C18 | Theorem 4.3: Exact Primal-Dual Distance-to-Image Certification | `[PROVEN, CONDITIONAL]` | For a rational cochain Z and the declared rational matrix D of delta_1, min_t \|\|Z-Dt\|\|_1 equals max_lambda lambda^T Z subject to D^T lambda=0 and \|\|lambda\|\|_infinity<=1. An equal-objective feasible pair certifies this finite LP, not a generic H^2 class. | N/A; no Lean proof claimed. | `code/tests/test_coda_dual_witness.py::test_obstructed_cochain_positive_phi1_zero_gap` |
| 19 | PO001-C19 | Theorem 4.4: Cover-Preserving Additive Normal Form | `[PROVEN, CONDITIONAL]` | Flat cover extension exists iff all saturated path products agree, and is unique. Its normal form retains both mixed terms. Separately, the declared vertexwise GL gauge orbit meets the flat locus iff already flat. | Supplementary invertible-endpoint zero lemma only; path completion not formalized. | `code/tests/test_review_boundaries.py::test_master_normal_form_decomposition_on_commuting_covers`, `code/tests/test_review_boundaries.py::test_master_normal_form_requires_commuting_cover_paths`, `code/tests/test_review_boundaries.py::test_normal_form_curvature_keeps_mixed_terms_on_longer_triples`, `code/tests/test_gauge_rectification.py::test_unique_flat_cover_extension_and_path_obstruction` |
| 20 | PO001-C20 | Theorem 4.5: Prime Triad Bounded-Curvature Routing Law | `[PROVEN, CONDITIONAL]` | The finite routing model halts when its declared budget is exceeded and records a hashed tombstone. Hashing is not authentication or a completeness proof. | N/A; no Lean proof claimed. | `code/tests/test_prime_triad_router.py::test_prime_002_curved_system_halts_when_budget_exceeded` |
| 21 | PO001-C21 | Theorem 4.6: DDC Operational Commutator on Poset Lattices | `[PROVEN, CONDITIONAL]` | 8-letter DDC rune alphabet diamond operational commutator [[Lambda, D]] evaluates identically to diamond holonomy defect K_{b1} - K_{b2}. | N/A; no Lean proof claimed. | `code/tests/test_ddc_and_downmap_mutations.py::test_ddc_diamond_commutator_flat_vs_curved` |
| 22 | PO001-C22 | Statement 4.7: Declared Cost-Two Ledger Charge | `[MODEL CONSEQUENCE]` | The model assigns charge 2m to m collapsed active protected records. Its legacy induced_curvature_norm field stores this charge; an independently measured operator-norm lower bound is not derived. Section 4.7a refutes a positive operator-curvature floor even for a positive normalized contractive projection. Section 4.7b establishes sharp floors under independently measured direct-collapse and composed-path separation premises. Sections 4.7c-d derive the minimal finite linear question report, unique kernel-preserving descent, and the actual weighted telescoping path bound; prices and native operational admission are separate. | Current split-descent and arbitrary finite path expansion kernels; norm theorem written. | `code/tests/test_ddc_and_downmap_mutations.py::test_symbol_game_downmap_distinction_collapse_and_loss_ledger`, `code/tests/test_loss_curvature.py::test_stochastic_flat_projection_erases_protected_question`, `code/tests/test_loss_curvature.py::test_sharp_bound_is_scale_sensitive`, `code/tests/test_observed_transport.py::test_minimal_question_report_unique_descent_and_functorial_composition`, `code/tests/test_observed_transport.py::test_path_bound_is_sharp_and_unweighted_local_budget_is_insufficient`, `code/tests/test_observed_transport.py::test_noncommuting_heterogeneous_paths_and_malformed_profiles` |
| 23 | PO001-C23 | Theorem 4.8: Simplicial Face-Poset Operator Cocycle | `[PROVEN, CONDITIONAL]` | Theorem 3.6 gives delta_2 K=0 on face-poset four-chains with declared linear restrictions. No Regge deficit-angle or geometric Bianchi equivalence is derived. | N/A; no Lean proof claimed. | `code/tests/test_regge_face_poset.py::test_regge_bianchi_identity_across_dimensions` |
| 24 | PO001-C24 | Theorem 4.9: Bell Global Probability Gluing Criterion | `[PROVEN, CONDITIONAL]` | Gamma_context(e)=min_{p in Delta_16} \|\|e-M_glue p\|\|_1 vanishes iff a nonnegative normalized global probability extension exists. Bell marginal maps are flat even for a PR box, whose separate stacked-context L1 distance is 2. | N/A; no Lean proof claimed. | `code/tests/test_quantum_sheaf_contextuality.py::test_pr_box_maximal_contextuality`, `code/tests/test_review_boundaries.py::test_flat_bell_restrictions_do_not_imply_global_probability_extension` |
| 25 | PO001-C25 | Example 4.10: Rational Enclosure of an Algebraic Number | `[PROVEN, EXAMPLE]` | Exact squaring encloses 2(sqrt(2)-1) strictly between 828/1000 and 829/1000 with width 1/1000. This is an algebraic example, not arbitrary transcendental-input certification. Sections 4.10a-b prove rational containment, precision and conditional zero-exclusion for specified metric dihedral/deficit inputs, with typed resource refusals; no arbitrary-real zero decision is asserted. Section 4.10c derives metric normal transport for rational cosines/sines, oriented gluing, basepoint gauge conjugation and explicit K=W-I observation; identity holonomy does not recover an unwrapped deficit. | Written containment/stopping proof; exact Rust and independent Python controls; no Lean transcendental theorem. | `code/tests/test_review_boundaries.py::test_algebraic_contextuality_rational_enclosure`, `code/tests/test_certified_geometry.py::test_regular_and_obtuse_geometric_angles_are_metric_bound`, `code/tests/test_certified_geometry.py::test_closed_metric_star_has_verified_deficit_sign`, `code/tests/test_certified_geometry.py::test_flat_zero_is_retained_without_a_fabricated_separation_promise`, `code/tests/test_observed_transport.py::test_metric_to_angle_gluing_gauge_basepoint_and_winding_countermodel`, `code/tests/test_observed_transport.py::test_additive_operator_bianchi_does_not_force_metric_loop_identity` |
| 26 | PO001-C26 | Theorem 4.11: Exact Non-Abelian 4D Simplicial Gauge Holonomy | `[PROVEN, CONDITIONAL]` | Exact cyclotomic field Q(zeta_8) representations certify Wilson loop holonomies, SU(2) and SO(4) non-abelian curvature defects, and trace gauge invariance on 4D simplicial complexes without floating-point error. | N/A; no Lean proof claimed. | `code/tests/test_cyclotomic_gauge_4d.py::test_gauge_transformation_covariance_and_trace_invariance` |
| 27 | PO001-C27 | Corollary 4.11a: Ordered Tetrahedral Product Identity | `[PROVEN, CONDITIONAL]` | Consistent unitary links with the declared orientation/order give the multiplicative tetrahedral product identity and its five-identity boundary consequence. Selected mutations are detected in noncommuting fixtures; mutation sensitivity is not an unrestricted property. | N/A; no Lean proof claimed. | `code/tests/test_cyclotomic_gauge_4d.py::test_four_simplex_discrete_bianchi_across_all_five_tetrahedra` |

All 27 claims are cataloged; this count is not a blanket proof or publication-readiness verdict. The chosen observed higher-coherence and rational metric bridge have explicit scopes; native history, general geometry and physical reconstruction remain open. The current Python replay and artifact checks are reported in the dated review.

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/covering_edge_descent_claim_ledger.yaml`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/covering_edge_descent_claim_ledger.yaml`
- sha256: `d9d4a36470f2cf2123bd7247be7c34422af57491dfea144e2576f7ece69fe8ae`
- words: 2207

```yaml
paper_identity:
  paper_id: "PO-001"
  title: "From Covering-Edge Descent Complexes to Functorial Presheaves and Coherence Defects"
  canonical_version: "v2.0"
  paper_file: "covering_edge_descent.md"
  authority_effect: "None"
  lean_sources_directory: "lean4/"

  review_date: "2026-10-02"
  lean_replay_status: "NOT_REPLAYED_IN_THIS_REVIEW"

claims:
  - claim_id: "PO001-C01"
    slug: "definition_functorial_banach_presheaf"
    record_kind: "mathematical_definition"
    claim_kind: "definition"
    title: "Definition 2.1: Functorial Banach Presheaf"
    statement: "A functorial Banach presheaf on a finite poset P is a functor F: P^op -> Ban with identity and chain-composition laws."
    claim_status: "DEFINITION"
    proof_status: "DEFINITIONAL"
    mechanization_status: "NOT_APPLICABLE"
    applicability: "UNIVERSAL_FINITE_POSET"
    release_criticality:
      level: "STRUCTURAL"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§2.1"
      heading: "Definition 2.1"

  - claim_id: "PO001-C02"
    slug: "strict_completion_from_covering_edges"
    record_kind: "mathematical_claim"
    claim_kind: "proposition"
    title: "Proposition 2.1a: Strict Completion from Covering Edges"
    statement: "Covering-edge contractive maps with path-independent saturated-chain composites extend uniquely to a functorial Banach presheaf."
    claim_status: "CONDITIONAL"
    proof_status: "PROSE_PROOF"
    mechanization_status: "LEAN_SOURCE_PRESENT_NOT_REPLAYED"
    applicability: "UNIVERSAL_FINITE_POSET"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§2.1"
      heading: "Proposition 2.1a"
    evidence:
      lean_theorems:
        - "Paper001a.strict_completion_from_covering_edges"
        - "Paper001a.strict_completion_unique_from_chain"
        - "Paper001a.StrictCompletion.chain_law"
      python_tests:
        - "code/tests/test_path_a_completion.py::test_path_a_commuting_diamond"

  - claim_id: "PO001-C03"
    slug: "diamond_path_independence"
    record_kind: "mathematical_claim"
    claim_kind: "lemma"
    title: "Lemma 2.2: Diamond Path-Independence"
    statement: "In a strict presheaf, composite restrictions around an elementary diamond commute."
    claim_status: "CONDITIONAL"
    proof_status: "PROSE_PROOF"
    mechanization_status: "LEAN_SOURCE_PRESENT_NOT_REPLAYED"
    applicability: "UNIVERSAL_FINITE_POSET"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§2.2"
      heading: "Lemma 2.2"
    evidence:
      lean_theorems:
        - "Paper001a.diamond_path_independence_of_common_completion"
        - "Paper001a.StrictCompletion.diamond_from_chain_law"
      python_tests:
        - "code/tests/test_path_a_completion.py::test_path_a_commuting_diamond"

  - claim_id: "PO001-C04"
    slug: "categorical_interface_unlock"
    record_kind: "mathematical_claim"
    claim_kind: "proposition"
    title: "Proposition 2.3: Categorical Interface Unlock"
    statement: "Strict presheaf completion unlocks the 1-categorical presheaf and Grothendieck category-of-elements interface."
    claim_status: "STANDARD_CONDITIONAL"
    proof_status: "STANDARD_THEORY"
    mechanization_status: "NOT_APPLICABLE"
    applicability: "UNIVERSAL_FINITE_POSET"
    release_criticality:
      level: "STRUCTURAL"
      blocker_if_invalid: false
    authority_effect: "None"
    paper_pointer:
      section: "§2.3"
      heading: "Proposition 2.3"

  - claim_id: "PO001-C05"
    slug: "definition_composition_curvature"
    record_kind: "mathematical_definition"
    claim_kind: "definition"
    title: "Definition 3.1: Composition Curvature Operator"
    statement: "For a <= b <= c, curvature operator is K_{c,b,a} = r_{b,a} * r_{c,b} - r_{c,a}."
    claim_status: "DEFINITION"
    proof_status: "DEFINITIONAL"
    mechanization_status: "LEAN_SOURCE_PRESENT_NOT_REPLAYED"
    applicability: "UNIVERSAL_FINITE_POSET"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§3.1"
      heading: "Definition 3.1"
    evidence:
      lean_theorems:
        - "Paper001a.TripleRestriction.curvature"
      python_tests:
        - "code/tests/test_curvature_cochain.py::test_theorem_3_2_linear_chain"

  - claim_id: "PO001-C06"
    slug: "coboundary_curvature_identity_d1_d0"
    record_kind: "mathematical_claim"
    claim_kind: "theorem"
    title: "Theorem 3.2: Coboundary-Curvature Identity d1 d0 = K"
    statement: "(d_1 (d_0 s))(a,b,c) = K_{c,b,a}(s(c)) identically for every section s."
    claim_status: "CONDITIONAL"
    proof_status: "PROSE_PROOF"
    mechanization_status: "LEAN_SOURCE_PRESENT_NOT_REPLAYED"
    applicability: "UNIVERSAL_FINITE_POSET"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§3.2"
      heading: "Theorem 3.2"
    evidence:
      lean_theorems:
        - "Paper001a.TripleRestriction.d1_d0_eq_curvature"
      python_tests:
        - "code/tests/test_curvature_cochain.py::test_theorem_3_2_linear_chain"
        - "code/tests/test_po001_core.py::test_po001_full_pipeline_verification"

  - claim_id: "PO001-C07"
    slug: "flat_locus_equivalence"
    record_kind: "mathematical_claim"
    claim_kind: "corollary"
    title: "Corollary 3.3: Flat Locus Equivalence"
    statement: "K = 0 everywhere is equivalent to d1 d0 = 0 on all sections and to chain composability."
    claim_status: "CONDITIONAL"
    proof_status: "PROSE_PROOF"
    mechanization_status: "LEAN_SOURCE_PRESENT_NOT_REPLAYED"
    applicability: "UNIVERSAL_FINITE_POSET"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§3.2"
      heading: "Corollary 3.3"
    evidence:
      lean_theorems:
        - "Paper001a.TripleRestriction.flat_iff_chainComposable"
        - "Paper001a.TripleRestriction.d1_d0_zero_iff_flat"
        - "Paper001a.TripleRestriction.nonzero_curvature_not_chainComposable"
      python_tests:
        - "code/tests/test_curvature_cochain.py::test_flat_locus_equivalence"

  - claim_id: "PO001-C08"
    slug: "scalar_diamond_witness"
    record_kind: "mathematical_claim"
    claim_kind: "example"
    title: "Scalar Diamond Curvature Witness"
    statement: "On scalar fibers with maps alpha, beta, mu, curvature evaluates to (beta * alpha - mu) * v."
    claim_status: "PROVEN_EXAMPLE"
    proof_status: "EXACT_CALCULATION"
    mechanization_status: "LEAN_SOURCE_PRESENT_NOT_REPLAYED"
    applicability: "EXAMPLE"
    release_criticality:
      level: "SUPPORTING"
      blocker_if_invalid: false
    authority_effect: "None"
    paper_pointer:
      section: "§2.2"
      heading: "Scalar Diamond Witness"
    evidence:
      lean_theorems:
        - "Paper001a.scalar_diamond_curvature"

  - claim_id: "PO001-C09"
    slug: "degree_3_curvature_boundary"
    record_kind: "mathematical_claim"
    claim_kind: "theorem"
    title: "Theorem 3.4: Finite d2 K Boundary Formula"
    statement: "(d_2 K(s))(a,b,c,d) = K_{c,b,a}(r_{d,c} s(d)) - K_{c,b,a}(s(c)), vanishing if lower triple is flat or top link is compatible."
    claim_status: "CONDITIONAL"
    proof_status: "PROSE_PROOF"
    mechanization_status: "LEAN_SOURCE_PRESENT_NOT_REPLAYED"
    applicability: "UNIVERSAL_FINITE_POSET"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§3.3"
      heading: "Theorem 3.4"
    evidence:
      lean_theorems:
        - "Paper001a.QuadRestriction.d2_curvature_eq_lower_curvature_difference"
        - "Paper001a.QuadRestriction.d2_curvature_zero_of_lower_flat"
        - "Paper001a.QuadRestriction.d2_curvature_zero_of_edge_compatible"
      python_tests:
        - "code/tests/test_curvature_cochain.py::test_theorem_3_4_degree_3_boundary"

  - claim_id: "PO001-C10"
    slug: "primitive_difference_lggr_boundary"
    record_kind: "mathematical_claim"
    claim_kind: "theorem"
    title: "Theorem 3.5: Payload-Curvature LGGR Boundary"
    statement: "Payload quotient factors local payload observations but fails to factor curvature when payload-identical packets differ in curvature."
    claim_status: "CONDITIONAL"
    proof_status: "PROSE_PROOF"
    mechanization_status: "LEAN_SOURCE_PRESENT_NOT_REPLAYED"
    applicability: "UNIVERSAL_FINITE_POSET"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§3.4"
      heading: "Theorem 3.5"
    evidence:
      lean_theorems:
        - "Paper001a.payload_classifier_factors"
        - "Paper001a.curvature_not_factor_through_payload_quotient"
        - "Paper001a.payload_green_curvature_red"
        - "Paper001a.curvature_factors_when_preserved"
      python_tests:
        - "code/tests/test_payload_quotient.py::test_payload_quotient_factors_payload"
        - "code/tests/test_payload_quotient.py::test_certify_local_green_global_red"

  - claim_id: "PO001-C11"
    slug: "unconditional_operator_cocycle_identity"
    record_kind: "mathematical_claim"
    claim_kind: "theorem"
    title: "Theorem 3.6: Unconditional Operator Cocycle Identity"
    statement: "For any finite poset P and arbitrary restriction maps, the operator coboundary delta_2(K) vanishes identically on every quadruple without requiring section edge-compatibility."
    claim_status: "CONDITIONAL"
    proof_status: "PROSE_PROOF"
    mechanization_status: "LEAN_SOURCE_PRESENT_NOT_REPLAYED"
    applicability: "UNIVERSAL_FINITE_POSET"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§3.5"
      heading: "Theorem 3.6"
    evidence:
      lean_theorems:
        - "Paper001a.QuadRestrictionOp.delta2_operator_curvature_identically_zero"
      lean_scope: "One AddCommGroup carrier A and one quadruple of endomaps A -> A; the finite varying-fiber matrix generality is tested in Python, not fully mechanized in Lean."
      python_tests:
        - "code/tests/test_cohomology_quotient.py::test_operator_cocycle_identity_diamond"
        - "code/tests/test_cohomology_quotient.py::test_operator_cocycle_identity_linear_chain"

  - claim_id: "PO001-C12"
    slug: "generic_h2_quotient_obstruction"
    record_kind: "mathematical_claim"
    claim_kind: "counterexample"
    title: "Theorem 3.7: Generic H^2 Quotient Obstruction"
    statement: "On a non-flat scalar chain delta_2(delta_1(T)) = 6, so im(delta_1) is not generally contained in ker(delta_2); a generic H^2 quotient is not established."
    claim_status: "PROVEN_EXAMPLE"
    proof_status: "EXACT_CALCULATION"
    mechanization_status: "FINITE_PYTHON_FIXTURES"
    applicability: "NONFLAT_COUNTEREXAMPLE"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§3.5"
      heading: "Theorem 3.7"
    evidence:
      python_tests:
        - "code/tests/test_cohomology_quotient.py::test_nonflat_delta2_delta1_has_curvature_residual"
        - "code/tests/test_cohomology_quotient.py::test_exact_solver_searches_later_columns_for_a_pivot"

  - claim_id: "PO001-C13"
    slug: "curvature_cochain_interpretation"
    record_kind: "interpretation"
    claim_kind: "interpretive"
    title: "Curvature Cochain Interpretation"
    statement: "K is interpreted as a local coherence defect and signed obstruction to functoriality; no generic H^2 promotion is claimed."
    claim_status: "INTERPRETIVE"
    proof_status: "DISCURSIVE"
    mechanization_status: "NOT_APPLICABLE"
    applicability: "INTERPRETATION"
    release_criticality:
      level: "FENCE"
      blocker_if_invalid: false
    authority_effect: "None"
    paper_pointer:
      section: "§3.1, §5, §3.5"
      heading: "Interpretation"

  - claim_id: "PO001-C14"
    slug: "scope_fences"
    record_kind: "scope_fence"
    claim_kind: "negative_claim"
    title: "Scope Fences"
    statement: "No physical necessity, infinite-time persistence, global cross-observer norm, unconditioned HCT authority, generic non-flat H^2 quotient, or higher cohomology H^p (p >= 3)."
    claim_status: "SCOPE_FENCE"
    proof_status: "AXIOMATIC_NEGATIVE"
    mechanization_status: "NOT_APPLICABLE"
    applicability: "NEGATIVE"
    release_criticality:
      level: "SAFETY_GATE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§6"
      heading: "Scope and Open Obligations"

  - claim_id: "PO001-C15"
    slug: "open_h2_promotion"
    record_kind: "open_obligation"
    claim_kind: "open_problem"
    title: "Open H^2 Promotion"
    statement: "Promoting K to a generic H^2 class requires a flat-complex hypothesis or a curved-cohomology construction and a separate gauge-rectification theorem."
    claim_status: "OPEN"
    proof_status: "OPEN"
    mechanization_status: "NOT_MECHANIZED"
    applicability: "GENERIC_NONFLAT_SYSTEM"
    release_criticality:
      level: "FRONTIER"
      blocker_if_invalid: false
    authority_effect: "None"
    paper_pointer:
      section: "§3.5, §6"
      heading: "Open Obligation"
    evidence:
      lean_theorems:
        - "Paper001a.QuadRestrictionOp.delta2_operator_curvature_identically_zero"
      python_tests:
        - "code/tests/test_cohomology_quotient.py::test_nonflat_delta2_delta1_has_curvature_residual"

  - claim_id: PO001-C16
    slug: curved_differential_derivation_identity
    record_kind: mathematical_claim
    claim_kind: theorem
    title: 'Theorem 4.1: Curved Differential Derivation Identity'
    statement: 'The degree-1/degree-2 identity extends in §4.1a to the declared all-degree strict-chain algebra: associative product, b^2=0, both
      graded Leibniz laws, D^2=[K,-], DK=0 and full degree-zero detection of flatness. Section 4.1c supplies a faithful varying endpoint-Hom block
      realization; §4.2a constructs a separately specified observed lax functor.'
    claim_status: CONDITIONAL
    proof_status: PROSE_PROOF
    mechanization_status: FINITE_PYTHON_FIXTURES
    applicability: UNIVERSAL_FINITE_POSET
    release_criticality:
      level: CORE
      blocker_if_invalid: true
    authority_effect: None
    paper_pointer:
      section: §4.1
      heading: Theorem 4.1
    evidence:
      python_tests:
      - code/tests/test_curved_bicomplex.py::test_nonflat_diamond_matrix_2x2_fibers
      - code/tests/test_operator_incidence_dga.py::test_all_degree_identity_and_internal_nilpotence
      - code/tests/test_operator_incidence_dga.py::test_associativity_unit_and_both_graded_leibniz_laws
      - code/tests/test_operator_incidence_dga.py::test_vertex_selectors_recover_each_curvature_component
      - code/tests/test_operator_incidence_dga.py::test_exact_graded_lie_bridge_and_odd_connection_sign
      - code/tests/test_observed_transport.py::test_heterogeneous_corner_cup_deletion_and_selector_are_faithful
      supplementary_lean:
        module: lean4/AllDegreeCurvature.lean
        declarations:
        - Paper001AllDegree.ParityDGA.covariant_square
        - Paper001AllDegree.ParityDGA.bianchi
        - Paper001AllDegree.ParityDGA.covariant_leibniz
        scope: Graded parity algebra under explicit DGA laws; supplementary profile checked, original pinned package not replayed. Poset deletion
          construction and graded Jacobi are not formalized.
      replay_receipt: code/operator_incidence_verification.json
      concrete_lean:
        module: lean4/ConcreteIncidence.lean
        declarations:
        - Paper001Concrete.poset_b_nilpotent
        - Paper001Concrete.poset_leibniz
        - Paper001Concrete.poset_d_square
        - Paper001Concrete.covariant_square_zero
        scope: Concrete strict-poset cochains over a common noncommutative ring; intrinsic positive-degree operations, with separate degree-zero
          endpoint square. Varying endpoint-Hom block embedding and graded Jacobi remain outside this focused Lean replay.
      current_replay_receipt: code/loss_incidence_angles_verification.json
      heterogeneous_lean:
        module: lean4/HeterogeneousIncidence.lean
        declarations:
        - Paper001Heterogeneous.embed_poset_cup
        - Paper001Heterogeneous.poset_b_nilpotent
        - Paper001Heterogeneous.poset_d_square
        - Paper001Heterogeneous.vertex_selector_detector
        scope: Actual varying modules, corner embedding and strict-poset transport; graded Jacobi is written/native, not Lean.
      five_derivations_receipt: code/five_derivations_verification.json
  - claim_id: PO001-C17
    slug: lax_2_presheaf_pentagon_coherence
    record_kind: mathematical_claim
    claim_kind: theorem
    title: 'Theorem 4.2: Four-Term Operator Comparison'
    statement: Associativity gives r_ba K_dcb + K_dba = K_dca + K_cba r_dc. This is not a construction of compositor 2-cells or a lax 2-presheaf.
      Section 4.2a adds an observed locally thin 2-category with kernel-preserving 1-cells, invisible comparison 2-cells, units, interchange and
      pentagon; arbitrary visible defects are refused.
    claim_status: CONDITIONAL
    proof_status: PROSE_PROOF
    mechanization_status: FINITE_PYTHON_FIXTURES
    applicability: UNIVERSAL_FINITE_POSET
    release_criticality:
      level: CORE
      blocker_if_invalid: true
    authority_effect: None
    paper_pointer:
      section: §4.2
      heading: Theorem 4.2
    evidence:
      python_tests:
      - code/tests/test_cohomology_quotient.py::test_operator_cocycle_identity_linear_chain
      - code/tests/test_observed_transport.py::test_typed_2cells_mixed_horizontal_term_interchange_and_visible_refusals
      - code/tests/test_observed_transport.py::test_observer_sensitive_lax_compositors_units_and_full_pentagon
      current_replay_receipt: code/five_derivations_verification.json
      lean_scope: TransportIdentities.lean checks ring comparison and interchange kernels, not the entire typed 2-category.
  - claim_id: "PO001-C18"
    slug: "coda_primal_dual_zero_gap_certification"
    record_kind: "mathematical_claim"
    claim_kind: "theorem"
    title: "Theorem 4.3: Exact Primal-Dual Distance-to-Image Certification"
    statement: "For a rational cochain Z and the declared rational matrix D of delta_1, min_t ||Z-Dt||_1 equals max_lambda lambda^T Z subject to D^T lambda=0 and ||lambda||_infinity<=1. An equal-objective feasible pair certifies this finite LP, not a generic H^2 class."
    claim_status: "CONDITIONAL"
    proof_status: "PROSE_PROOF"
    mechanization_status: "FINITE_PYTHON_FIXTURES"
    applicability: "UNIVERSAL_FINITE_POSET"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§4.3"
      heading: "Theorem 4.3"
    evidence:
      python_tests:
        - "code/tests/test_coda_dual_witness.py::test_obstructed_cochain_positive_phi1_zero_gap"

  - claim_id: "PO001-C19"
    slug: "master_normal_form_factorization"
    record_kind: "mathematical_claim"
    claim_kind: "theorem"
    title: "Theorem 4.4: Cover-Preserving Additive Normal Form"
    statement: "If and only if all saturated cover-path products agree, a unique flat cover extension exists. Its additive normal form retains both mixed terms. §4.4a separately classifies the declared vertexwise GL action: an orbit meets the flat locus iff already flat. Neither norm optimality nor this action supplies arbitrary physical rectification."
    claim_status: "CONDITIONAL"
    proof_status: "PROSE_PROOF"
    mechanization_status: "FINITE_PYTHON_FIXTURES"
    applicability: "FINITE_POSET_WITH_PATH_INDEPENDENT_COVERS"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§4.4"
      heading: "Theorem 4.4"
    evidence:
      python_tests:
        - "code/tests/test_review_boundaries.py::test_master_normal_form_decomposition_on_commuting_covers"
        - "code/tests/test_review_boundaries.py::test_master_normal_form_requires_commuting_cover_paths"
        - "code/tests/test_review_boundaries.py::test_normal_form_curvature_keeps_mixed_terms_on_longer_triples"
        - "code/tests/test_gauge_rectification.py::test_unique_flat_cover_extension_and_path_obstruction"
        - "code/tests/test_gauge_rectification.py::test_vertex_gauge_intertwines_all_operations_and_retains_nonzero_curvature"
        - "code/tests/test_gauge_rectification.py::test_cover_replacement_is_distinct_from_gauge_rectification"
        - "code/tests/test_gauge_rectification.py::test_l1_minimizers_do_not_define_a_canonical_gauge"
      supplementary_lean:
        module: "lean4/AllDegreeCurvature.lean"
        declarations: ["Paper001AllDegree.ParityDGA.invertible_endpoints_preserve_zero"]
        scope: "Invertible endpoint factors preserve zero; no formalization of arbitrary-poset path completion or physical gauge availability."
      replay_receipt: "code/operator_incidence_verification.json"

  - claim_id: "PO001-C20"
    slug: "prime_triad_bounded_curvature_routing"
    record_kind: "mathematical_claim"
    claim_kind: "theorem"
    title: "Theorem 4.5: Prime Triad Bounded-Curvature Routing Law"
    statement: "The finite routing model halts when its declared budget is exceeded and records a hashed tombstone. Hashing is not authentication or a completeness proof."
    claim_status: "CONDITIONAL"
    proof_status: "PROSE_PROOF"
    mechanization_status: "FINITE_PYTHON_FIXTURES"
    applicability: "DECLARED_FINITE_ROUTING_MODEL"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§4.5"
      heading: "Theorem 4.5"
    evidence:
      python_tests:
        - "code/tests/test_prime_triad_router.py::test_prime_002_curved_system_halts_when_budget_exceeded"

  - claim_id: "PO001-C21"
    slug: "ddc_operational_commutator"
    record_kind: "mathematical_claim"
    claim_kind: "theorem"
    title: "Theorem 4.6: DDC Operational Commutator on Poset Lattices"
    statement: "8-letter DDC rune alphabet diamond operational commutator [[Lambda, D]] evaluates identically to diamond holonomy defect K_{b1} - K_{b2}."
    claim_status: "CONDITIONAL"
    proof_status: "PROSE_PROOF"
    mechanization_status: "FINITE_PYTHON_FIXTURES"
    applicability: "UNIVERSAL_FINITE_POSET"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§4.6"
      heading: "Theorem 4.6"
    evidence:
      python_tests:
        - "code/tests/test_ddc_and_downmap_mutations.py::test_ddc_diamond_commutator_flat_vs_curved"

  - claim_id: PO001-C22
    slug: distinction_collapse_loss_ledger_bound
    record_kind: mathematical_claim
    claim_kind: model_consequence
    title: 'Statement 4.7: Declared Cost-Two Ledger Charge'
    statement: The model assigns charge 2m to m collapsed active protected records. Its legacy induced_curvature_norm field stores this charge;
      an independently measured operator-norm lower bound is not derived. Section 4.7a refutes a positive operator-curvature floor even for a positive
      normalized contractive projection. Section 4.7b establishes sharp floors under independently measured direct-collapse and composed-path separation
      premises. Sections 4.7c-d derive the minimal finite linear question report, unique kernel-preserving descent, and the actual weighted telescoping
      path bound; prices and native operational admission are separate.
    claim_status: MODEL_CONSEQUENCE
    proof_status: IMPLEMENTATION_AND_DECLARED_CONVENTION
    mechanization_status: FINITE_PYTHON_FIXTURES
    applicability: DECLARED_COST_TWO_LEDGER
    release_criticality:
      level: CORE
      blocker_if_invalid: true
    authority_effect: None
    paper_pointer:
      section: §4.7
      heading: Statement 4.7
    evidence:
      python_tests:
      - code/tests/test_ddc_and_downmap_mutations.py::test_symbol_game_downmap_distinction_collapse_and_loss_ledger
      - code/tests/test_loss_curvature.py::test_stochastic_flat_projection_erases_protected_question
      - code/tests/test_loss_curvature.py::test_sharp_bound_is_scale_sensitive
      - code/tests/test_observed_transport.py::test_minimal_question_report_unique_descent_and_functorial_composition
      - code/tests/test_observed_transport.py::test_path_bound_is_sharp_and_unweighted_local_budget_is_insufficient
      - code/tests/test_observed_transport.py::test_noncommuting_heterogeneous_paths_and_malformed_profiles
      concrete_lean:
        module: lean4/FlatLossAndCurvature.lean
        scope: Exact idempotence, zero curvature, protected-question loss, positivity and normalization of the supplied 3x3 projection; general
          norm inequalities are written proofs.
      current_replay_receipt: code/five_derivations_verification.json
  - claim_id: "PO001-C23"
    slug: "simplicial_regge_bianchi_equivalence"
    record_kind: "mathematical_claim"
    claim_kind: "theorem"
    title: "Theorem 4.8: Simplicial Face-Poset Operator Cocycle"
    statement: "Theorem 3.6 gives delta_2 K=0 on face-poset four-chains with declared linear restrictions. No Regge deficit-angle or geometric Bianchi equivalence is derived."
    claim_status: "CONDITIONAL"
    proof_status: "PROSE_PROOF"
    mechanization_status: "FINITE_PYTHON_FIXTURES"
    applicability: "SIMPLICIAL_COMPLEX"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§4.8"
      heading: "Theorem 4.8"
    evidence:
      python_tests:
        - "code/tests/test_regge_face_poset.py::test_regge_bianchi_identity_across_dimensions"

  - claim_id: "PO001-C24"
    slug: "sheaf_contextuality_cech_curvature_equivalence"
    record_kind: "mathematical_claim"
    claim_kind: "theorem"
    title: "Theorem 4.9: Bell Global Probability Gluing Criterion"
    statement: "Gamma_context(e)=min_{p in Delta_16} ||e-M_glue p||_1 vanishes iff a nonnegative normalized global probability extension exists. Bell marginal maps are flat even for a PR box, whose separate stacked-context L1 distance is 2."
    claim_status: "CONDITIONAL"
    proof_status: "PROSE_PROOF"
    mechanization_status: "FINITE_PYTHON_FIXTURES"
    applicability: "MEASUREMENT_SCENARIO"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§4.9"
      heading: "Theorem 4.9"
    evidence:
      python_tests:
        - "code/tests/test_quantum_sheaf_contextuality.py::test_pr_box_maximal_contextuality"
        - "code/tests/test_review_boundaries.py::test_flat_bell_restrictions_do_not_imply_global_probability_extension"

  - claim_id: PO001-C25
    slug: rational_interval_enclosure
    record_kind: mathematical_claim
    claim_kind: example
    title: 'Example 4.10: Rational Enclosure of an Algebraic Number'
    statement: Exact squaring encloses 2(sqrt(2)-1) strictly between 828/1000 and 829/1000 with width 1/1000. This is an algebraic example, not
      arbitrary transcendental-input certification. Sections 4.10a-b prove rational containment, precision and conditional zero-exclusion for specified
      metric dihedral/deficit inputs, with typed resource refusals; no arbitrary-real zero decision is asserted. Section 4.10c derives metric normal
      transport for rational cosines/sines, oriented gluing, basepoint gauge conjugation and explicit K=W-I observation; identity holonomy does
      not recover an unwrapped deficit.
    claim_status: PROVEN_EXAMPLE
    proof_status: EXACT_CALCULATION
    mechanization_status: FINITE_PYTHON_FIXTURES
    applicability: SPECIFIED_ALGEBRAIC_EXPRESSION
    release_criticality:
      level: CORE
      blocker_if_invalid: true
    authority_effect: None
    paper_pointer:
      section: §4.10
      heading: Statement 4.10
    evidence:
      python_tests:
      - code/tests/test_review_boundaries.py::test_algebraic_contextuality_rational_enclosure
      - code/tests/test_certified_geometry.py::test_regular_and_obtuse_geometric_angles_are_metric_bound
      - code/tests/test_certified_geometry.py::test_closed_metric_star_has_verified_deficit_sign
      - code/tests/test_certified_geometry.py::test_flat_zero_is_retained_without_a_fabricated_separation_promise
      - code/tests/test_observed_transport.py::test_metric_to_angle_gluing_gauge_basepoint_and_winding_countermodel
      - code/tests/test_observed_transport.py::test_additive_operator_bianchi_does_not_force_metric_loop_identity
      scope: Written containment/stopping proofs and independent exact finite controls; transcendental estimates are not formalized in Lean.
      metric_transport_owner: omega_general_relativity::metric_hinge_transport
      five_derivations_receipt: code/five_derivations_verification.json
  - claim_id: "PO001-C26"
    slug: "exact_non_abelian_4d_simplicial_gauge_holonomy"
    record_kind: "mathematical_claim"
    claim_kind: "theorem"
    title: "Theorem 4.11: Exact Non-Abelian 4D Simplicial Gauge Holonomy"
    statement: "Exact cyclotomic field Q(zeta_8) representations certify Wilson loop holonomies, SU(2) and SO(4) non-abelian curvature defects, and trace gauge invariance on 4D simplicial complexes without floating-point error."
    claim_status: "CONDITIONAL"
    proof_status: "PROSE_PROOF"
    mechanization_status: "FINITE_PYTHON_FIXTURES"
    applicability: "FOUR_DIMENSIONAL_SIMPLICIAL_COMPLEX"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§4.11"
      heading: "Theorem 4.11"
    evidence:
      python_tests:
        - "code/tests/test_cyclotomic_gauge_4d.py::test_gauge_transformation_covariance_and_trace_invariance"

  - claim_id: "PO001-C27"
    slug: "discrete_non_abelian_bianchi_identity_4d_simplices"
    record_kind: "mathematical_claim"
    claim_kind: "corollary"
    title: "Corollary 4.11a: Ordered Tetrahedral Product Identity"
    statement: "Consistent unitary links with the declared orientation/order give the multiplicative tetrahedral product identity and its five-identity boundary consequence. Selected mutations are detected in noncommuting fixtures; mutation sensitivity is not an unrestricted property."
    claim_status: "CONDITIONAL"
    proof_status: "PROSE_PROOF"
    mechanization_status: "FINITE_PYTHON_FIXTURES"
    applicability: "FOUR_DIMENSIONAL_SIMPLICIAL_COMPLEX"
    release_criticality:
      level: "CORE"
      blocker_if_invalid: true
    authority_effect: "None"
    paper_pointer:
      section: "§4.11"
      heading: "Corollary 4.11a"
    evidence:
      python_tests:
        - "code/tests/test_cyclotomic_gauge_4d.py::test_four_simplex_discrete_bianchi_across_all_five_tetrahedra"


```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/LICENSE`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/LICENSE`
- sha256: `7052983657c83e345a4df01f570b25bdcc7cb91a34dcc55f34d59684e7154649`
- words: 170

```text
PO-001 — Covering-Edge Descent Complexes and Coherence Defects
Dual license. Copyright (c) 2026 Jeremy H. Carroll.

Text and figures: Creative Commons Attribution 4.0 International (CC-BY-4.0).

  Covers covering_edge_descent.md
  and its rendered .tex and .pdf, the claim ledger and change log, and the prose in README.md
  and docs/. You may share and adapt for any purpose provided appropriate credit is given,
  a link to the license is supplied, and changes are indicated. No additional restrictions
  may be applied.

  Summary:    https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode

Code and notebooks: Apache License 2.0.

  Covers code/, scripts/, jupyter_notebooks/ and lean4/.
  Licensed under the Apache License, Version 2.0. You may not use these files except in compliance
  with the License. Unless required by applicable law or agreed to in writing, software distributed
  under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND,
  either express or implied.

  Legal code: https://www.apache.org/licenses/LICENSE-2.0

This package authorizes nothing.
A license grants reuse rights. It is not a warranty that any mathematical claim in this package holds.

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/MANIFEST.sha256`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/MANIFEST.sha256`
- sha256: `ec67e502f26ee753acb23bc30fa2557d65ad94e080828ac9840624ce3a768080`
- words: 208

```text
ff1bf841bbcc86d6eb9d289db7fb79e302e20d9d236e287203ef01b8823bda25  covering_edge_descent_to_functorial_presheaves.md
7052983657c83e345a4df01f570b25bdcc7cb91a34dcc55f34d59684e7154649  LICENSE
a6cba85bc92e0cff7a450b1d873c0eaa2e9fc96bf472df0247a26bec77bf3ff9  LICENSE-CODE
c655a9ec9fab795e9fc7d5a786a9fbbb22edf156b242af07a4f0df14ba8fd789  README.md
603f2112824cd7ad86352f028975c9f49c9a171cf3129b4a8a7217ed979152a1  code/certified_geometry.py
2a1b34eb4bb0c37e71e301a821b0df79ee56596935a24c47a3d8438bf503625d  code/cochain_complex.py
5c6809995a3d8603efd0a066e67cab49180ffa3dd3ce9ed40ba5eff2af0413b5  code/cohomology_quotient.py
a198229b64cc7f55d223a36928b163eb0135bf71201a61dbcf1dd7a41ef990cd  code/covering_edge_descent_execution_receipt.json
3076a754e01cef225f0615575376d52970964c1aab92e00cb66fd6330084bf94  code/covering_edge_poset.py
d99297102ff45630e8f016a2dd60252684d5045e7050b2c75d545527841b736c  code/curvature_cochain.py
e2865240367b76c360d439d4574b81477478a0a19558ec39ad535d9858779c6f  code/curved_bicomplex.py
372823602f2af5d6d8fb42e9012e56c668aa6cbef72c7793ed020537465c6939  code/cyclotomic_gauge.py
0afd871732307259ee7297d394eadcf6c9a6c224d9e297a05fbbac97e37ea9d2  code/ddc_poset_trace.py
e95823da4ad9117986531d21b2ffe7ce96b1477c674eea30e73d84d33ff2addf  code/exact.py
3f2f5993669046bcc5a9be4ca0e0b22787328057310ad835a0057b62d78c32af  code/exact_coda_solver.py
a63f8407903e575d020c8a04a706f5713d3d2739c98cfb14abc517f57b49af40  code/exact_dual_witness_solver.py
4844aa6c2837fac355c451567cdfbcc48248e60dd324f4ac9fe9d621b56223bd  code/exactsym.py
b4e87d111a69d71285c92e20f431729ccf2061136e5bb2991a37b414ed979cab  code/five_derivations_verification.json
033b26845190e1a48cd4a0a815817d6bb13850bcbd0aa2f54a2726589977bd0f  code/loss_curvature.py
d4af6ac17224749b3744438b863dde38f314d2912c2bf51a3c1374a8d69f608b  code/loss_incidence_angles_artifacts.json
2e9828f7aa15f033bf3a1dbd88ff98413991690c08036b309df3902cb304ee60  code/loss_incidence_angles_verification.json
1cfe3791ddf8e683821f44c162f0993e1c59cef64079ce6666c4cc692ba7e1d5  code/monograph_narrative_harmonizer.py
ea2e3a9cbea830847eafd36e4629831e0091990a74d4a76ddc78e5b8db37ed9a  code/observed_transport.py
7ab53fbd907f8052b0816beb3336f7b2e425a4d94ae856a3d257e8de4bd43922  code/operator_incidence_dga.py
6603826c2f23d30a08e4facdd9ee784a7a5115cfe4cff7005b5b2c5efdef1204  code/operator_incidence_examples.py
7f3a119f2879507fe9c5cb754d13a303b0d3e9a0d1412ccd3f2e691f3a01859a  code/operator_incidence_pr_review.json
8cfde4afded2b93c017b70a0b7d29cf8857b1748e7afd80e4f694ffb2bcbd709  code/operator_incidence_verification.json
0bbe1ba42262f6b52333ee651dbb80b90af22e70ff73d59f1787710258609e6a  code/payload_quotient.py
5d6e606ea196f61fcb2eaa5e6f8805b6b91f32ba5e05a23e2b72bfa7bbc29b88  code/prime_triad_router.py
fd2abffadde6ed192d984523983e692435f30a0e07531852b600ea9dc7a97c62  code/quantum_sheaf_contextuality.py
63bab1c913a3b5313c5aa5ed0e8f62fd3246c8b5b43263ef02b39b75f119f253  code/regge_face_poset.py
149c0b984b5b4eea7d997511538e461c225daf4ebb13c8ce4a9c67c0f84e6e3e  code/restriction_system.py
0ab212419b04fc3bbbb1c3ec50b9117cfdb87cb0d81dacf779938c627ae92805  code/symbol_game_downmap.py
99b6eea4125592aa08a9e2c5a5137b51c1c6eef68d3f3a9a6c6c2c39587a9554  code/tests/conftest.py
7fea28cd54f5be096aaeb687059f96d6a9b67504c0d048b652e994f52df94c9a  code/tests/test_certified_geometry.py
fec1e4cb3e23fcf7363ca9d367f1078883b9488b7bd41c97d88af6b5c56dbb93  code/tests/test_coda_dual_witness.py
bcf52a7fccf4caf30cdb0ff19dc3d140d69a16535071edb1c074706ae1d201f8  code/tests/test_cohomology_quotient.py
9101264128968a706693cf77762b4ca8273ddf34337ff74db8b5d33ee0a04fec  code/tests/test_covering_edge_poset.py
abb55b7e7891b8743eecf717ba233b99ca2dfe0ba0dd979a4321e3aa58c62b65  code/tests/test_curvature_cochain.py
5600bb2f874e089dd769a872724907f098d3d07f7fa0ec2b7894f45877580c5e  code/tests/test_curved_bicomplex.py
42b317cfc9cceac8799423e084476e6d246707c11efadc7795ad93365a99bfe3  code/tests/test_cyclotomic_gauge_4d.py
4fda3d48c3f0db49fca97e2c8845e542556e09b4c63659f3cda5b012b787efc5  code/tests/test_ddc_and_downmap_mutations.py
ce0d766d871dae01edf3604999061f8726199ac5a70444d8b020a1e9de358ab0  code/tests/test_dual_witness.py
af073751b582776df8c5ac12ea72bd099c9f2c7b1b39102c6fd5a79e7d815165  code/tests/test_exactsym_coverage.py
2793809b9b1f9ee78a31d16927ca4e8f9be86bf174f69e22bd8f36f8e5acc8e2  code/tests/test_gauge_rectification.py
a4992bf8352e4c5ec9f8b3f9e4af7a2e9785c9868cfdd794735daeb36cf2b305  code/tests/test_loss_curvature.py
cb4a51d60716b1d1b12ff0c12a17ef30ad731be9124e10cf23cab6c5ece0109a  code/tests/test_observed_transport.py
2346c6f746f4477b4515d25d217e67fa74d5ac4a0f4e3c9b83b953325b88a2a9  code/tests/test_operator_incidence_dga.py
f3dc53d0738f9fff09dd14adb2b0ac753f2c56eb82546fdcdc748b18fed03b58  code/tests/test_package_replay.py
7b0280f911e22d0f4ab826fc666e239ccfa39289a3633f8c434a2ae9838cd471  code/tests/test_path_a_completion.py
4ce8c3ef53a1df57369cf756791bbe0b7791fb49cf1f493f16dc179348104568  code/tests/test_payload_quotient.py
9832bec9e5df53e6de42b8ed12bbfb855523cb36f9132252d50460a6d1da3a96  code/tests/test_po001_core.py
452bcc81a1e0fd1d16c4ec2bf0f90d56360178023d3fa2421683d3abb9151122  code/tests/test_prime_triad_router.py
8eacedb4c5ffa025235b67add2f99017e4ca47200bb42302cc77a37299cdc4c4  code/tests/test_quantum_sheaf_contextuality.py
7a8b76542e2123b50aa29db1dd46d17fb561244cf1a7ca07190fa0198070a94f  code/tests/test_regge_face_poset.py
afc1037bff308d8489afda2b409bd2649b07481850e2785f174c2f7a2041bec0  code/tests/test_review_boundaries.py
bc838580b9b1800260defa9ad22d30f5196dc37dad9a7272e0087fa56d0b6128  code/tests/test_theorem_falsification.py
ff1bf841bbcc86d6eb9d289db7fb79e302e20d9d236e287203ef01b8823bda25  covering_edge_descent.md
cded9b544f455cb3542065b22c9ee53f6e4e6fc2a5d2801dc27cc620c11072fe  covering_edge_descent.pdf
487431acd5354184d462d3a5db2274bf38e0ae09f09f911d0121298f16a5fb1f  covering_edge_descent.tex
6008e0f482732f11ebd84d349590d49c24281480ac4331784922bc9e2c2843a2  covering_edge_descent_change_log.md
8b20be61e61f1a6b2fa0dc8dfb9b547c00be72556bdfdc72821ffe090b1e2acd  covering_edge_descent_claim_ledger.md
d9d4a36470f2cf2123bd7247be7c34422af57491dfea144e2576f7ece69fe8ae  covering_edge_descent_claim_ledger.yaml
63f7f5fd05c33061b965a65f3a3f19e76a0c68ea7fe26e4b73d9cd0e1ce5da9b  docs/derivations_2026_10_14.md
92dd5010fa092892f67aef04f60bd62ee478f9a196930588f5e9bf542b32517c  docs/descriptions.md
bb1cb33403698a03dfc32f7db46244b399a3a9118ddc975d04bc91dce3a16e81  docs/five_connected_derivations_2026_10_14.md
c27c771343845fb99a530551adf5eccb421716977a729f85a544e06fce71d989  docs/loss_incidence_angles_2026_10_14.md
d1e442d1aaf04f47a295f7204b99da771efd57a0ee72c9607e1bf7e1e52f6d31  docs/quick_start.md
d0d33034810ac11a3eb3ec101128de072596f85b44229bc0e49f40e72b9ddbf7  docs/review_2026_10_02.md
6d76e3411811d67b344a391e01c198d23ae5737d4132eb3c5f6cf4977d3ef473  jupyter_notebooks/00_enter_po001.ipynb
7325faa7e55d87fd5d3391fbab8af8aa3fdf2960436f909a4c07d728e8181a04  lean4/AllDegreeCurvature.lean
eabd32e9158f40b79e9d336df9a829033ee338bf70449f1dd04ba791899b322b  lean4/AxiomAudit.lean
6810506c41d71dad44458bdeb679cac8dd63ca3dc41ede9da254d5443f284bf8  lean4/CODAWitnessStandalone.lean
7f3a8368cc0c72f4ead405baeef93887e2ee92452078f206352e79a93bf63a8c  lean4/Census.lean
a36be8a268d52ae6a285dc6bb261be7c72be0669c3d36926513eb1491ee8691d  lean4/CohomologyClass.lean
4035f7b3894f55d7b58ed05390b72557b3eee1ddf8a2a4959aa94bb3d383602c  lean4/ConcreteIncidence.lean
e293370673c3a7a750914101de978f9d4ec7b91610b5308ed80570ad99a8ec22  lean4/Core.lean
15b846108b96d3345dad5d90ed046c468121e36839a29a57f944080101c04b46  lean4/CurvatureCochain.lean
a24959ada58dcd1745b874ebc802cd731153a51139bbc40b7d2857e28d9aa679  lean4/CurvedDerivation.lean
ad3105a9e1ad5fb1162f2b248c7628dff928f2945108dde0634ae6cdbc74bddc  lean4/CurvedDerivationStandalone.lean
b9340b7506257701e8dd7ef8326c45a6a71e2bef104fd84b10d3216eba8e1fee  lean4/DualWitnessStandalone.lean
bae0816fb203dc228c031a9f89ebf63e44adcfbaa84e9e4421c0872381462c8b  lean4/FlatLossAndCurvature.lean
e14cd93b886eccc2c4307503b7e47787c8105ec58c0eadb281b8c6b5fe94cdfe  lean4/HeterogeneousIncidence.lean
91d772aa3e89db1bae296112dadea41950e01b30a1f786b60c4a4fdb5d52bb31  lean4/PrimeTriadRouterStandalone.lean
fa33fec04e96fd61733d387a792f205a8265063592be84dc444f4bad4aa19aae  lean4/PrimitiveDifference.lean
024abf5c436413b98bce75dd0cc59cd5f9ca8a0c37497030645afdf856a93da7  lean4/PrimitiveDifferenceLggr.lean
5be08eaa191329eb552cab9dc9e29464c021e5a50192128e91ce14dfd28b4756  lean4/README.md
4282992e52ed47af02c7b5dbc108866b1158a3c0b7f90b2d0d207a9736c3b210  lean4/ReggeBianchiStandalone.lean
97921367a0a8472acca63fe94a755597aa0136834631829bc9ce0e1c48754aa1  lean4/SheafContextualityStandalone.lean
d290dc8e65642b1739701682fd379511da82749d3cf175249e01039d1358236d  lean4/StrictCompletion.lean
95d8ea763628b04f6f225d5c10afe3092d7c13fdf7438b1c0cf96dd7fb51869a  lean4/TransportIdentities.lean
cee5e1cb974e0882a3ebf5badefec03e1fe12a53fee3f427e1e64f18b0293d31  lean4/axiom_report.txt
1a3b13c5950bfa08efcd2cc64bac27441421b8fae3cbe956e7e7879ff4a1421c  lean4/lake-manifest.json
4781e6ff995e91d2ab8d672e291b78ab3592c3601dda4c14bb1afc57adcee917  lean4/lakefile.lean
8733782dc070a99b312039cda424f601b80f3be6f6f512627da5ba25adc27632  lean4/lean-toolchain
e8f6419393103e55c4556614f6bfc8eb1daa8ea258fb4c44b7b5d9057e1f0bec  lean4/manifest.json
2efe9dfc83ed94233e7794654ef4cdc576eb541680708143f2d47da2bd00826b  pyproject.toml
1b321546884dd66a471d6b89dd29d6915e280bfadcdc6c2c59145ea8fb5166bf  scripts/build_paper.py
89ff62d1379012e3912935909fb35e55bf9b7d0ed5503e3d25227779e51b7a1a  scripts/obstruction-preamble.tex
404e004b986f06d651f4f999414416a99d01654821ed6a0e16be2d9b12360cf6  scripts/rebuild_release.py
3e244ae3fec7f8e6a214aa5a1106505aaef51375e3ba44d68e80b8d22ccc76f7  scripts/regen_sha256sums.py
c781f5e531b2b7b71cb5ae58d9176fdff0ca0802281ed5e9addcbb33f2196ee6  scripts/verify_package.py
e3b7d7a2f3b81c477e21b1b7cc086494a3f47932fe0cbaa2f2ccdc55abbc93cd  scripts/wrap_code.lua
19f3068c02154f1da03e66d030f9eac829cd98bfb2b5a0822250f0942e15e61f  zenodo_metadata.json

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/pyproject.toml`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/pyproject.toml`
- sha256: `2efe9dfc83ed94233e7794654ef4cdc576eb541680708143f2d47da2bd00826b`
- words: 107

```text
[build-system]
requires = ["setuptools>=61.0"]
build-backend = "setuptools.build_meta"

[project]
name = "po001-covering-edge-descent"
version = "2.0.0"
description = "Covering-Edge Descent Complexes, Functorial Presheaves, and Coherence Defects"
readme = "README.md"
license = { text = "Apache-2.0" }
authors = [{ name = "Jeremy H. Carroll" }]
requires-python = ">=3.11"
dependencies = [
    "numpy>=1.24.0",
    "pytest>=7.0.0",
    "PyYAML>=6.0",
]

[project.optional-dependencies]
notebooks = ["jupyter>=1.0.0", "ipywidgets>=8.0.0", "matplotlib>=3.7.0"]
dev = ["pytest-cov>=4.0.0", "mypy>=1.8"]

[tool.setuptools]
packages = []

[tool.pytest.ini_options]
testpaths = ["code/tests"]
pythonpath = ["code"]
addopts = "-p no:debugging"

[tool.coverage.run]
source = ["code"]
omit = ["*/tests/*", "*/__pycache__/*", "*/monograph_narrative_harmonizer.py"]

[tool.coverage.report]
fail_under = 90
show_missing = true
skip_empty = true

[tool.mypy]
files = ["code"]
python_version = "3.11"
warn_unused_ignores = false

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/README.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/README.md`
- sha256: `92c16a5a998bcccfcbd4035476a52bdce03170d0ffba6cc09c730efc353ab19a`
- words: 779

```markdown
# Covering-Edge Descent and Coherence Defects (PO-001)

**Title:** From Covering-Edge Descent Complexes to Functorial Presheaves and Coherence Defects

**Author:** Jeremy H. Carroll

**Status:** Pre-Print (v2.0), with working research supplement 2026-10-14; not redeposited

**Version:** 2.0.0

**License:** CC-BY-4.0 for prose/documents; Apache-2.0 for code.

**Zenodo upload:** <https://zenodo.org/uploads/23115851> (v2.0 Pre-Print; DOI: 10.5281/zenodo.23115851; former: <https://zenodo.org/records/20710765>)

Path A extends cover maps to a strict presheaf when all saturated-chain products agree. Path B declares comparable-pair maps and records their composition defect. The finite extensions retain separate hypotheses for the additive normal form, LP certificates, routing, distinction ledger, Bell gluing, and cyclotomic holonomies. A specified observed higher-coherence realization is now available; generic non-flat cohomology remains open.

The October 14 supplement proves the all-degree strict-chain curved algebra and classifies the declared vertexwise invertible gauge action: it cannot remove nonzero curvature. Flat cover extension is a separate operation, possible exactly under saturated-path agreement. The exact Rust owner, independent Python controls, supplementary Lean kernel and replay limits are described in [the derivation review](docs/derivations_2026_10_14.md).

The requested PR #959 review adds controls for unequal-length saturated paths
and exhaustive reference enumeration of the 219 labeled four-vertex posets.
Its [scoped receipt](code/operator_incidence_pr_review.json) records 10 Rust
tests, 50 focused Python controls, 25 surrounding regressions, 85 planning
checks and six supplementary Lean declarations. The original pin remains
unreplayed; the original derivation receipt and source archives are preserved.

The next [scoped derivation review](docs/loss_incidence_angles_2026_10_14.md) adds
the flat-loss countermodel and sharp measured path-separation bounds, concrete
strict-poset Lean proofs from definitions, and metric-bound rational dihedral/
deficit enclosures. The current focused Lean replay uses deliberately migrated
stable pins. Three reusable Rust owners and independent Python controls now
cover these calculations; historical archives remain unchanged.

## Reproduce the package checks

Python 3.11 or newer is required. Install the declared dependencies, then run the verifier:

``​`bash
python -m pip install -e .
python scripts/verify_package.py
``​`

The verifier checks the 27 claim IDs and titles, cited test functions, local file links, identical manuscript aliases, fresh ordinary-Python notebook assertions from two directories, the finite pytest suite, and `SHA256SUMS`. It does not run a Lean kernel or validate a Zenodo upload. See [the dated review](docs/review_2026_10_02.md) for results and limits. The script resolves its package location, so it can also be invoked by absolute path from another directory.

For individual checks:

``​`bash
python -m pytest -q -p no:cacheprovider
python scripts/regen_sha256sums.py --check
``​`

## Reading and evidence

| Surface | Files | Scope |
|---|---|---|
| Quick start | [Guide](docs/quick_start.md) | Core identities and common inference errors |
| Descriptions | [Descriptions](docs/descriptions.md) | Summary, core theorems, formal verification, and scope boundaries |
| Notebook | [00_enter_po001.ipynb](jupyter_notebooks/00_enter_po001.ipynb) | Asserted finite examples; run from package or notebook directory |
| Canonical manuscript | [Markdown](covering_edge_descent.md) | Current claims and scope fences |
| Reader formats | [PDF](covering_edge_descent.pdf), [TeX](covering_edge_descent.tex) | Built from canonical Markdown; TeX embeds its SHA-256 |
| Claim ledgers | [Markdown](covering_edge_descent_claim_ledger.md), [YAML](covering_edge_descent_claim_ledger.yaml) | 27 stable IDs with claim-specific evidence |
| Python | [Modules and tests](code/) | Exact finite rational/cyclotomic fixtures and counterexamples |
| Lean | [Source inventory and build limits](lean4/README.md) | 20 theorem/module sources plus the Lake file; selected current pinned elaboration; older roots not blanket-certified |
| Review | [Findings and validation](docs/review_2026_10_02.md) | Corrections, reproduced failures, and evidence boundaries |
| History | [Change log](covering_edge_descent_change_log.md) | Current correction supersedes broader historical release language |

The long directory-name Markdown file is an identical companion alias. The superseded upgrade plans have been removed. Their eight corrected residuals live under `MS-PO001-RESIDUAL` in the repository's research goal DAG. The all-degree algebra, declared GL gauge action, heterogeneous Lean transport, specified observed higher coherence and rational metric hinge bridge are derived under their exact scopes. The full native-history goal remains blocked; the new protected linear quotient and weighted path bounds are prerequisites rather than its completion. The planning review records the scopes and rejected stronger claims. `code/monograph_narrative_harmonizer.py` is an authoring utility rather than a verifier and is not part of the reader-build pipeline.

## Rebuild the reader formats

Install Pandoc and XeLaTeX with the packages named in the bundled preamble, then run:

``​`bash
python scripts/build_paper.py
python scripts/regen_sha256sums.py
python scripts/verify_package.py
``​`

The builder writes TeX and PDF only after successful compilation, fixes the source-date epoch, rejects missing glyphs, and reports overfull boxes for inspection. Rendering is an artifact check, not mathematical evidence. The Lean toolchain and dependency pins are separate; [Lean instructions](lean4/README.md) describe their replay.

## Five connected derivations

The [current supplement](docs/five_connected_derivations_2026_10_14.md) separates
written proofs, selected Lean kernels, bounded Rust execution and independent
Python controls. Reusable owners are `omega_homology::block_embedding`,
`omega_homology::observed_2category`, `omega_functional::protected_linear_quotient`,
`omega_functional::path_error` and `omega_general_relativity::metric_hinge_transport`.
The last requires rational normal rotations and records the branch information
that holonomy alone loses. The protected quotient is a finite linear instance
of WDP minimality, with no quantum-carrier inference.

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/SHA256SUMS`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/SHA256SUMS`
- sha256: `0be412bc5cb4584d24e3b23ebbc9d9696ae5a4166edb979a30ca84b77db9abb1`
- words: 210

```text
ff1bf841bbcc86d6eb9d289db7fb79e302e20d9d236e287203ef01b8823bda25  covering_edge_descent_to_functorial_presheaves.md
7052983657c83e345a4df01f570b25bdcc7cb91a34dcc55f34d59684e7154649  LICENSE
a6cba85bc92e0cff7a450b1d873c0eaa2e9fc96bf472df0247a26bec77bf3ff9  LICENSE-CODE
17d650f250cb82245ef1d3ffb44f43b6fb50571ac80bc25d4ae37781c3d7ebfa  MANIFEST.sha256
c655a9ec9fab795e9fc7d5a786a9fbbb22edf156b242af07a4f0df14ba8fd789  README.md
603f2112824cd7ad86352f028975c9f49c9a171cf3129b4a8a7217ed979152a1  code/certified_geometry.py
2a1b34eb4bb0c37e71e301a821b0df79ee56596935a24c47a3d8438bf503625d  code/cochain_complex.py
5c6809995a3d8603efd0a066e67cab49180ffa3dd3ce9ed40ba5eff2af0413b5  code/cohomology_quotient.py
a198229b64cc7f55d223a36928b163eb0135bf71201a61dbcf1dd7a41ef990cd  code/covering_edge_descent_execution_receipt.json
3076a754e01cef225f0615575376d52970964c1aab92e00cb66fd6330084bf94  code/covering_edge_poset.py
d99297102ff45630e8f016a2dd60252684d5045e7050b2c75d545527841b736c  code/curvature_cochain.py
e2865240367b76c360d439d4574b81477478a0a19558ec39ad535d9858779c6f  code/curved_bicomplex.py
372823602f2af5d6d8fb42e9012e56c668aa6cbef72c7793ed020537465c6939  code/cyclotomic_gauge.py
0afd871732307259ee7297d394eadcf6c9a6c224d9e297a05fbbac97e37ea9d2  code/ddc_poset_trace.py
e95823da4ad9117986531d21b2ffe7ce96b1477c674eea30e73d84d33ff2addf  code/exact.py
3f2f5993669046bcc5a9be4ca0e0b22787328057310ad835a0057b62d78c32af  code/exact_coda_solver.py
a63f8407903e575d020c8a04a706f5713d3d2739c98cfb14abc517f57b49af40  code/exact_dual_witness_solver.py
4844aa6c2837fac355c451567cdfbcc48248e60dd324f4ac9fe9d621b56223bd  code/exactsym.py
b4e87d111a69d71285c92e20f431729ccf2061136e5bb2991a37b414ed979cab  code/five_derivations_verification.json
033b26845190e1a48cd4a0a815817d6bb13850bcbd0aa2f54a2726589977bd0f  code/loss_curvature.py
d4af6ac17224749b3744438b863dde38f314d2912c2bf51a3c1374a8d69f608b  code/loss_incidence_angles_artifacts.json
2e9828f7aa15f033bf3a1dbd88ff98413991690c08036b309df3902cb304ee60  code/loss_incidence_angles_verification.json
1cfe3791ddf8e683821f44c162f0993e1c59cef64079ce6666c4cc692ba7e1d5  code/monograph_narrative_harmonizer.py
ea2e3a9cbea830847eafd36e4629831e0091990a74d4a76ddc78e5b8db37ed9a  code/observed_transport.py
7ab53fbd907f8052b0816beb3336f7b2e425a4d94ae856a3d257e8de4bd43922  code/operator_incidence_dga.py
6603826c2f23d30a08e4facdd9ee784a7a5115cfe4cff7005b5b2c5efdef1204  code/operator_incidence_examples.py
7f3a119f2879507fe9c5cb754d13a303b0d3e9a0d1412ccd3f2e691f3a01859a  code/operator_incidence_pr_review.json
8cfde4afded2b93c017b70a0b7d29cf8857b1748e7afd80e4f694ffb2bcbd709  code/operator_incidence_verification.json
0bbe1ba42262f6b52333ee651dbb80b90af22e70ff73d59f1787710258609e6a  code/payload_quotient.py
5d6e606ea196f61fcb2eaa5e6f8805b6b91f32ba5e05a23e2b72bfa7bbc29b88  code/prime_triad_router.py
fd2abffadde6ed192d984523983e692435f30a0e07531852b600ea9dc7a97c62  code/quantum_sheaf_contextuality.py
63bab1c913a3b5313c5aa5ed0e8f62fd3246c8b5b43263ef02b39b75f119f253  code/regge_face_poset.py
149c0b984b5b4eea7d997511538e461c225daf4ebb13c8ce4a9c67c0f84e6e3e  code/restriction_system.py
0ab212419b04fc3bbbb1c3ec50b9117cfdb87cb0d81dacf779938c627ae92805  code/symbol_game_downmap.py
99b6eea4125592aa08a9e2c5a5137b51c1c6eef68d3f3a9a6c6c2c39587a9554  code/tests/conftest.py
7fea28cd54f5be096aaeb687059f96d6a9b67504c0d048b652e994f52df94c9a  code/tests/test_certified_geometry.py
fec1e4cb3e23fcf7363ca9d367f1078883b9488b7bd41c97d88af6b5c56dbb93  code/tests/test_coda_dual_witness.py
bcf52a7fccf4caf30cdb0ff19dc3d140d69a16535071edb1c074706ae1d201f8  code/tests/test_cohomology_quotient.py
9101264128968a706693cf77762b4ca8273ddf34337ff74db8b5d33ee0a04fec  code/tests/test_covering_edge_poset.py
abb55b7e7891b8743eecf717ba233b99ca2dfe0ba0dd979a4321e3aa58c62b65  code/tests/test_curvature_cochain.py
5600bb2f874e089dd769a872724907f098d3d07f7fa0ec2b7894f45877580c5e  code/tests/test_curved_bicomplex.py
42b317cfc9cceac8799423e084476e6d246707c11efadc7795ad93365a99bfe3  code/tests/test_cyclotomic_gauge_4d.py
4fda3d48c3f0db49fca97e2c8845e542556e09b4c63659f3cda5b012b787efc5  code/tests/test_ddc_and_downmap_mutations.py
ce0d766d871dae01edf3604999061f8726199ac5a70444d8b020a1e9de358ab0  code/tests/test_dual_witness.py
af073751b582776df8c5ac12ea72bd099c9f2c7b1b39102c6fd5a79e7d815165  code/tests/test_exactsym_coverage.py
2793809b9b1f9ee78a31d16927ca4e8f9be86bf174f69e22bd8f36f8e5acc8e2  code/tests/test_gauge_rectification.py
a4992bf8352e4c5ec9f8b3f9e4af7a2e9785c9868cfdd794735daeb36cf2b305  code/tests/test_loss_curvature.py
cb4a51d60716b1d1b12ff0c12a17ef30ad731be9124e10cf23cab6c5ece0109a  code/tests/test_observed_transport.py
2346c6f746f4477b4515d25d217e67fa74d5ac4a0f4e3c9b83b953325b88a2a9  code/tests/test_operator_incidence_dga.py
f3dc53d0738f9fff09dd14adb2b0ac753f2c56eb82546fdcdc748b18fed03b58  code/tests/test_package_replay.py
7b0280f911e22d0f4ab826fc666e239ccfa39289a3633f8c434a2ae9838cd471  code/tests/test_path_a_completion.py
4ce8c3ef53a1df57369cf756791bbe0b7791fb49cf1f493f16dc179348104568  code/tests/test_payload_quotient.py
9832bec9e5df53e6de42b8ed12bbfb855523cb36f9132252d50460a6d1da3a96  code/tests/test_po001_core.py
452bcc81a1e0fd1d16c4ec2bf0f90d56360178023d3fa2421683d3abb9151122  code/tests/test_prime_triad_router.py
8eacedb4c5ffa025235b67add2f99017e4ca47200bb42302cc77a37299cdc4c4  code/tests/test_quantum_sheaf_contextuality.py
7a8b76542e2123b50aa29db1dd46d17fb561244cf1a7ca07190fa0198070a94f  code/tests/test_regge_face_poset.py
afc1037bff308d8489afda2b409bd2649b07481850e2785f174c2f7a2041bec0  code/tests/test_review_boundaries.py
bc838580b9b1800260defa9ad22d30f5196dc37dad9a7272e0087fa56d0b6128  code/tests/test_theorem_falsification.py
ff1bf841bbcc86d6eb9d289db7fb79e302e20d9d236e287203ef01b8823bda25  covering_edge_descent.md
cded9b544f455cb3542065b22c9ee53f6e4e6fc2a5d2801dc27cc620c11072fe  covering_edge_descent.pdf
487431acd5354184d462d3a5db2274bf38e0ae09f09f911d0121298f16a5fb1f  covering_edge_descent.tex
6008e0f482732f11ebd84d349590d49c24281480ac4331784922bc9e2c2843a2  covering_edge_descent_change_log.md
8b20be61e61f1a6b2fa0dc8dfb9b547c00be72556bdfdc72821ffe090b1e2acd  covering_edge_descent_claim_ledger.md
d9d4a36470f2cf2123bd7247be7c34422af57491dfea144e2576f7ece69fe8ae  covering_edge_descent_claim_ledger.yaml
63f7f5fd05c33061b965a65f3a3f19e76a0c68ea7fe26e4b73d9cd0e1ce5da9b  docs/derivations_2026_10_14.md
92dd5010fa092892f67aef04f60bd62ee478f9a196930588f5e9bf542b32517c  docs/descriptions.md
bb1cb33403698a03dfc32f7db46244b399a3a9118ddc975d04bc91dce3a16e81  docs/five_connected_derivations_2026_10_14.md
c27c771343845fb99a530551adf5eccb421716977a729f85a544e06fce71d989  docs/loss_incidence_angles_2026_10_14.md
d1e442d1aaf04f47a295f7204b99da771efd57a0ee72c9607e1bf7e1e52f6d31  docs/quick_start.md
d0d33034810ac11a3eb3ec101128de072596f85b44229bc0e49f40e72b9ddbf7  docs/review_2026_10_02.md
6d76e3411811d67b344a391e01c198d23ae5737d4132eb3c5f6cf4977d3ef473  jupyter_notebooks/00_enter_po001.ipynb
7325faa7e55d87fd5d3391fbab8af8aa3fdf2960436f909a4c07d728e8181a04  lean4/AllDegreeCurvature.lean
eabd32e9158f40b79e9d336df9a829033ee338bf70449f1dd04ba791899b322b  lean4/AxiomAudit.lean
6810506c41d71dad44458bdeb679cac8dd63ca3dc41ede9da254d5443f284bf8  lean4/CODAWitnessStandalone.lean
7f3a8368cc0c72f4ead405baeef93887e2ee92452078f206352e79a93bf63a8c  lean4/Census.lean
a36be8a268d52ae6a285dc6bb261be7c72be0669c3d36926513eb1491ee8691d  lean4/CohomologyClass.lean
4035f7b3894f55d7b58ed05390b72557b3eee1ddf8a2a4959aa94bb3d383602c  lean4/ConcreteIncidence.lean
e293370673c3a7a750914101de978f9d4ec7b91610b5308ed80570ad99a8ec22  lean4/Core.lean
15b846108b96d3345dad5d90ed046c468121e36839a29a57f944080101c04b46  lean4/CurvatureCochain.lean
a24959ada58dcd1745b874ebc802cd731153a51139bbc40b7d2857e28d9aa679  lean4/CurvedDerivation.lean
ad3105a9e1ad5fb1162f2b248c7628dff928f2945108dde0634ae6cdbc74bddc  lean4/CurvedDerivationStandalone.lean
b9340b7506257701e8dd7ef8326c45a6a71e2bef104fd84b10d3216eba8e1fee  lean4/DualWitnessStandalone.lean
bae0816fb203dc228c031a9f89ebf63e44adcfbaa84e9e4421c0872381462c8b  lean4/FlatLossAndCurvature.lean
e14cd93b886eccc2c4307503b7e47787c8105ec58c0eadb281b8c6b5fe94cdfe  lean4/HeterogeneousIncidence.lean
91d772aa3e89db1bae296112dadea41950e01b30a1f786b60c4a4fdb5d52bb31  lean4/PrimeTriadRouterStandalone.lean
fa33fec04e96fd61733d387a792f205a8265063592be84dc444f4bad4aa19aae  lean4/PrimitiveDifference.lean
024abf5c436413b98bce75dd0cc59cd5f9ca8a0c37497030645afdf856a93da7  lean4/PrimitiveDifferenceLggr.lean
5be08eaa191329eb552cab9dc9e29464c021e5a50192128e91ce14dfd28b4756  lean4/README.md
4282992e52ed47af02c7b5dbc108866b1158a3c0b7f90b2d0d207a9736c3b210  lean4/ReggeBianchiStandalone.lean
97921367a0a8472acca63fe94a755597aa0136834631829bc9ce0e1c48754aa1  lean4/SheafContextualityStandalone.lean
d290dc8e65642b1739701682fd379511da82749d3cf175249e01039d1358236d  lean4/StrictCompletion.lean
95d8ea763628b04f6f225d5c10afe3092d7c13fdf7438b1c0cf96dd7fb51869a  lean4/TransportIdentities.lean
cee5e1cb974e0882a3ebf5badefec03e1fe12a53fee3f427e1e64f18b0293d31  lean4/axiom_report.txt
1a3b13c5950bfa08efcd2cc64bac27441421b8fae3cbe956e7e7879ff4a1421c  lean4/lake-manifest.json
4781e6ff995e91d2ab8d672e291b78ab3592c3601dda4c14bb1afc57adcee917  lean4/lakefile.lean
8733782dc070a99b312039cda424f601b80f3be6f6f512627da5ba25adc27632  lean4/lean-toolchain
e8f6419393103e55c4556614f6bfc8eb1daa8ea258fb4c44b7b5d9057e1f0bec  lean4/manifest.json
2efe9dfc83ed94233e7794654ef4cdc576eb541680708143f2d47da2bd00826b  pyproject.toml
1b321546884dd66a471d6b89dd29d6915e280bfadcdc6c2c59145ea8fb5166bf  scripts/build_paper.py
89ff62d1379012e3912935909fb35e55bf9b7d0ed5503e3d25227779e51b7a1a  scripts/obstruction-preamble.tex
404e004b986f06d651f4f999414416a99d01654821ed6a0e16be2d9b12360cf6  scripts/rebuild_release.py
3e244ae3fec7f8e6a214aa5a1106505aaef51375e3ba44d68e80b8d22ccc76f7  scripts/regen_sha256sums.py
c781f5e531b2b7b71cb5ae58d9176fdff0ca0802281ed5e9addcbb33f2196ee6  scripts/verify_package.py
e3b7d7a2f3b81c477e21b1b7cc086494a3f47932fe0cbaa2f2ccdc55abbc93cd  scripts/wrap_code.lua
19f3068c02154f1da03e66d030f9eac829cd98bfb2b5a0822250f0942e15e61f  zenodo_metadata.json

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/zenodo_metadata.json`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/zenodo_metadata.json`
- sha256: `d4742a4be68144f636d2f982abefb7f5bfc2744c89de725582133bccc1828e52`
- words: 259

```json
{
  "title": "From Covering-Edge Descent Complexes to Functorial Presheaves and Coherence Defects",
  "upload_type": "publication",
  "publication_type": "preprint",
  "description": "<p><strong>Title.</strong> From Covering-Edge Descent Complexes to Functorial Presheaves and Coherence Defects (PO-001)</p><p><strong>Abstract.</strong> Covering-edge descent data on a finite poset assigns restriction maps only to adjacent comparable elements. A strict presheaf extension requires path independence of all saturated-chain composites (Path A). Alternatively, declaring maps on every comparable pair gives the composition defect K_{c,b,a} = r_{b,a} ∘ r_{c,b} − r_{c,a} (Path B). We show (d₁ d₀ s)_{c,b,a} = K_{c,b,a}(s(c)), characterize the flat locus, and compute the degree-3 boundary of the section-valued curvature. The operator identity δ₂ K = 0 holds without flatness, whereas δ₂ δ₁ T = K ∘ T − T ∘ K can be nonzero; a generic H² quotient therefore remains unavailable.</p><p><strong>Version / DOI chain.</strong><br>- Concept DOI: <code>10.5281/zenodo.20710764</code><br>- Latest published (v1.0): <code>10.5281/zenodo.20710765</code><br>- This deposit: <strong>new version</strong> (suggested label v2.0) — write back DOI after mint</p>",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "access_right": "open",
  "license": "cc-by-4.0",
  "keywords": [
    "covering-edge descent",
    "functorial presheaves",
    "coherence defects",
    "composition curvature",
    "coboundary identity",
    "operator cocycle",
    "higher coherence",
    "simplicial holonomy",
    "Bell contextuality",
    "Lean 4"
  ],
  "publication_date": "2026-10-02",
  "version": "2.0.0",
  "language": "eng",
  "notes": "Preprint candidate for PO-001 (Version 2.0.0). Upgrades covering-edge descent to strict functorial completion and operator cocycle geometry. Authority status: None. Text is CC-BY-4.0; code and Lean 4 formalization are Apache-2.0.",
  "related_identifiers": [
    {
      "identifier": "10.5281/zenodo.20710765",
      "relation": "isNewVersionOf",
      "resource_type": "publication-preprint",
      "scheme": "doi"
    },
    {
      "identifier": "10.5281/zenodo.20710764",
      "relation": "isVersionOf",
      "resource_type": "publication-preprint",
      "scheme": "doi"
    },
    {
      "identifier": "private-upstream",
      "relation": "isDerivedFrom",
      "resource_type": "software",
      "scheme": "url"
    }
  ]
}

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/covering_edge_descent_execution_receipt.json`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/covering_edge_descent_execution_receipt.json`
- sha256: `a198229b64cc7f55d223a36928b163eb0135bf71201a61dbcf1dd7a41ef990cd`
- words: 238

```json
{
  "receipt_schema": "omega.covering_edge_descent.execution_receipt.v1",
  "benchmark_name": "Covering Edge Descent to Functorial Presheaves Verification Suite",
  "paper_id": "PO-001",
  "version": "2.0.0",
  "timestamp_utc": "2026-09-27T23:13:00Z",
  "scenarios": [
    {
      "name": "Diamond Poset Commuting Path A Strict Presheaf Completion",
      "poset_elements": ["bot", "x", "y", "top"],
      "covering_edges": [["bot", "x"], ["bot", "y"], ["x", "top"], ["y", "top"]],
      "initial_defect_K": "0",
      "steps": [
        {
          "step": "verify_diamond_property",
          "diamonds_count": 1,
          "is_diamond_closed": true
        },
        {
          "step": "evaluate_path_a_commutation",
          "independent_diamond_verified": true,
          "commuting": true
        },
        {
          "step": "compute_path_a_completion",
          "completion_status": "StrictPresheafConstructed",
          "differential_identity": "d1_d0_eq_0"
        }
      ]
    },
    {
      "name": "Diamond Poset Non-Commuting Path B Curvature Cochain",
      "poset_elements": ["bot", "x", "y", "top"],
      "covering_edges": [["bot", "x"], ["bot", "y"], ["x", "top"], ["y", "top"]],
      "initial_defect_K": "NonZero",
      "steps": [
        {
          "step": "evaluate_path_b_curvature",
          "K_bot_x_top": "1",
          "is_flat": false
        },
        {
          "step": "verify_theorem_3_2_differential_defect",
          "identity": "d1_d0_eq_K",
          "verified": true
        },
        {
          "step": "verify_degree_3_boundary_identity",
          "identity": "d2_K_eq_0",
          "verified": true
        }
      ]
    },
    {
      "name": "Primitive Difference LGGR Quotient Boundary Certification",
      "poset_elements": ["bot", "x", "y", "top"],
      "steps": [
        {
          "step": "construct_primitive_difference",
          "delta_before": "1",
          "delta_after": "0"
        },
        {
          "step": "quotient_class_projection",
          "quotient_status": "ObstructionClassAdmitted",
          "lggr_boundary_admitted": true
        }
      ]
    },
    {
      "name": "Operator Cocycle and Generic H2 Obstruction",
      "poset_elements": ["bot", "x", "y", "top"],
      "steps": [
        {
          "step": "evaluate_unconditional_operator_cocycle",
          "identity": "delta_2_K_identically_zero",
          "verified_unconditional": true
        },
        {
          "step": "evaluate_delta1_image_membership",
          "c1_dim": 16,
          "c2_dim": 32,
          "diagnostic": "exact_im_delta1_membership_only",
          "exact_rational_elimination": true,
          "generic_h2_quotient_constructed": false
        },
        {
          "step": "verify_curved_complex_counterexample",
          "identity": "delta_2_delta_1_nonzero_on_nonflat_system",
          "exact_scalar_residual": 6,
          "open_h2_obligation": true
        }
      ]
    }
  ],
  "summary": {
    "total_scenarios": 4,
    "total_invariants_checked": 10,
    "violations_detected": 0,
    "open_obligations_remaining": 1,
    "status": "PASS_SCOPED_CHECKS_WITH_OPEN_H2_OBLIGATION"
  },
  "authority_effect": "None",
  "evidence_scope": "local exact finite replay; not a content digest or H2 proof"
}

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/five_derivations_verification.json`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/five_derivations_verification.json`
- sha256: `8bc5ffb291611f94a67d1f06cf4e8b4bfdd842626c7733453906c6a3782f6f37`
- words: 1485

```json
{
  "schema": "omega.po001.five-connected-derivations.v1",
  "authority_effect": "None",
  "client_date": "2026-10-14",
  "recorded_utc": "2026-10-14T05:59:38.134576+00:00",
  "base_commit": "cba7e58c0e7b4c38aef800efe320f635f47b12b1",
  "status": "PASS",
  "scope": [
    "Faithful heterogeneous endpoint-Hom and intrinsic strict-poset Lean transport.",
    "Specified observed locally thin 2-category, normal lax functor, units and pentagon.",
    "Metric-oriented rational normal transport with explicit basepoint/observation and winding countermodel.",
    "Minimal protected finite linear quotient and unique functorial descent.",
    "Actual finite path telescoping and sharp measured weighted norm bound."
  ],
  "limits": [
    "No whole-package Lean build; only listed roots and axiom reports.",
    "Graded Jacobi written/native, not newly Lean-formalized; ring comparison kernels do not formalize the full typed 2-category.",
    "Norm/RREF minimality and analytic geometry proofs are written, with bounded exact implementations.",
    "General algebraic/Lorentzian/global geometry, native Genesis/DDC history preservation, prices, positivity, composition and physical availability remain separate.",
    "No quantum-carrier reconstruction or publication deposit."
  ],
  "executions": [
    {
      "kind": "PYTHON_VERSION",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "--version"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "duration_seconds": 0.002,
      "output": "Python 3.12.14\n",
      "output_sha256": "4c3569f5da09975434dd9fd9a91fadbc4367a91d8f3c3fab59e9241ab9ee4bd8",
      "output_bytes": 15,
      "omitted_prefix": false,
      "status": "PASS"
    },
    {
      "kind": "RUST_VERSION",
      "command": [
        "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/rustc",
        "--version"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "duration_seconds": 0.016,
      "output": "rustc 1.99.0 (b940084d7 2026-09-28)\n",
      "output_sha256": "8dc912acd5bfeafc70b01b1d2a2afb0844afa02f5dba2f1ae8d5c212d005afb6",
      "output_bytes": 36,
      "omitted_prefix": false,
      "status": "PASS"
    },
    {
      "kind": "CARGO_VERSION",
      "command": [
        "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/cargo",
        "--version"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "duration_seconds": 0.006,
      "output": "cargo 1.99.0 (5f94df478 2026-08-27)\n",
      "output_sha256": "1f88eaf7fe1aaec83184752cf4c944cd22f00184136ff36a3e4c318cc60ef566",
      "output_bytes": 36,
      "omitted_prefix": false,
      "status": "PASS"
    },
    {
      "kind": "LEAN_VERSION",
      "command": [
        "/workspace/.toolchains/lean-4.34.0-linux/bin/lean",
        "--version"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "duration_seconds": 0.044,
      "output": "Lean (version 4.34.0, x86_64-unknown-linux-gnu, commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b, Release)\n",
      "output_sha256": "cf6e65bfc214882b1c13717aae89d383a03f6bcf5c96dfbae13368cd3e07ff9d",
      "output_bytes": 106,
      "omitted_prefix": false,
      "status": "PASS"
    },
    {
      "kind": "LAKE_VERSION",
      "command": [
        "/workspace/.toolchains/lean-4.34.0-linux/bin/lake",
        "--version"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "duration_seconds": 0.048,
      "output": "Lake version 5.0.0-src+293d5d0 (Lean version 4.34.0)\n",
      "output_sha256": "242bb637d740597febf655395478ffc9020e35e53e3040d8a7055bf3de6f0541",
      "output_bytes": 53,
      "omitted_prefix": false,
      "status": "PASS"
    },
    {
      "kind": "PYTHON_TEST",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "-m",
        "pytest",
        "-o",
        "addopts=",
        "--import-mode=importlib",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_observed_transport.py",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_operator_incidence_dga.py",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_certified_geometry.py"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "duration_seconds": 6.201,
      "output": "============================= test session starts ==============================\nplatform linux -- Python 3.12.14, pytest-9.1.1, pluggy-1.6.0\nrootdir: atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves\nconfigfile: pyproject.toml\nplugins: anyio-4.14.2\ncollected 59 items\n\atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_observed_transport.py . [  1%]\n..........                                                               [ 18%]\atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_operator_incidence_dga.py . [ 20%]\n..................................                                       [ 77%]\atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_certified_geometry.py . [ 79%]\n............                                                             [100%]\n\n============================== 59 passed in 5.69s ==============================\n",
      "output_sha256": "77aaadfaa0e58e94b112b988a3a4050c251eb868740d3dc5e30a833e6d6df763",
      "output_bytes": 1359,
      "omitted_prefix": false,
      "status": "PASS"
    },
    {
      "kind": "RUST_TEST",
      "command": [
        "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/cargo",
        "test",
        "--offline",
        "--locked",
        "--manifest-path",
        "omega_engine/crates_rs/Cargo.toml",
        "-j",
        "1",
        "-p",
        "omega_functional",
        "--test",
        "observer_transport"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {
        "CARGO_HOME": "/workspace/.toolchains/cargo",
        "CARGO_TARGET_DIR": "/tmp/coda-rust-target",
        "CARGO_INCREMENTAL": "0",
        "CARGO_PROFILE_DEV_DEBUG": "0",
        "CARGO_PROFILE_TEST_DEBUG": "0",
        "RUSTC": "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/rustc"
      },
      "exit_code": 0,
      "duration_seconds": 2.87,
      "output": "   Compiling omega_functional v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_functional)\n    Finished `test` profile [unoptimized] target(s) in 2.85s\n     Running tests/observer_transport.rs (/tmp/coda-rust-target/debug/deps/observer_transport-ed847874bc4df038)\n\nrunning 6 tests\ntest incomplete_mismatched_paths_are_refused ... ok\ntest minimal_report_replays_original_questions_and_has_a_right_section ... ok\ntest quotient_transport_is_unique_functorial_and_refuses_visible_kernel_leakage ... ok\ntest zero_question_rank_and_malformed_data_receive_correct_results ... ok\ntest telescoping_terms_replay_for_heterogeneous_noncommuting_paths ... ok\ntest amplification_refutes_unweighted_local_budget_and_scalar_bounds_are_sharp ... ok\n\ntest result: ok. 6 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s\n\n",
      "output_sha256": "2976c1948fb255fec285c74b0bdb69c67cff1701f02be710141b9ed74b880f1c",
      "output_bytes": 860,
      "omitted_prefix": false,
      "status": "PASS"
    },
    {
      "kind": "RUST_TEST",
      "command": [
        "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/cargo",
        "test",
        "--offline",
        "--locked",
        "--manifest-path",
        "omega_engine/crates_rs/Cargo.toml",
        "-j",
        "1",
        "-p",
        "omega_homology",
        "--test",
        "observed_incidence",
        "--test",
        "restriction_dga"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {
        "CARGO_HOME": "/workspace/.toolchains/cargo",
        "CARGO_TARGET_DIR": "/tmp/coda-rust-target",
        "CARGO_INCREMENTAL": "0",
        "CARGO_PROFILE_DEV_DEBUG": "0",
        "CARGO_PROFILE_TEST_DEBUG": "0",
        "RUSTC": "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/rustc"
      },
      "exit_code": 0,
      "duration_seconds": 32.644,
      "output": "contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/prompt_intake_engine.contract.yaml [omega.file_contract.v1] urn:omega:engine:prompt_intake_engine:file:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/quantum_channel.contract.yaml [omega.file_contract.v1] urn:omega:qm:quantum_channel:file:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/quantum_density_engine.contract.yaml [omega.file_contract.v1] urn:omega:qm:quantum_density_engine:file:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/quantum_information_engine.contract.yaml [omega.file_contract.v1] urn:omega:qm:quantum_information_engine:file:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/reasoning_density_engine.contract.yaml [omega.file_contract.v1] urn:omega:qm:reasoning_density_engine:file:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/evaluation_hierarchy.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:evaluation_hierarchy:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/exact_repair.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:exact_repair:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/finite_qm_contract_v1.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_q:finite_qm_types:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/functional_lib.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:lib:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/gamma2.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:gamma2:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/hashes.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:hashes:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/lib.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_id_run:lib:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/observer.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:observer:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/observer_family.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:observer_family:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/observer_quotient.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:observer_quotient:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/obstruction_mass.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:obstruction_mass:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_discrete_deformation_algebra/discrete_deformation_algebra.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_discrete_deformation_algebra:discrete_deformation_algebra:v1.13.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_discrete_deformation_algebra/mub_cochain.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_discrete_deformation_algebra:mub_cochain:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_id_run.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_id_run:omega_id_run:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_kernel/digest.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_kernel:digest:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_kernel/exact.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_kernel:exact:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_kernel/obligation.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_kernel:obligation:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_kernel/observer.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_kernel:observer:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_kernel/residual.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_kernel:residual:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_q_admission.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_q:admission:v0.2.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_q_descent.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_q:descent:v0.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_q_ledger.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_q:ledger:v0.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_q_lib.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_q:lib:v0.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_q_packet.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_q:packet:v0.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_solvers/cdcl_sat_solver.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_solvers:cdcl_sat_solver:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_solvers/l1_obstruction_solver.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_solvers:l1_obstruction_solver:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_solvers/mcts_obstruction_solver.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_solvers:mcts_obstruction_solver:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_solvers/network_simplex_solver.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_solvers:network_simplex_solver:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_solvers/omega_solvers.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_solvers:crate:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_solvers/sheaf_cohomology_solver.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_solvers:sheaf_cohomology_solver:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_solvers/yang_mills_solver.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_solvers:yang_mills_solver:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_types/packet.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_types:packet:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_types/terminal_status.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_types:terminal_status:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_types/tolerant_float.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_types:tolerant_float:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/phi1.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:phi1:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/quotient_mass.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:quotient_mass:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/run.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_id_run:run:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/seed.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_id_run:seed:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/trichotomy.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:trichotomy:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/xi_diagnostic.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:xi_diagnostic:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/xi_tiebreak.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:xi_tiebreak:v1.1.0\n   Compiling omega_homology v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_homology)\n   Compiling omega_majorana v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_majorana)\n    Finished `test` profile [unoptimized] target(s) in 29.14s\n     Running tests/observed_incidence.rs (/tmp/coda-rust-target/debug/deps/observed_incidence-3204374bb0dce994)\n\nrunning 7 tests\ntest heterogeneous_corner_lift_is_faithful_and_preserves_composition ... ok\ntest horizontal_mixed_term_and_nontrivial_interchange_are_required ... ok\ntest full_questions_and_wrong_carrier_labels_refuse_unpaid_comparisons ... ok\ntest rectangular_curvature_is_detected_by_the_typed_vertex_selector ... ok\ntest compositor_associativity_and_five_way_pentagon_retain_nonzero_blind_curvature ... ok\ntest protected_2cells_have_units_vertical_horizontal_and_interchange_laws ... ok\ntest all_degree_block_cup_and_internal_deletion_match_independent_dense_expansion ... ok\n\ntest result: ok. 7 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.05s\n\n     Running tests/restriction_dga.rs (/tmp/coda-rust-target/debug/deps/restriction_dga-cf5636cc89004d4c)\n\nrunning 10 tests\ntest carrier_coverage_shape_scalar_and_degree_refusals ... ok\ntest flat_cover_extension_compares_saturated_paths_of_different_lengths ... ok\ntest flat_extension_is_unique_when_paths_agree_and_refuses_noncommuting_covers ... ok\ntest conditional_normal_form_retains_both_mixed_terms ... ok\ntest gauge_intertwines_product_differential_and_curvature ... ok\ntest l1_optimality_does_not_select_a_unique_representative ... ok\ntest vertex_selectors_detect_all_curvature_components ... ok\ntest all_degrees_nilpotence_curvature_and_nonvacuous_controls ... ok\ntest graded_leibniz_associativity_and_unit ... ok\ntest exact_graded_lie_bridge_and_odd_connection_sign ... ok\n\ntest result: ok. 10 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 3.42s\n\n",
      "output_sha256": "2edf3055f40756b83c4906bfcd6ae10367c7eb9914b10edab9416d537abf8c42",
      "output_bytes": 67675,
      "omitted_prefix": true,
      "status": "PASS"
    },
    {
      "kind": "RUST_TEST",
      "command": [
        "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/cargo",
        "test",
        "--offline",
        "--locked",
        "--manifest-path",
        "omega_engine/crates_rs/Cargo.toml",
        "-j",
        "1",
        "-p",
        "omega_general_relativity",
        "--test",
        "metric_hinge_transport",
        "--test",
        "certified_dihedral"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {
        "CARGO_HOME": "/workspace/.toolchains/cargo",
        "CARGO_TARGET_DIR": "/tmp/coda-rust-target",
        "CARGO_INCREMENTAL": "0",
        "CARGO_PROFILE_DEV_DEBUG": "0",
        "CARGO_PROFILE_TEST_DEBUG": "0",
        "RUSTC": "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/rustc"
      },
      "exit_code": 0,
      "duration_seconds": 8.197,
      "output": "   Compiling omega_homology v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_homology)\n   Compiling omega_holonomy v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_holonomy)\n   Compiling omega_general_relativity v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_general_relativity)\n    Finished `test` profile [unoptimized] target(s) in 8.04s\n     Running tests/certified_dihedral.rs (/tmp/coda-rust-target/debug/deps/certified_dihedral-61b31b7aa682a625)\n\nrunning 4 tests\ntest invalid_metrics_cycles_coverage_and_precision_fail_without_panics ... ok\ntest obtuse_normal_angle_uses_the_correct_pi_minus_atan_branch ... ok\ntest regular_simplex_angle_is_bound_to_its_exact_gram_data ... ok\ntest closed_metric_stars_give_positive_negative_or_unresolved_zero ... ok\n\ntest result: ok. 4 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.09s\n\n     Running tests/metric_hinge_transport.rs (/tmp/coda-rust-target/debug/deps/metric_hinge_transport-4923dd093a5c9bf6)\n\nrunning 5 tests\ntest explicit_poset_observation_is_w_minus_identity_not_an_unconditional_bianchi_identification ... ok\ntest holonomy_does_not_recover_an_unwrapped_deficit_without_branch_data ... ok\ntest irrational_normal_rotations_invalid_frames_and_forged_so4_are_refused ... ok\ntest metric_angles_oriented_gluing_and_common_basepoint_replay ... ok\ntest changing_local_frames_conjugates_the_loop_including_noncommuting_frames ... ok\n\ntest result: ok. 5 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.05s\n\n",
      "output_sha256": "6a0d704df1a952ab32cf4bec8984eb8631f0da254449bc3cc06564f591dd392a",
      "output_bytes": 1602,
      "omitted_prefix": false,
      "status": "PASS"
    },
    {
      "kind": "LEAN_DEPENDENCY",
      "command": [
        "/workspace/.toolchains/lean-4.34.0-linux/bin/lake",
        "env",
        "lean",
        "-o",
        ".lake/build/lib/lean/ConcreteIncidence.olean",
        "ConcreteIncidence.lean"
      ],
      "cwd": "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4",
      "environment": {
        "PATH": "/workspace/.toolchains/lean-4.34.0-linux/bin:/home/agent/.local/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin/override:/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/node/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin:/opt/codex/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin:/home/agent/.local/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin/fallback"
      },
      "exit_code": 0,
      "duration_seconds": 2.486,
      "output": "'Paper001Concrete.alternating_square' depends on axioms: [propext, Quot.sound]\n'Paper001Concrete.b_square' depends on axioms: [propext, Quot.sound]\n'Paper001Concrete.b_leibniz' depends on axioms: [propext, Quot.sound]\n'Paper001Concrete.cup_assoc' depends on axioms: [propext, Quot.sound]\n'Paper001Concrete.covariant_square' depends on axioms: [propext, Quot.sound]\n'Paper001Concrete.covariant_square_zero' depends on axioms: [propext, Quot.sound]\n'Paper001Concrete.restrict_extend' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Concrete.strict_subchain' does not depend on any axioms\n'Paper001Concrete.poset_covariant_square' depends on axioms: [propext, Quot.sound]\n'Paper001Concrete.poset_b_nilpotent' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Concrete.poset_leibniz' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Concrete.poset_d_square' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
      "output_sha256": "5c52f009a2175bad90a9dae2d1dd2153832812959aff9c5fadc349f88b789e5d",
      "output_bytes": 970,
      "omitted_prefix": false,
      "status": "PASS"
    },
    {
      "kind": "LEAN_ELABORATION",
      "command": [
        "/workspace/.toolchains/lean-4.34.0-linux/bin/lake",
        "env",
        "lean",
        "HeterogeneousIncidence.lean"
      ],
      "cwd": "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4",
      "environment": {
        "PATH": "/workspace/.toolchains/lean-4.34.0-linux/bin:/home/agent/.local/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin/override:/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/node/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin:/opt/codex/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin:/home/agent/.local/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin/fallback"
      },
      "exit_code": 0,
      "duration_seconds": 2.699,
      "output": "'Paper001Heterogeneous.extract_lift' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.lift_comp' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.embed_b' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.embed_cup' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.b_square' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.b_leibniz' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.covariant_square' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.vertex_selector_detector' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.embed_poset_cup' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.poset_b_nilpotent' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.poset_d_square' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
      "output_sha256": "9acadc741a84e18a87145ee7e2d05bb1f26da8203b2fd99fbff4410e0f8ca183",
      "output_bytes": 1064,
      "omitted_prefix": false,
      "status": "PASS"
    },
    {
      "kind": "LEAN_ELABORATION",
      "command": [
        "/workspace/.toolchains/lean-4.34.0-linux/bin/lake",
        "env",
        "lean",
        "TransportIdentities.lean"
      ],
      "cwd": "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4",
      "environment": {
        "PATH": "/workspace/.toolchains/lean-4.34.0-linux/bin:/home/agent/.local/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin/override:/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/node/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin:/opt/codex/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin:/home/agent/.local/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin/fallback"
      },
      "exit_code": 0,
      "duration_seconds": 1.813,
      "output": "'Paper001Transport.horizontal_mixed' depends on axioms: [propext]\n'Paper001Transport.horizontal_interchange' depends on axioms: [propext]\n'Paper001Transport.compositor_associativity' depends on axioms: [propext]\n'Paper001Transport.compositor_units' depends on axioms: [propext]\n'Paper001Transport.split_descent' depends on axioms: [propext]\n'Paper001Transport.split_unique' depends on axioms: [propext]\n'Paper001Transport.finite_path_telescoping' depends on axioms: [propext]\n",
      "output_sha256": "4e92cbbcd817c41522584df9c61c87359f93624e65c7da883b6085ece1f286bc",
      "output_bytes": 476,
      "omitted_prefix": false,
      "status": "PASS"
    },
    {
      "kind": "PYTHON_LINT",
      "command": [
        "/workspace/.toolchains/review-venv/bin/ruff",
        "check",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/observed_transport.py",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_observed_transport.py"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "duration_seconds": 0.007,
      "output": "All checks passed!\n",
      "output_sha256": "82b3e6a6c090a57601d22943bd23fca9218d1031dbe5a7b754092f9a156b4f18",
      "output_bytes": 19,
      "omitted_prefix": false,
      "status": "PASS"
    },
    {
      "kind": "LEAN_DEPENDENCY_PIN",
      "command": [
        "git",
        "rev-parse",
        "HEAD"
      ],
      "cwd": "/workspace/.toolchains/mathlib4-v4.34.0",
      "environment": {},
      "exit_code": 0,
      "duration_seconds": 0.002,
      "output": "5ed2965256430c3649e86755f9576b54eca72435\n",
      "output_sha256": "32cdc265134a1c8d482764d3fe02900f0f1f7f7899895ef0691000865651df5f",
      "output_bytes": 41,
      "omitted_prefix": false,
      "status": "PASS"
    },
    {
      "kind": "LEAN_EXTENDED_SELECTOR",
      "command": [
        "/workspace/.toolchains/lean-4.34.0-linux/bin/lake",
        "env",
        "lean",
        "HeterogeneousIncidence.lean"
      ],
      "cwd": "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4",
      "environment": {
        "PATH_prefix": "/workspace/.toolchains/lean-4.34.0-linux/bin"
      },
      "exit_code": 0,
      "output": "'Paper001Heterogeneous.extract_lift' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.lift_comp' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.embed_b' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.embed_cup' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.b_square' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.b_leibniz' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.covariant_square' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.vertex_selector_detector' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.covariant_selector_detector' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.embed_poset_cup' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.poset_b_nilpotent' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Heterogeneous.poset_d_square' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
      "output_bytes": 1175,
      "output_sha256": "2c064e09662e80d9f8be5d6a99a494224e2d54c74f24801f01a13e64bbcc4260",
      "status": "PASS"
    }
  ],
  "source_digests": {
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/observed_transport.py": "ea2e3a9cbea830847eafd36e4629831e0091990a74d4a76ddc78e5b8db37ed9a",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_observed_transport.py": "cb4a51d60716b1d1b12ff0c12a17ef30ad731be9124e10cf23cab6c5ece0109a",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/covering_edge_descent.md": "3e54dbf7ce8483f44bbe042368ad5cfb790e74e878591c9215558f101d91e215",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4/ConcreteIncidence.lean": "4035f7b3894f55d7b58ed05390b72557b3eee1ddf8a2a4959aa94bb3d383602c",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4/HeterogeneousIncidence.lean": "e14cd93b886eccc2c4307503b7e47787c8105ec58c0eadb281b8c6b5fe94cdfe",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4/TransportIdentities.lean": "95d8ea763628b04f6f225d5c10afe3092d7c13fdf7438b1c0cf96dd7fb51869a",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4/lean-toolchain": "8733782dc070a99b312039cda424f601b80f3be6f6f512627da5ba25adc27632",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4/lakefile.lean": "4781e6ff995e91d2ab8d672e291b78ab3592c3601dda4c14bb1afc57adcee917",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4/lake-manifest.json": "1a3b13c5950bfa08efcd2cc64bac27441421b8fae3cbe956e7e7879ff4a1421c",
    "omega_engine/crates_rs/omega_functional/src/protected_linear_quotient.rs": "30d0b0167012892f5e21bc1db08368f20822fd64513afcd9557e926fcff47216",
    "omega_engine/crates_rs/omega_functional/src/path_error.rs": "50d356f08b623d738062f6ed0358ea34dc376763644d3cc5715b75e7528c7adc",
    "omega_engine/crates_rs/omega_functional/tests/observer_transport.rs": "34c0710e8f31e62b054bc5dac1986b3e0d184f253620b6187eff14313d1b7080",
    "omega_engine/crates_rs/omega_homology/src/block_embedding.rs": "77d45a5195dd868dea92a23f93b66ea70cb4fe6930b25afb77ea86a4a4b93e63",
    "omega_engine/crates_rs/omega_homology/src/observed_2category.rs": "4c5fc884b49708c53f9e6852c22eb9365598ecb9bda68a05ae4fe62490476236",
    "omega_engine/crates_rs/omega_homology/src/restriction_dga.rs": "28b57a61fdacbf43acc2edf147db989118215d4e232b26eb50334765e8985d7c",
    "omega_engine/crates_rs/omega_homology/src/finite_poset.rs": "6eeade771501ba82b4a93726b56e87dca7e7788f0973bcf591e23d4523d68f04",
    "omega_engine/crates_rs/omega_homology/tests/observed_incidence.rs": "23559e4219db55bcfa51e0b426e4d3cb6fcd7d57ce71b9c6dbe74c78116415a6",
    "omega_engine/crates_rs/omega_homology/tests/restriction_dga.rs": "3aa4bcd1601cb34463de65be79b2e4adbbcf260110f6f99086f0e909d202be17",
    "omega_engine/crates_rs/omega_general_relativity/src/certified_dihedral.rs": "3d84054b6d04bf80499e7604241bf4a2e1b7f5c58f2e4e0bfe556b33506ae294",
    "omega_engine/crates_rs/omega_general_relativity/src/metric_hinge_transport.rs": "ec4bcb4a63f661397991f869c93846f240bb292f9b2fbca2fde07ce301d2e766",
    "omega_engine/crates_rs/omega_general_relativity/tests/certified_dihedral.rs": "dc7bc1ac105c41a19d7470e5dac6ad1b54c401deb5b2f2b9e578b781e5bd35e5",
    "omega_engine/crates_rs/omega_general_relativity/tests/metric_hinge_transport.rs": "826a8391c4dcb4ba1f473346e570230ebee4e1de8f56504817531a9d31ff4146",
    "omega_engine/crates_rs/Cargo.lock": "380365c99897ca811dd7999860577beec25dcf8801c20891a51c1a2889d9384f",
    "omega_engine/crates_rs/omega_functional/src/lib.rs": "24301be563e66c67a172dfb69d309ef78d0ae2e46bd15bf4b30110342311ab3d",
    "omega_engine/crates_rs/omega_homology/src/lib.rs": "48755936ef4074d8be7649fe0c19060e2847931a562386084b05017bb3e277d5",
    "omega_engine/crates_rs/omega_general_relativity/src/lib.rs": "4a06374456a299930c1d05b8897ac27615c821b577ad7c041251b52c3e867467"
  },
  "warning_scope": "Homology dev dependencies emit preexisting NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED warnings. They are not a pass for those contracts. Long warning output is tail-truncated with full byte count and SHA256; test exit codes and results are retained."
}

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/loss_incidence_angles_artifacts.json`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/loss_incidence_angles_artifacts.json`
- sha256: `d4af6ac17224749b3744438b863dde38f314d2912c2bf51a3c1374a8d69f608b`
- words: 77

```json
{
  "schema": "omega.po001.scoped-artifact-review.v1",
  "authority_effect": "None",
  "client_date": "2026-10-14",
  "status": "PASS",
  "canonical_sha256": "1265c3cefe20da8f58d5e526d450acd17f1b6d40a6b1756919a49b363c72e83b",
  "pdf_sha256": "168f30f9d0df2d087f7ffa7c6a134099c0e1d71e3fa9556624df75b037e13f63",
  "tex_sha256": "a4e6c7d921129c83d26b8c78a02f2364d45bcc3754eab51ecd2b4c32bcf45415",
  "validation": [
    "scripts/build_paper.py exited zero: Pandoc/XeLaTeX reader rebuild from current Markdown.",
    "check_evidence returned []: 27 stable claim IDs and titles, test pointers, local links, canonical alias and TeX source digest.",
    "Selected rendered proof pages visually inspected; no clipped formulas observed."
  ],
  "limits": [
    "No Zenodo deposit or blanket publication clearance.",
    "Historical source archives preserved; new working archive receives separate manifests."
  ]
}

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/loss_incidence_angles_verification.json`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/loss_incidence_angles_verification.json`
- sha256: `6f07f74ff492eb87bc6e05c340edc23da469ffa569b38f802ee730622a80e567`
- words: 4305

```json
{
  "schema": "omega.po001.loss-incidence-angle-verification.v1",
  "authority_effect": "None",
  "client_date": "2026-10-14",
  "recorded_utc": "2026-10-14T05:02:17.122008+00:00",
  "base_commit": "f6ee8d03cbc6e89b55f413281e2ed996b2305abf",
  "status": "PASS",
  "scope": [
    "Loss countermodel and sharp conditional path-separation controls.",
    "Concrete strict-poset common-ring positive-degree b, cup and D laws, plus concrete degree-zero square.",
    "Metric-bound finite geometric angle enclosures; containment and precision are written analytic proofs."
  ],
  "limits": [
    "Old rc1 dependency pair not replayed; selected current roots only, not a whole-package build.",
    "Heterogeneous endpoint-Hom block embedding and graded Jacobi not formalized here.",
    "No arbitrary-real zero decision or identification of metric deficit with operator K.",
    "No physical quantum-carrier derivation or deposit."
  ],
  "executions": [
    {
      "kind": "PYTHON_VERSION",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "--version"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "duration_seconds": 0.002,
      "output": "Python 3.12.14\n",
      "status": "PASS"
    },
    {
      "kind": "RUST_VERSION",
      "command": [
        "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/rustc",
        "--version"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "duration_seconds": 0.018,
      "output": "rustc 1.99.0 (b940084d7 2026-09-28)\n",
      "status": "PASS"
    },
    {
      "kind": "CARGO_VERSION",
      "command": [
        "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/cargo",
        "--version"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "duration_seconds": 0.005,
      "output": "cargo 1.99.0 (5f94df478 2026-08-27)\n",
      "status": "PASS"
    },
    {
      "kind": "LEAN_VERSION",
      "command": [
        "/workspace/.toolchains/lean-4.34.0-linux/bin/lean",
        "--version"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "duration_seconds": 0.041,
      "output": "Lean (version 4.34.0, x86_64-unknown-linux-gnu, commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b, Release)\n",
      "status": "PASS"
    },
    {
      "kind": "LAKE_VERSION",
      "command": [
        "/workspace/.toolchains/lean-4.34.0-linux/bin/lake",
        "--version"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "duration_seconds": 0.043,
      "output": "Lake version 5.0.0-src+293d5d0 (Lean version 4.34.0)\n",
      "status": "PASS"
    },
    {
      "kind": "RUST_TEST",
      "command": [
        "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/cargo",
        "test",
        "--offline",
        "--locked",
        "--manifest-path",
        "omega_engine/crates_rs/Cargo.toml",
        "-j",
        "1",
        "-p",
        "omega_functional",
        "--test",
        "loss_curvature"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {
        "CARGO_HOME": "/workspace/.toolchains/cargo",
        "CARGO_TARGET_DIR": "/tmp/coda-rust-target",
        "CARGO_INCREMENTAL": "0",
        "CARGO_PROFILE_DEV_DEBUG": "0",
        "CARGO_PROFILE_TEST_DEBUG": "0",
        "RUSTC": "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/rustc"
      },
      "exit_code": 0,
      "duration_seconds": 5.902,
      "output": "   Compiling omega_number_theory v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_number_theory)\n   Compiling omega_functional v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_functional)\n    Finished `test` profile [unoptimized] target(s) in 5.88s\n     Running tests/loss_curvature.rs (/tmp/coda-rust-target/debug/deps/loss_curvature-ca3496fc03241ce4)\n\nrunning 3 tests\ntest separation_bound_matches_rectangular_matrix_and_refuses_false_premises ... ok\ntest normalized_positive_contractive_projection_loses_a_question_at_zero_curvature ... ok\ntest sharp_separation_floors_and_rescaling_are_measured_from_actual_operators ... ok\n\ntest result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s\n\n",
      "status": "PASS"
    },
    {
      "kind": "RUST_TEST",
      "command": [
        "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/cargo",
        "test",
        "--offline",
        "--locked",
        "--manifest-path",
        "omega_engine/crates_rs/Cargo.toml",
        "-j",
        "1",
        "-p",
        "omega_number_theory",
        "--test",
        "certified_angles"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {
        "CARGO_HOME": "/workspace/.toolchains/cargo",
        "CARGO_TARGET_DIR": "/tmp/coda-rust-target",
        "CARGO_INCREMENTAL": "0",
        "CARGO_PROFILE_DEV_DEBUG": "0",
        "CARGO_PROFILE_TEST_DEBUG": "0",
        "RUSTC": "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/rustc"
      },
      "exit_code": 0,
      "duration_seconds": 0.087,
      "output": "    Finished `test` profile [unoptimized] target(s) in 0.06s\n     Running tests/certified_angles.rs (/tmp/coda-rust-target/debug/deps/certified_angles-bcc139feadbd2d58)\n\nrunning 3 tests\ntest untrusted_rationals_precision_and_negative_roots_are_refused ... ok\ntest dyadic_root_bounds_have_exact_squared_brackets_and_requested_width ... ok\ntest machin_pi_brackets_and_atan_range_identities ... ok\n\ntest result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s\n\n",
      "status": "PASS"
    },
    {
      "kind": "RUST_TEST",
      "command": [
        "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/cargo",
        "test",
        "--offline",
        "--locked",
        "--manifest-path",
        "omega_engine/crates_rs/Cargo.toml",
        "-j",
        "1",
        "-p",
        "omega_general_relativity",
        "--test",
        "certified_dihedral"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {
        "CARGO_HOME": "/workspace/.toolchains/cargo",
        "CARGO_TARGET_DIR": "/tmp/coda-rust-target",
        "CARGO_INCREMENTAL": "0",
        "CARGO_PROFILE_DEV_DEBUG": "0",
        "CARGO_PROFILE_TEST_DEBUG": "0",
        "RUSTC": "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/rustc"
      },
      "exit_code": 0,
      "duration_seconds": 10.454,
      "output": "   Compiling omega_functional v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_functional)\n   Compiling omega_homology v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_homology)\n   Compiling omega_holonomy v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_holonomy)\n   Compiling omega_general_relativity v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_general_relativity)\n    Finished `test` profile [unoptimized] target(s) in 10.34s\n     Running tests/certified_dihedral.rs (/tmp/coda-rust-target/debug/deps/certified_dihedral-61b31b7aa682a625)\n\nrunning 4 tests\ntest invalid_metrics_cycles_coverage_and_precision_fail_without_panics ... ok\ntest obtuse_normal_angle_uses_the_correct_pi_minus_atan_branch ... ok\ntest regular_simplex_angle_is_bound_to_its_exact_gram_data ... ok\ntest closed_metric_stars_give_positive_negative_or_unresolved_zero ... ok\n\ntest result: ok. 4 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.09s\n\n",
      "status": "PASS"
    },
    {
      "kind": "RUST_TEST",
      "command": [
        "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/cargo",
        "test",
        "--offline",
        "--locked",
        "--manifest-path",
        "omega_engine/crates_rs/Cargo.toml",
        "-j",
        "1",
        "-p",
        "omega_homology",
        "--test",
        "restriction_dga"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {
        "CARGO_HOME": "/workspace/.toolchains/cargo",
        "CARGO_TARGET_DIR": "/tmp/coda-rust-target",
        "CARGO_INCREMENTAL": "0",
        "CARGO_PROFILE_DEV_DEBUG": "0",
        "CARGO_PROFILE_TEST_DEBUG": "0",
        "RUSTC": "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/rustc"
      },
      "exit_code": 0,
      "duration_seconds": 33.797,
      "output": "   Compiling omega_number_theory v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_number_theory)\n   Compiling omega_functional v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_functional)\n   Compiling omega_policy v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_policy)\n   Compiling omega_types v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_types)\n   Compiling omega_contracts v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts)\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/analysis/signed_interval_reciprocal.contract.yaml (urn:omega:math:signed_interval_reciprocal:v0.1.0): omega_engine/crates_rs/omega_kernel/src/interval.rs defines none of: Interval::try_reciprocal, Interval::try_divide\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/category_theory/adjunction.contract.yaml (urn:omega:math:adjunction:v0.1.0): omega_engine/crates_rs/omega_category_theory/src/adjunction/mod.rs defines none of: Adjunction\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/category_theory/category.contract.yaml (urn:omega:math:category:v0.1.0): omega_engine/crates_rs/omega_category_theory/src/finite_category.rs defines none of: FiniteCategory, Category\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/category_theory/coend.contract.yaml (urn:omega:math:coend:v0.1.0): omega_engine/crates_rs/omega_category_theory/src/coend.rs defines none of: Coend\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/category_theory/composition_law.contract.yaml (urn:omega:math:composition_law:v0.1.0): omega_engine/crates_rs/omega_category_theory/src/finite_category_validation.rs defines none of: check_category_composition\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/category_theory/endomorphism.contract.yaml (urn:omega:math:endomorphism:v0.1.0): omega_engine/crates_rs/omega_category_theory/src/morphism.rs defines none of: Morphism\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/category_theory/extended_tqft.contract.yaml (urn:omega:math:extended_tqft:v0.1.0): omega_engine/crates_rs/omega_fusion_categories/src/modular.rs defines none of: ModularTensorCategory\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/category_theory/grothendieck_topology.contract.yaml (urn:omega:math:grothendieck_topology:v0.1.0): omega_engine/crates_rs/omega_category_theory/src/finite_category.rs defines none of: FiniteCategory\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/category_theory/identity_morphism.contract.yaml (urn:omega:math:identity_morphism:v0.1.0): omega_engine/crates_rs/omega_category_theory/src/finite_category.rs defines none of: FiniteCategory\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/category_theory/morphism.contract.yaml (urn:omega:math:morphism:v0.1.0): omega_engine/crates_rs/omega_category_theory/src/morphism.rs defines none of: Morphism\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/category_theory/nerve_of_category.contract.yaml (urn:omega:math:nerve_of_category:v0.1.0): omega_engine/crates_rs/omega_category_theory/src/nerve.rs defines none of: Nerve\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/category_theory/object.contract.yaml (urn:omega:math:object:v0.1.0): omega_engine/crates_rs/omega_category_theory/src/finite_category.rs defines none of: FiniteCategory\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/cohomology/cohomology_admission.contract.yaml (urn:omega:math:cohomology_admission:v0.1.0): module `omega_solvers::cohomology_admission` has no src/ file\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/cohomology/finite_repair_quotient.contract.yaml (urn:omega:math:finite_repair_quotient:v0.1.0): module `omega_solvers::repair_quotient_bridge` has no src/ file\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/convex_geometry/exact_convex_geometry.contract.yaml (urn:omega:math:exact_convex_geometry:v0.1.0): module `omega_solvers::convex_geometry` has no src/ file\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/discrete_deformation_algebra/exact_repair.contract.yaml (urn:omega:math:exact_repair:v1.0.0): crate `linear_algebra` is not a directory under crates_rs/\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/functional/finite_energy_spacing_diagnostics.contract.yaml (urn:omega:math:finite_energy_spacing_diagnostics:v0.1.0): omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs defines none of: QuantumGapFunctional::evaluate, QuantumGaps::adjacent_spacings, QuantumGaps::lowest_adjacent_spacing\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/higher_category_theory/two_category.contract.yaml (urn:omega:math:two_category:v0.1.0): omega_engine/crates_rs/omega_higher_category_theory/src/two_category.rs defines none of: Strict2Category::content_hash\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/homology/directed_edge_paths.contract.yaml (urn:omega:math:directed_edge_paths:v0.1.0): omega_engine/crates_rs/omega_homology/src/directed_multigraph.rs defines none of: DirectedMultigraph::shortest_distances\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/lie_theory/exact_clifford_volume.contract.yaml (urn:omega:math:exact_clifford_volume:v0.1.0): omega_engine/crates_rs/omega_lie_theory/src/clifford.rs defines none of: CliffordFamily::admit, CliffordFamily::euclidean, CliffordFamily::minkowski, CliffordFamily::volume_square, CliffordFamily::chirality, CliffordFamily::product_span_rank\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/lie_theory/exact_su_n_gell_mann.contract.yaml (urn:omega:math:exact_su_n_gell_mann:v0.1.0): omega_engine/crates_rs/omega_lie_theory/src/su_n.rs defines none of: GellMannBasis::coordinates, GellMannBasis::reconstruct, GellMannBasis::verify_jacobi, GellMannBasis::fundamental_casimir, GellMannBasis::fierz_entry, GellMannBasis::killing_entry\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/lie_theory/exact_weyl_heisenberg.contract.yaml (urn:omega:math:exact_weyl_heisenberg:v0.1.0): omega_engine/crates_rs/omega_lie_theory/src/heisenberg.rs defines none of: WeylHeisenberg::with_phase_root, WeylHeisenberg::displacement, WeylHeisenberg::product_phase, WeylHeisenberg::displaced_parity, WeylHeisenberg::parity_pairing, WeylHeisenberg::reconstruct_operator\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/linear_algebra/checked_hermitian_eigen_diagnostics.contract.yaml (urn:omega:math:checked_hermitian_eigen_diagnostics:v0.1.0): omega_engine/crates_rs/omega_linear_algebra/src/hermitian_eigen.rs defines none of: SpectrumPolicy::new\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/linear_algebra/exact_alternating_pfaffian.contract.yaml (urn:omega:math:exact_alternating_pfaffian:v0.1.0): crate `linear_algebra` is not a directory under crates_rs/\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/linear_algebra/exact_packed_hermitian_operators.contract.yaml (urn:omega:math:exact_packed_hermitian_operators:v0.1.0): omega_engine/crates_rs/omega_linear_algebra/src/packed_hermitian.rs defines none of: ExactPackedHermitian::new, ExactPackedHermitian::mul_vec_accumulate, ExactPackedHermitian::quadratic_form, ExactPackedHermitian::rank_two_update, ExactPackedHermitian::ldl_decomposition, ExactPackedHermitian::solve_positive_definite\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/linear_algebra/principal_minors.contract.yaml (urn:omega:math:principal_minors:v0.1.0): crate `linear_algebra` is not a directory under crates_rs/\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/linear_algebra/semiring_basic_matrix.contract.yaml (urn:omega:math:semiring_basic_matrix:v0.1.0): crate `linear_algebra` is not a directory under crates_rs/\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/number_theory/cyclotomic_integer_ring.contract.yaml (urn:omega:math:cyclotomic_integer_ring:v0.1.0): omega_engine/crates_rs/omega_number_theory/src/cyclotomic_integer.rs defines none of: CyclotomicInteger::new, CyclotomicInteger::with_budget, CyclotomicInteger::from_integer, CyclotomicInteger::from_formal_sum, CyclotomicInteger::root_of_unity, CyclotomicInteger::coefficients, CyclotomicInteger::coefficient_values, CyclotomicInteger::norm, CyclotomicInteger::is_unit\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/number_theory/cyclotomic_root_conductor_witness.contract.yaml (urn:omega:math:cyclotomic_root_conductor_witness:v0.1.0): omega_engine/crates_rs/omega_number_theory/src/vanishing_sums.rs defines none of: RootConductorWitness::verify\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/obstruction_theory/binary_degree_functional.contract.yaml (urn:omega:math:binary_degree_functional:v1.0.0): omega_engine/crates_rs/omega_functional/src/binary_degree.rs defines none of: IntegerGamma2Error\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/obstruction_theory/certified_cochain_quotient.contract.yaml (urn:omega:math:certified_cochain_quotient:v0.1.0): module `omega_solvers::certified_phi1` has no src/ file\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/obstruction_theory/finite_cochain_packet.contract.yaml (urn:omega:math:finite_cochain_packet:v0.1.0): module `omega_solvers::finite_cochain_packet` has no src/ file\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/obstruction_theory/finite_obstruction_trichotomy.contract.yaml (urn:omega:math:finite_obstruction_trichotomy:v0.2.0): module `omega_functional::trichotomy` has no src/ file\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/obstruction_theory/graph_phi1_quotient_distance.contract.yaml (urn:omega:math:graph_phi1_quotient_distance:v1.0.0): module `omega_solvers::graph_phi1` has no src/ file\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/obstruction_theory/phi1_exact_certificate_solver.contract.yaml (urn:omega:math:phi1_exact_certificate_solver:v1.0.0): module `omega_solvers::phi1_solver` has no src/ file\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/probability/log_linear_entropy_form.contract.yaml (urn:omega:math:log_linear_entropy_form:v0.1.0): omega_engine/crates_rs/omega_finite_probability/src/log_form.rs defines none of: factor_integer\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/bounded_real_power_outcomes.contract.yaml (urn:omega:math:bounded_real_power_outcomes:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/power_rule_outcomes.rs defines none of: Context::new\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/bra.contract.yaml (urn:omega:math:bra:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/quantum_state.rs defines none of: RayVector::inner, RayVector::expectation\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/busch_effects_ordered_inertia.contract.yaml (urn:omega:math:busch_effects_ordered_inertia:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/busch_effects.rs defines none of: HermitianMatrix::try_inertia, HermitianMatrix::principal_minors_with_budget\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/checked_complex_channel_populations.contract.yaml (urn:omega:math:checked_complex_channel_populations:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/quantum_channel.rs defines none of: QuantumChannel::apply_diagonal\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/checked_diagnostic_observables.contract.yaml (urn:omega:math:checked_diagnostic_observables:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/observable.rs defines none of: Observable::try_new, Observable::expectation_value_state, Observable::expectation_value_density\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/checked_diagnostic_purification.contract.yaml (urn:omega:math:checked_diagnostic_purification:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/purification.rs defines none of: Purification::purify_cmatrix, Purification::verify_purification, Purification::canonical_purification_entropy\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/diagnostic_population_validation.contract.yaml (urn:omega:math:diagnostic_population_validation:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/density_matrix.rs defines none of: PopulationShadow::validate, PopulationShadow::try_from_probs, PopulationShadow::fidelity, PopulationShadow::to_linear_algebra_density, PopulationShadow::from_cmatrix_with_loss\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/entanglement_witness.contract.yaml (urn:omega:math:entanglement_witness:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/bipartite_operator.rs defines none of: DecomposableWitness::new, DecomposableWitness::value, DecomposableWitness::certifies_entanglement\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_affine_qubit_cp.contract.yaml (urn:omega:math:exact_affine_qubit_cp:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/qubit_bloch_map.rs defines none of: QubitBlochMap::from_affine, QubitBlochMap::from_kraus, QubitBlochMap::choi_matrix, QubitBlochMap::compose, QubitBlochMap::unital_diagonal_is_cp\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_bell_state_families.contract.yaml (urn:omega:math:exact_bell_state_families:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/bell_state.rs defines none of: BellState::exact_ray, BellState::werner, BellState::isotropic\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_bipartite_entanglement_criteria.contract.yaml (urn:omega:math:exact_bipartite_entanglement_criteria:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/bipartite_operator.rs defines none of: UnextendibleProductBasis::try_new, UnextendibleProductBasis::complement_state\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_clifford_t_physical_gates.contract.yaml (urn:omega:math:exact_clifford_t_physical_gates:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/unitary_operator.rs defines none of: ExactUnitary::try_new, ExactUnitary::hadamard, ExactUnitary::t_gate, ExactUnitary::cnot, ExactUnitary::compose, ExactUnitary::tensor\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_concurrence_three_tangle.contract.yaml (urn:omega:math:exact_concurrence_three_tangle:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/entanglement.rs defines none of: Entanglement::concurrence_squared, Entanglement::concurrence_exact, Entanglement::concurrence_enclosure, Entanglement::three_tangle_squared, Entanglement::is_separable_pure\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_conditional_quantum_information.contract.yaml (urn:omega:math:exact_conditional_quantum_information:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/quantum_mutual_information.rs defines none of: QuantumMutualInformation::conditional_mutual_exact, QuantumMutualInformation::araki_lieb_gaps, QuantumMutualInformation::mutual_information_matrix, QuantumMutualInformation::conditional_entropy_matrix\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_dirac_gamma_admission.contract.yaml (urn:omega:math:exact_dirac_gamma_admission:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/dirac_gamma_admission.rs defines none of: CliffordFamily::slash, CliffordFamily::solution_dimension, CliffordFamily::vector_action, CliffordFamily::four_gamma_trace, CliffordFamily::energy_projectors\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_discrete_wigner.contract.yaml (urn:omega:math:exact_discrete_wigner:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/wigner.rs defines none of: DiscreteWigner::stabilizer_projector, DiscreteWigner::line_marginal, DiscreteWigner::l1_norm, DiscreteWignerSystemD5::evaluate_exact\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_finite_flux_holonomy.contract.yaml (urn:omega:math:exact_finite_flux_holonomy:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/quaternion_gauge_shadow.rs defines none of: FiniteGroupAlgebra::flux, FiniteGroupAlgebra::holonomy, FiniteGroupAlgebra::flux_holonomy_commutator, FiniteGroupAlgebra::translated_difference\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_ghz_state_cuts.contract.yaml (urn:omega:math:exact_ghz_state_cuts:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/ghz_state.rs defines none of: GhzState::exact\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_hermitian_algebraic_spectrum.contract.yaml (urn:omega:math:exact_hermitian_algebraic_spectrum:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/exact_operator.rs defines none of: ExactOperator::spectrum\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_ket_bra_sesquilinearity.contract.yaml (urn:omega:math:exact_ket_bra_sesquilinearity:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/quantum_state.rs defines none of: RayVector::try_new, RayVector::inner, RayVector::norm_sq\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_ks_ray_hypergraph.contract.yaml (urn:omega:math:exact_ks_ray_hypergraph:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/kochen_specker.rs defines none of: RaySystem::problem, RaySystem::decide, RaySystem::deletion_minimal_core\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_lattice_dirac_species.contract.yaml (urn:omega:math:exact_lattice_dirac_species:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/lattice_dirac_doubling.rs defines none of: LatticeDirac::naive_operator, LatticeDirac::wilson_operator, LatticeMomentumSpectrum::naive_species_count, LatticeMomentumSpectrum::wilson_species_count, LatticeMomentumSpectrum::symbol_data\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_majorana_fock_kitaev.contract.yaml (urn:omega:math:exact_majorana_fock_kitaev:v0.1.0): module `omega_quantum_physics::majorana_fock_algebra` has no src/ file\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_mass_phase_embedding.contract.yaml (urn:omega:math:exact_mass_phase_embedding:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/mass_phase_embedding.rs defines none of: MassPhaseEmbedding::born_weights, MassPhaseEmbedding::amplitude_surds, MassPhaseEmbedding::overlap, MassPhaseEmbedding::algebraic_overlap, MassPhaseEmbedding::algebraic_fidelity, MassPhaseEmbedding::hellinger_squared\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_no_cloning_and_broadcasting.contract.yaml (urn:omega:math:exact_no_cloning_and_broadcasting:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/no_cloning.rs defines none of: NoCloning::exact_obstruction, NoCloning::cloning_witness, NoCloning::broadcasting_witness, NoCloning::universal_cloning_fidelity\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_pairing_phase_selector.contract.yaml (urn:omega:math:exact_pairing_phase_selector:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/complex_structure_selector.rs defines none of: PairingInvolution::cross_term, PairingInvolution::phase_factor\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_phased_pauli_words.contract.yaml (urn:omega:math:exact_phased_pauli_words:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/pauli.rs defines none of: Pauli::product, Pauli::mul_phased, PauliString::with_phase, PauliString::identity, PauliString::multiply, PauliString::mul_phased, PauliString::from_symplectic_coords, PauliString::commutes_with, PauliString::to_operator\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_quantum_instruments.contract.yaml (urn:omega:math:exact_quantum_instruments:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/instruments.rs defines none of: ExactPovm::try_new, ExactPovm::luders, ExactInstrument::try_new, ExactInstrument::outcome, ExactInstrument::classical_register_channel, ExactProjectiveMeasurement::from_observable, ExactProjectiveMeasurement::joint\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_qubit_qudit_teleportation.contract.yaml (urn:omega:math:exact_qubit_qudit_teleportation:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/teleportation.rs defines none of: Teleportation::exact\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_spectral_quantum_entropy.contract.yaml (urn:omega:math:exact_spectral_quantum_entropy:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/entropy.rs defines none of: Entropy::von_neumann_exact, Entropy::von_neumann_enclosure, Entropy::renyi_two_exact\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_trace_norm_and_helstrom.contract.yaml (urn:omega:math:exact_trace_norm_and_helstrom:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/trace_norm_certificate.rs defines none of: TraceNormCertificate::try_new, SignCertificate::new, SignCertificate::helstrom_effect\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_umegaki_relative_entropy.contract.yaml (urn:omega:math:exact_umegaki_relative_entropy:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/quantum_relative_entropy.rs defines none of: QuantumRelativeEntropy::support_included, QuantumRelativeEntropy::exact, QuantumRelativeEntropy::enclosure, QuantumRelativeEntropy::klein_exact, QuantumRelativeEntropy::data_processing, QuantumRelativeEntropy::petz_renyi_two_moment\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/exact_w_dicke_states.contract.yaml (urn:omega:math:exact_w_dicke_states:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/w_state.rs defines none of: WState::exact, WState::dicke\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/finite_empirical_support_fractions.contract.yaml (urn:omega:math:finite_empirical_support_fractions:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/contextuality_obstruction.rs defines none of: BinaryEmpiricalModel::supported_global_assignments, BinaryEmpiricalModel::is_logically_contextual, BinaryEmpiricalModel::contextual_fraction, BinaryEmpiricalModel::verify_contextual_fraction\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/finite_frame_state_polytope.contract.yaml (urn:omega:math:finite_frame_state_polytope:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/frame_function_polytope.rs defines none of: FrameSystem::incidence, FrameSystem::state_of, FrameSystem::frame_function_of, FrameSystem::vertices_with_budget\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/finite_noise_models.contract.yaml (urn:omega:math:finite_noise_models:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/exact_channel.rs defines none of: ExactKrausChannel::depolarizing, ExactKrausChannel::generalized_amplitude_damping, ExactChoiMatrix::entanglement_fidelity\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/finite_operational_carrier_dimensions.contract.yaml (urn:omega:math:finite_operational_carrier_dimensions:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/operational_axiom_selection.rs defines none of: FiniteRivalTheory::state_dimension\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/finite_parity_cech_complex.contract.yaml (urn:omega:math:finite_parity_cech_complex:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/contextuality_obstruction.rs defines none of: CochainComplex::checked_complex\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/finite_planar_chsh_search.contract.yaml (urn:omega:math:finite_planar_chsh_search:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/quantum_correlation.rs defines none of: PlanarObservable::new, PlanarObservable::validate\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/finite_trace_distance_quotient.contract.yaml (urn:omega:math:finite_trace_distance_quotient:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/trace_distance_quotient.rs defines none of: TraceDefectPacket::diagonal_certificates, TraceDefectPacket::certify\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/ket.contract.yaml (urn:omega:math:ket:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/quantum_state.rs defines none of: RayVector::try_new, RayVector::entries, RayVector::norm_sq\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/mub_linear_inversion_two_design_purity.contract.yaml (urn:omega:math:mub_linear_inversion_two_design_purity:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/mub.rs defines none of: MubSystem::try_reconstruct_state, MubSystem::verify_two_design_with_budget, MubSystem::purity_from_probabilities, MubSystem::deterministic_valuation_purity\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/parity_cochain_pauli_obstruction.contract.yaml (urn:omega:math:parity_cochain_pauli_obstruction:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/parity_context_packet.rs defines none of: ParityContextPacket::certificate, ParityContextPacket::verify_certificate\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/phase_independent_diagnostic_cloning.contract.yaml (urn:omega:math:phase_independent_diagnostic_cloning:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/no_cloning.rs defines none of: NoCloning::cloning_obstruction\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/phase_quotient_descent_and_lifts.contract.yaml (urn:omega:math:phase_quotient_descent_and_lifts:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/phase_blind_quotient.rs defines none of: UnitPhaseGroup::new\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/povm.contract.yaml (urn:omega:math:povm:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/instruments.rs defines none of: ExactPovm::try_new, ExactPovm::probabilities\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/quantum_channel.contract.yaml (urn:omega:math:quantum_channel:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/exact_channel.rs defines none of: ExactKrausChannel::try_weighted, ExactChoiMatrix::try_new\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/uhlmann_fidelity_and_optimal_overlap.contract.yaml (urn:omega:math:uhlmann_fidelity_and_optimal_overlap:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/purification.rs defines none of: Purification::fidelity_exact, Purification::fidelity_enclosure, UhlmannMaximizer::from_positive_root\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/unitary.contract.yaml (urn:omega:math:unitary:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/unitary_operator.rs defines none of: ExactUnitary::try_new, ExactUnitary::inverse, ExactUnitary::compose\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/weighted_choi_kraus_channels.contract.yaml (urn:omega:math:weighted_choi_kraus_channels:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/exact_channel.rs defines none of: ExactChoiMatrix::weighted_kraus, ExactKrausChannel::to_unit_weight, ExactKrausChannel::kraus_rank\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/weighted_purification_uhlmann_isometry.contract.yaml (urn:omega:math:weighted_purification_uhlmann_isometry:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/purification.rs defines none of: WeightedPurification::of, WeightedPurification::reduced_state, WeightedPurification::ordinary_coefficients, PurificationIsometry::between, PurificationIsometry::verify\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/quantum_mechanics/weighted_stinespring_metric_dilation.contract.yaml (urn:omega:math:weighted_stinespring_metric_dilation:v0.1.0): omega_engine/crates_rs/omega_quantum_physics/src/cptp_channels_stinespring.rs defines none of: WeightedStinespring::from_channel, WeightedStinespring::verify, WeightedStinespring::apply\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/solver_theory/declared_finite_convex_hull.contract.yaml (urn:omega:math:declared_finite_convex_hull:v0.1.0): module `omega_solvers::finite_convex_hull` has no src/ file\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/solver_theory/exact_boolean_constraints.contract.yaml (urn:omega:math:exact_boolean_constraints:v0.1.0): module `omega_solvers::boolean_constraints` has no src/ file\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_UNRESOLVED: omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/solver_theory/exact_nonnegative_packing.contract.yaml (urn:omega:math:exact_nonnegative_packing:v0.1.0): module `omega_solvers::convex_geometry` has no src/ file\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: ../../omega_engine_atlas/coda_atlas/F004_papers/006_finite_qm/campaigns/c750/rust: 0/12 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: atlas/finite_quantum_mechanics/native: 0/71 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: ../tests: 0/0 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: auto_p: 0/35 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: constants: 0/2 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_atlas_reconciliation: 0/22 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_category_theory: 13/170 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_certifiers: 1/11 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_combinatorics: 1/7 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_contracts: 6/81 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_engines: 1/33 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_epistemic_immune_system: 0/16 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_finite_probability: 6/14 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_functional: 17/32 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_fusion_categories: 7/11 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_general_relativity: 4/46 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_higher_category_theory: 15/19 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_holonomy: 3/12 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_homology: 16/120 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_homotopy_type_theory: 1/23 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_id_run: 2/5 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_intelligence: 0/6 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_kernel: 5/12 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_lie_theory: 9/19 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_lifts: 0/6 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_linear_algebra: 18/79 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_local_green_global_red_lggr: 0/12 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_majorana: 0/15 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_measurement: 0/10 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_woland: 0/21 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_mub: 0/112 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_number_theory: 22/36 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_ooutwire_primitives: 0/68 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_operad_theory: 0/33 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_pipelines: 5/9 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_policy: 3/5 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_prompt_civilization: 0/31 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_providers: 0/11 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_quantum_physics: 84/181 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_replay: 10/15 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_residual_families: 0/6 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_sandbox: 0/4 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_search: 0/26 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_sheaf_theory: 0/14 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_solvers: 0/46 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_state: 0/26 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_symbol_game: 0/74 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_symbol_game_runtime: 1/35 compiled source files named by a contract; 1 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_terminalizers: 0/2 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_trace: 0/3 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_types: 5/98 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_wdp: 0/154 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_woland: 0/52 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_COVERAGE: omega_operads: 0/9 compiled source files named by a contract; 0 .rs files not compiled\nwarning: omega_contracts@0.1.0: CONTRACT_BINDING_AUDIT: 417 bindings declared, 91 unresolved, 0 resolve to uncompiled files, 0 malformed, 0 retired skipped; 255/1972 compiled source files named by a contract; report: /tmp/coda-rust-target/debug/build/omega_contracts-b1c4c1d1ac7659e6/out/contract_binding_audit.txt\nwarning: omega_contracts@0.1.0: PROJECTION_RECONCILIATION_INCOMPLETE: 78 reviewed, 275 unreconciled; no operational-validation credit\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/authority_minting.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_certifiers:authority_minting:v1.2.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/certificate_boundary.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_certifiers:certificate_boundary:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/certifiers_lib.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_certifiers:lib:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/checked_packet.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_certifiers:checked_packet:v1.2.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/closure_certificate.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_certifiers:closure_certificate:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/closure_defect.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:closure_defect:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/closure_regime.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:closure_regime:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/contract_descriptors.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:contract_descriptors:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/contract_property_witnesses.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:contract_property_witnesses:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/counterfeit_detection.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_certifiers:counterfeit_detection:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/deposit.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_id_run:deposit:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/diagnostic_vector.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:diagnostic_vector:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/dual_witness.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:dual_witness:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/complex_quantum_density_engine.contract.yaml [omega.file_contract.v1] urn:omega:qm:complex_quantum_density_engine:file:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/cycle_aware_engine.contract.yaml [omega.file_contract.v1] urn:omega:engine:cycle_aware_engine:file:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/cycle_space_projector.contract.yaml [omega.file_contract.v1] urn:omega:qm:cycle_space_projector:file:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/density_from_h1.contract.yaml [omega.file_contract.v1] urn:omega:qm:density_from_h1:file:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/multipath_iterator_engine.contract.yaml [omega.file_contract.v1] urn:omega:engine:multipath_iterator_engine:file:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/obstruction_branch_search_engine.contract.yaml [omega.file_contract.v1] urn:omega:engine:obstruction_branch_search_engine:file:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/obstruction_runtime_engine.contract.yaml [omega.file_contract.v1] urn:omega:engine:obstruction_runtime_engine:file:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/operator_algebra_engine.contract.yaml [omega.file_contract.v1] urn:omega:engine:operator_algebra_engine:file:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/process_matrix_engine.contract.yaml [omega.file_contract.v1] urn:omega:qm:process_matrix_engine:file:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/prompt_intake_engine.contract.yaml [omega.file_contract.v1] urn:omega:engine:prompt_intake_engine:file:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/quantum_channel.contract.yaml [omega.file_contract.v1] urn:omega:qm:quantum_channel:file:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/quantum_density_engine.contract.yaml [omega.file_contract.v1] urn:omega:qm:quantum_density_engine:file:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/quantum_information_engine.contract.yaml [omega.file_contract.v1] urn:omega:qm:quantum_information_engine:file:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/engines/reasoning_density_engine.contract.yaml [omega.file_contract.v1] urn:omega:qm:reasoning_density_engine:file:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/evaluation_hierarchy.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:evaluation_hierarchy:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/exact_repair.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:exact_repair:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/finite_qm_contract_v1.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_q:finite_qm_types:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/functional_lib.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:lib:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/gamma2.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:gamma2:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/hashes.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:hashes:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/lib.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_id_run:lib:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/observer.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:observer:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/observer_family.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:observer_family:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/observer_quotient.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:observer_quotient:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/obstruction_mass.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:obstruction_mass:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_discrete_deformation_algebra/discrete_deformation_algebra.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_discrete_deformation_algebra:discrete_deformation_algebra:v1.13.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_discrete_deformation_algebra/mub_cochain.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_discrete_deformation_algebra:mub_cochain:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_id_run.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_id_run:omega_id_run:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_kernel/digest.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_kernel:digest:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_kernel/exact.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_kernel:exact:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_kernel/obligation.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_kernel:obligation:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_kernel/observer.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_kernel:observer:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_kernel/residual.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_kernel:residual:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_q_admission.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_q:admission:v0.2.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_q_descent.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_q:descent:v0.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_q_ledger.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_q:ledger:v0.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_q_lib.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_q:lib:v0.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_q_packet.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_q:packet:v0.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_solvers/cdcl_sat_solver.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_solvers:cdcl_sat_solver:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_solvers/l1_obstruction_solver.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_solvers:l1_obstruction_solver:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_solvers/mcts_obstruction_solver.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_solvers:mcts_obstruction_solver:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_solvers/network_simplex_solver.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_solvers:network_simplex_solver:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_solvers/omega_solvers.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_solvers:crate:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_solvers/sheaf_cohomology_solver.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_solvers:sheaf_cohomology_solver:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_solvers/yang_mills_solver.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_solvers:yang_mills_solver:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_types/packet.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_types:packet:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_types/terminal_status.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_types:terminal_status:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/omega_types/tolerant_float.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_types:tolerant_float:v1.0.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/phi1.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:phi1:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/quotient_mass.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:quotient_mass:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/run.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_id_run:run:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/seed.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_id_run:seed:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/trichotomy.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:trichotomy:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/xi_diagnostic.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:xi_diagnostic:v1.1.0\nwarning: omega_contracts@0.1.0: NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED: /workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_contracts/src/contract_canonical_definitions/rust/xi_tiebreak.contract.yaml [omega.file_contract.v1] urn:omega:rust:omega_functional:xi_tiebreak:v1.1.0\n   Compiling omega_lie_theory v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_lie_theory)\n   Compiling omega_homology v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_homology)\n   Compiling omega_majorana v0.1.0 (/workspace/paper-dag-and-publication-review/omega_engine/crates_rs/omega_majorana)\n    Finished `test` profile [unoptimized] target(s) in 30.44s\n     Running tests/restriction_dga.rs (/tmp/coda-rust-target/debug/deps/restriction_dga-cf5636cc89004d4c)\n\nrunning 10 tests\ntest carrier_coverage_shape_scalar_and_degree_refusals ... ok\ntest flat_cover_extension_compares_saturated_paths_of_different_lengths ... ok\ntest flat_extension_is_unique_when_paths_agree_and_refuses_noncommuting_covers ... ok\ntest conditional_normal_form_retains_both_mixed_terms ... ok\ntest gauge_intertwines_product_differential_and_curvature ... ok\ntest l1_optimality_does_not_select_a_unique_representative ... ok\ntest vertex_selectors_detect_all_curvature_components ... ok\ntest all_degrees_nilpotence_curvature_and_nonvacuous_controls ... ok\ntest graded_leibniz_associativity_and_unit ... ok\ntest exact_graded_lie_bridge_and_odd_connection_sign ... ok\n\ntest result: ok. 10 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 3.33s\n\n",
      "status": "PASS"
    },
    {
      "kind": "PYTHON_TEST",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "-m",
        "pytest",
        "-o",
        "addopts=",
        "--import-mode=importlib",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_loss_curvature.py",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_certified_geometry.py"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "duration_seconds": 0.723,
      "output": "============================= test session starts ==============================\nplatform linux -- Python 3.12.14, pytest-9.1.1, pluggy-1.6.0\nrootdir: atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves\nconfigfile: pyproject.toml\nplugins: anyio-4.14.2\ncollected 26 items\n\atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_loss_curvature.py . [  3%]\n............                                                             [ 50%]\atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_certified_geometry.py . [ 53%]\n............                                                             [100%]\n\n============================== 26 passed in 0.28s ==============================\n",
      "status": "PASS"
    },
    {
      "kind": "PYTHON_TEST",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "-m",
        "pytest",
        "-o",
        "addopts=",
        "--import-mode=importlib",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_operator_incidence_dga.py",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_gauge_rectification.py"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "duration_seconds": 6.127,
      "output": "============================= test session starts ==============================\nplatform linux -- Python 3.12.14, pytest-9.1.1, pluggy-1.6.0\nrootdir: atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves\nconfigfile: pyproject.toml\nplugins: anyio-4.14.2\ncollected 50 items\n\atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_operator_incidence_dga.py . [  2%]\n..................................                                       [ 70%]\atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_gauge_rectification.py . [ 72%]\n..............                                                           [100%]\n\n============================== 50 passed in 5.68s ==============================\n",
      "status": "PASS"
    },
    {
      "kind": "PYTHON_TEST",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "-m",
        "pytest",
        "-o",
        "addopts=",
        "--import-mode=importlib",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_review_boundaries.py",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_ddc_and_downmap_mutations.py",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_quantum_sheaf_contextuality.py"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "duration_seconds": 0.495,
      "output": "============================= test session starts ==============================\nplatform linux -- Python 3.12.14, pytest-9.1.1, pluggy-1.6.0\nrootdir: atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves\nconfigfile: pyproject.toml\nplugins: anyio-4.14.2\ncollected 23 items\n\atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_review_boundaries.py . [  4%]\n...........                                                              [ 52%]\atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_ddc_and_downmap_mutations.py . [ 56%]\n...                                                                      [ 69%]\atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_quantum_sheaf_contextuality.py . [ 73%]\n......                                                                   [100%]\n\n============================== 23 passed in 0.15s ==============================\n",
      "status": "PASS"
    },
    {
      "kind": "LEAN_PROOF",
      "command": [
        "/workspace/.toolchains/lean-4.34.0-linux/bin/lake",
        "env",
        "lean",
        "ConcreteIncidence.lean"
      ],
      "cwd": "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4",
      "environment": {
        "PATH": "/workspace/.toolchains/lean-4.34.0-linux/bin:/home/agent/.local/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin/override:/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/node/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin:/opt/codex/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin:/home/agent/.local/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin/fallback"
      },
      "exit_code": 0,
      "duration_seconds": 2.357,
      "output": "'Paper001Concrete.alternating_square' depends on axioms: [propext, Quot.sound]\n'Paper001Concrete.b_square' depends on axioms: [propext, Quot.sound]\n'Paper001Concrete.b_leibniz' depends on axioms: [propext, Quot.sound]\n'Paper001Concrete.cup_assoc' depends on axioms: [propext, Quot.sound]\n'Paper001Concrete.covariant_square' depends on axioms: [propext, Quot.sound]\n'Paper001Concrete.covariant_square_zero' depends on axioms: [propext, Quot.sound]\n'Paper001Concrete.restrict_extend' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Concrete.strict_subchain' does not depend on any axioms\n'Paper001Concrete.poset_covariant_square' depends on axioms: [propext, Quot.sound]\n'Paper001Concrete.poset_b_nilpotent' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Concrete.poset_leibniz' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001Concrete.poset_d_square' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
      "status": "PASS"
    },
    {
      "kind": "LEAN_PROOF",
      "command": [
        "/workspace/.toolchains/lean-4.34.0-linux/bin/lake",
        "env",
        "lean",
        "FlatLossAndCurvature.lean"
      ],
      "cwd": "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4",
      "environment": {
        "PATH": "/workspace/.toolchains/lean-4.34.0-linux/bin:/home/agent/.local/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin/override:/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/node/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin:/opt/codex/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin:/home/agent/.local/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin/fallback"
      },
      "exit_code": 0,
      "duration_seconds": 2.348,
      "output": "'Paper001FlatLoss.projection_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001FlatLoss.curvature_zero' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001FlatLoss.protected_difference' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001FlatLoss.collapsed_difference' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001FlatLoss.positive_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
      "status": "PASS"
    },
    {
      "kind": "LEAN_PROOF",
      "command": [
        "/workspace/.toolchains/lean-4.34.0-linux/bin/lake",
        "env",
        "lean",
        "AllDegreeCurvature.lean"
      ],
      "cwd": "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4",
      "environment": {
        "PATH": "/workspace/.toolchains/lean-4.34.0-linux/bin:/home/agent/.local/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin/override:/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/node/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin:/opt/codex/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin:/home/agent/.local/bin:/opt/codex/runtimes/codex-primary-runtime/dependencies/bin/fallback"
      },
      "exit_code": 0,
      "duration_seconds": 1.861,
      "output": "'Paper001AllDegree.ParityDGA.differential_odd_is_even' depends on axioms: [propext]\n'Paper001AllDegree.ParityDGA.curvature_even' depends on axioms: [propext]\n'Paper001AllDegree.ParityDGA.covariant_leibniz' depends on axioms: [propext]\n'Paper001AllDegree.ParityDGA.covariant_square' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Paper001AllDegree.ParityDGA.bianchi' depends on axioms: [propext]\n'Paper001AllDegree.ParityDGA.invertible_endpoints_preserve_zero' depends on axioms: [propext]\n",
      "status": "PASS"
    },
    {
      "kind": "GOAL_DAG",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "omega_engine_atlas/coda_atlas/F004_papers/plans/goal_dag.py",
        "check"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "status": "PASS",
      "output": "268 nodes: blocked 23, deferred 20, done 129, in_progress 4, open 92\nanchors checked: 742; unverified here: 31\npaired code/test bindings: 129 (source checks, not execution or unrestricted proofs)\n  unverified EXT-OAI-116: external:openai-math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb:lean/ComparatorChallenges/FormulaHitting.lean\n  unverified EXT-OAI-116: external:openai-math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb:lean/ComparatorChallenges/RationalHitting.lean\n  unverified EXT-OAI-177: external:openai-math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb:lean/ComparatorChallenges/CoboundaryExpanders.lean\n  unverified EXT-OAI-243: external:openai-math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb:lean/ComparatorChallenges/WitnessedChoice.lean\n  unverified EXT-OAI-266: external:openai-math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb:lean/ComparatorChallenges/MUBSix.lean\n  unverified PROD-KERNEL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-KERNEL-NEXT-1: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-KERNEL-ROUTING: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P1: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P1-KILL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P1-NEXT-1: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P2: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P2-KILL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P2-NEXT-1: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P3: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P3-KILL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P3-NEXT-1: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P3-NEXT-2: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P4: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P4-KILL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P4-NEXT-1: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P4-NEXT-2: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P5: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P5-KILL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P5-NEXT-2: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified REV-SMRM-P1-LOSS: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified REV-SMRM-P1-QUOTIENT: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified REV-SMRM-P2-NUMERAL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified REV-SMRM-P3-MINE: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified REV-SMRM-P4-FUTURE: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified WDP-CHS-O03: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\nPASS\n"
    },
    {
      "kind": "NATIVE_REGISTRY",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "omega_engine_atlas/coda_atlas/F004_papers/plans/validate_wdp_rust_routes.py",
        "--binary",
        "/tmp/coda-rust-target/debug/omega_symbol_game"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {},
      "exit_code": 0,
      "status": "PASS",
      "output": "{\"action\": \"architecture_dag_verify\", \"authority_effect\": \"None\", \"error\": null, \"result\": {\"artifacts_checked\": 163, \"authority_effect\": \"None\", \"declared_new_routes\": 77, \"edges\": 112, \"evidence_scope\": \"graph_structure_current_file_digests_and_named_anchors_only\", \"graph_digest_sha256\": \"305424a494741a7ebcb2661559716931251786bd9e747a51c4bf18a3a750b614\", \"implemented_routes\": 85, \"nodes\": 107, \"open_obligation_routes\": 6, \"open_obligations\": 6, \"schema_version\": \"omega.wdp.architecture-dag.v1\", \"topological_order\": [\"WDP\", \"PREGEN\", \"N_HODGE\", \"N_DAG\", \"N_QUESTION_QUOTIENT\", \"N_APPM_T1\", \"N_WDP_21_16_WDP\", \"N_PROD_KERNEL_NEXT_1\", \"N_PROD_KERNEL_STUB_1\", \"N_PROD_P3_NEXT_1\", \"N_PROD_P5_NEXT_1\", \"N_PROD_P4_NEXT_1\", \"N_WDP_APPX_REPORT_DOMAIN\", \"N_PROD_KERNEL_KILL\", \"N_PROD_P1_KILL\", \"N_PROD_P2_KILL\", \"N_PROD_P3_KILL\", \"N_PROD_P4_NEXT_2\", \"N_PROD_P5_KILL\", \"N_FINITE_BELIEF_GAME\", \"GENESIS\", \"N_DAG_HOST\", \"N_CONTINUATION_QUOTIENT\", \"N_PROD_P2_NEXT_1\", \"N_PROD_P1_NEXT_1\", \"N_PROD_KERNEL_NEXT_2\", \"N_PROD_P3_NEXT_2\", \"N_PROD_P5_NEXT_2\", \"ONGOING\", \"N_GENESIS\", \"N_GENESIS_QUESTIONS\", \"N_GENESIS_PASSAGE\", \"N_GENESIS_REFUSAL\", \"N_DAG_PY\", \"N_PROD_P2_NEXT_2\", \"N_PROD_P1_NEXT_2\", \"N_REV_SMRM_P1_LOSS\", \"CODA\", \"N_ONGOING\", \"O_HISTORY\", \"N_GENESIS_LGGR\", \"N_GENESIS_INFORMATION\", \"N_GENESIS_BOOLEAN\", \"N_GENESIS_TRANSLATION\", \"DDC\", \"N_CODA\", \"LGGR\", \"N_DDC\", \"PO\", \"N_LGGR\", \"N_LGGR_COLOR_MINIMUM\", \"FQM\", \"PO035\", \"N_TRACE\", \"N_PO_CHART\", \"N_PO_LEAKAGE\", \"N_GENESIS_STABLE_CARRIER\", \"PO001\", \"N_LGGR_CHROMATIC_RECEIPT\", \"PO034\", \"FSP\", \"MUB6\", \"N_PACKET\", \"N_STORAGE\", \"O_OPERATIONAL\", \"N_FINITE_BELL_EXTENSION\", \"GR\", \"N_GAUGE\", \"O_METRIC\", \"N_CERT\", \"N_PO_PROJECTION_RECEIPT\", \"N_GENESIS_SEQUENTIAL_COMPOSITION\", \"N_GENESIS_PASSAGE_LGGR\", \"N_GENESIS_INDEPENDENCE\", \"N_GENESIS_JOINT\", \"N_GENESIS_STREAM\", \"N_GENESIS_RESOURCE_EXTENSION\", \"N_PO001_OPERATOR_DGA\", \"N_PO001_GAUGE_EXTENSION\", \"N_PO001_LOSS_SEPARATION\", \"N_PO001_ANGLE_SCALARS\", \"N_PO001_METRIC_DEFICIT\", \"PO033\", \"N_PRODUCT\", \"FTC\", \"N_SIGN\", \"N_O8_CRITICAL_SCALING\", \"N_WEYL\", \"O_MUB6\", \"N_MUB6_FINITE_WORK\", \"N_HOST\", \"N_REGGE\", \"N_SO4\", \"N_APPM_T4\", \"N_GENESIS_TRACE\", \"N_JOINT_DYNAMICS\", \"N_ADAPTIVE\", \"N_NEVILLE\", \"O_ANALYTIC\", \"N_APPM_T2\", \"N_APPM_T3\", \"N_JOINT_CONTINUUM\", \"N_MUB\", \"N_PY\", \"O_RELEASE\", \"N_GENESIS_BELL_EXPERIMENT\", \"N_ENCLOSURE\"]}, \"schema_version\": \"omega.symbol-game.runtime-outcome.v1\", \"success\": true}\n"
    },
    {
      "kind": "PLANNING_TEST",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "-m",
        "pytest",
        "-o",
        "addopts=",
        "--import-mode=importlib",
        "omega_engine_atlas/coda_atlas/F004_papers/plans/test_goal_dag.py",
        "omega_engine_atlas/coda_atlas/F004_papers/plans/test_validate_wdp_rust_routes.py"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "exit_code": 0,
      "output": "============================= test session starts ==============================\nplatform linux -- Python 3.12.14, pytest-9.1.1, pluggy-1.6.0\nrootdir: /workspace/paper-dag-and-publication-review\nconfigfile: pytest.ini\nplugins: anyio-4.14.2\ncollected 85 items\n\nomega_engine_atlas/coda_atlas/F004_papers/plans/test_goal_dag.py ....... [  8%]\n..........................................................               [ 76%]\nomega_engine_atlas/coda_atlas/F004_papers/plans/test_validate_wdp_rust_routes.py . [ 77%]\n...................                                                      [100%]\n\n============================== 85 passed in 1.66s ==============================\n",
      "status": "PASS"
    },
    {
      "kind": "GOAL_DAG",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "omega_engine_atlas/coda_atlas/F004_papers/plans/goal_dag.py",
        "check"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "exit_code": 0,
      "output": "268 nodes: blocked 23, deferred 20, done 129, in_progress 4, open 92\nanchors checked: 742; unverified here: 31\npaired code/test bindings: 129 (source checks, not execution or unrestricted proofs)\n  unverified EXT-OAI-116: external:openai-math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb:lean/ComparatorChallenges/FormulaHitting.lean\n  unverified EXT-OAI-116: external:openai-math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb:lean/ComparatorChallenges/RationalHitting.lean\n  unverified EXT-OAI-177: external:openai-math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb:lean/ComparatorChallenges/CoboundaryExpanders.lean\n  unverified EXT-OAI-243: external:openai-math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb:lean/ComparatorChallenges/WitnessedChoice.lean\n  unverified EXT-OAI-266: external:openai-math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb:lean/ComparatorChallenges/MUBSix.lean\n  unverified PROD-KERNEL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-KERNEL-NEXT-1: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-KERNEL-ROUTING: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P1: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P1-KILL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P1-NEXT-1: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P2: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P2-KILL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P2-NEXT-1: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P3: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P3-KILL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P3-NEXT-1: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P3-NEXT-2: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P4: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P4-KILL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P4-NEXT-1: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P4-NEXT-2: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P5: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P5-KILL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified PROD-P5-NEXT-2: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified REV-SMRM-P1-LOSS: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified REV-SMRM-P1-QUOTIENT: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified REV-SMRM-P2-NUMERAL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified REV-SMRM-P3-MINE: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified REV-SMRM-P4-FUTURE: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\n  unverified WDP-CHS-O03: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md\nPASS\n",
      "status": "PASS"
    },
    {
      "kind": "NATIVE_REGISTRY",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "omega_engine_atlas/coda_atlas/F004_papers/plans/validate_wdp_rust_routes.py",
        "--binary",
        "/tmp/coda-rust-target/debug/omega_symbol_game"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "exit_code": 0,
      "output": "{\"action\": \"architecture_dag_verify\", \"authority_effect\": \"None\", \"error\": null, \"result\": {\"artifacts_checked\": 163, \"authority_effect\": \"None\", \"declared_new_routes\": 77, \"edges\": 112, \"evidence_scope\": \"graph_structure_current_file_digests_and_named_anchors_only\", \"graph_digest_sha256\": \"668945e4a735473aa28d2d53c629fb7b0141bc6faf8102b776859e9f24bd6ce3\", \"implemented_routes\": 85, \"nodes\": 107, \"open_obligation_routes\": 6, \"open_obligations\": 6, \"schema_version\": \"omega.wdp.architecture-dag.v1\", \"topological_order\": [\"WDP\", \"PREGEN\", \"N_HODGE\", \"N_DAG\", \"N_QUESTION_QUOTIENT\", \"N_APPM_T1\", \"N_WDP_21_16_WDP\", \"N_PROD_KERNEL_NEXT_1\", \"N_PROD_KERNEL_STUB_1\", \"N_PROD_P3_NEXT_1\", \"N_PROD_P5_NEXT_1\", \"N_PROD_P4_NEXT_1\", \"N_WDP_APPX_REPORT_DOMAIN\", \"N_PROD_KERNEL_KILL\", \"N_PROD_P1_KILL\", \"N_PROD_P2_KILL\", \"N_PROD_P3_KILL\", \"N_PROD_P4_NEXT_2\", \"N_PROD_P5_KILL\", \"N_FINITE_BELIEF_GAME\", \"GENESIS\", \"N_DAG_HOST\", \"N_CONTINUATION_QUOTIENT\", \"N_PROD_P2_NEXT_1\", \"N_PROD_P1_NEXT_1\", \"N_PROD_KERNEL_NEXT_2\", \"N_PROD_P3_NEXT_2\", \"N_PROD_P5_NEXT_2\", \"ONGOING\", \"N_GENESIS\", \"N_GENESIS_QUESTIONS\", \"N_GENESIS_PASSAGE\", \"N_GENESIS_REFUSAL\", \"N_DAG_PY\", \"N_PROD_P2_NEXT_2\", \"N_PROD_P1_NEXT_2\", \"N_REV_SMRM_P1_LOSS\", \"CODA\", \"N_ONGOING\", \"O_HISTORY\", \"N_GENESIS_LGGR\", \"N_GENESIS_INFORMATION\", \"N_GENESIS_BOOLEAN\", \"N_GENESIS_TRANSLATION\", \"DDC\", \"N_CODA\", \"LGGR\", \"N_DDC\", \"PO\", \"N_LGGR\", \"N_LGGR_COLOR_MINIMUM\", \"FQM\", \"PO035\", \"N_TRACE\", \"N_PO_CHART\", \"N_PO_LEAKAGE\", \"N_GENESIS_STABLE_CARRIER\", \"PO001\", \"N_LGGR_CHROMATIC_RECEIPT\", \"PO034\", \"FSP\", \"MUB6\", \"N_PACKET\", \"N_STORAGE\", \"O_OPERATIONAL\", \"N_FINITE_BELL_EXTENSION\", \"GR\", \"N_GAUGE\", \"O_METRIC\", \"N_CERT\", \"N_PO_PROJECTION_RECEIPT\", \"N_GENESIS_SEQUENTIAL_COMPOSITION\", \"N_GENESIS_PASSAGE_LGGR\", \"N_GENESIS_INDEPENDENCE\", \"N_GENESIS_JOINT\", \"N_GENESIS_STREAM\", \"N_GENESIS_RESOURCE_EXTENSION\", \"N_PO001_OPERATOR_DGA\", \"N_PO001_GAUGE_EXTENSION\", \"N_PO001_LOSS_SEPARATION\", \"N_PO001_ANGLE_SCALARS\", \"N_PO001_METRIC_DEFICIT\", \"PO033\", \"N_PRODUCT\", \"FTC\", \"N_SIGN\", \"N_O8_CRITICAL_SCALING\", \"N_WEYL\", \"O_MUB6\", \"N_MUB6_FINITE_WORK\", \"N_HOST\", \"N_REGGE\", \"N_SO4\", \"N_APPM_T4\", \"N_GENESIS_TRACE\", \"N_JOINT_DYNAMICS\", \"N_ADAPTIVE\", \"N_NEVILLE\", \"O_ANALYTIC\", \"N_APPM_T2\", \"N_APPM_T3\", \"N_JOINT_CONTINUUM\", \"N_MUB\", \"N_PY\", \"O_RELEASE\", \"N_GENESIS_BELL_EXPERIMENT\", \"N_ENCLOSURE\"]}, \"schema_version\": \"omega.symbol-game.runtime-outcome.v1\", \"success\": true}\n",
      "status": "PASS"
    }
  ],
  "source_bindings": [
    {
      "path": "omega_engine/crates_rs/omega_functional/src/lib.rs",
      "sha256": "d214d15e3458524463839322eb33712d459ec9f852aa0d0837a005b736ba772a"
    },
    {
      "path": "omega_engine/crates_rs/omega_functional/src/loss_curvature.rs",
      "sha256": "6b9d777f01e6e719051e1477de73d14b898d1b7dcf448b8e695be6d6afd2bac9"
    },
    {
      "path": "omega_engine/crates_rs/omega_functional/tests/loss_curvature.rs",
      "sha256": "060211584eb9bf3b2de162fb4a33d4f9b65ff162d135a0be612d8328a275f004"
    },
    {
      "path": "omega_engine/crates_rs/omega_general_relativity/src/certified_dihedral.rs",
      "sha256": "a84f7b67dcd7156bf30b7362af38c319e0c1f34e43f05c203877f664d8da3b7c"
    },
    {
      "path": "omega_engine/crates_rs/omega_general_relativity/src/lib.rs",
      "sha256": "b4af8c148797ea63bd1e821b4d862e16494a66bfcd496f8914ee967afa01c03b"
    },
    {
      "path": "omega_engine/crates_rs/omega_general_relativity/tests/certified_dihedral.rs",
      "sha256": "dc7bc1ac105c41a19d7470e5dac6ad1b54c401deb5b2f2b9e578b781e5bd35e5"
    },
    {
      "path": "omega_engine/crates_rs/omega_number_theory/src/certified_angles.rs",
      "sha256": "60f3800e6f91c297b77c8a13f9bbaa2014dbd2737936e0b318f5967a8a175fa7"
    },
    {
      "path": "omega_engine/crates_rs/omega_number_theory/src/lib.rs",
      "sha256": "a0a1f72f50d3d44da9130f079314be08fd803a083ebde72dc049c5bb1fecd1fd"
    },
    {
      "path": "omega_engine/crates_rs/omega_number_theory/tests/certified_angles.rs",
      "sha256": "03e6f443b261324e70011acd104e1941b49cc9aa88728bb2822bee0e83e4f136"
    },
    {
      "path": "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/certified_geometry.py",
      "sha256": "603f2112824cd7ad86352f028975c9f49c9a171cf3129b4a8a7217ed979152a1"
    },
    {
      "path": "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/loss_curvature.py",
      "sha256": "033b26845190e1a48cd4a0a815817d6bb13850bcbd0aa2f54a2726589977bd0f"
    },
    {
      "path": "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_certified_geometry.py",
      "sha256": "7fea28cd54f5be096aaeb687059f96d6a9b67504c0d048b652e994f52df94c9a"
    },
    {
      "path": "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_loss_curvature.py",
      "sha256": "a4992bf8352e4c5ec9f8b3f9e4af7a2e9785c9868cfdd794735daeb36cf2b305"
    },
    {
      "path": "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4/ConcreteIncidence.lean",
      "sha256": "9328c081d793dd0211472fa7f00fb2db342e0713800025ed89ea56b46c70dfd1"
    },
    {
      "path": "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4/FlatLossAndCurvature.lean",
      "sha256": "bae0816fb203dc228c031a9f89ebf63e44adcfbaa84e9e4421c0872381462c8b"
    },
    {
      "path": "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4/lake-manifest.json",
      "sha256": "1a3b13c5950bfa08efcd2cc64bac27441421b8fae3cbe956e7e7879ff4a1421c"
    },
    {
      "path": "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4/lakefile.lean",
      "sha256": "42af0021f143c59e2917792bf0f2c31c02f27e94a000c6fd82476bc31d4b7307"
    },
    {
      "path": "omega_engine_atlas/coda_atlas/F004_papers/plans/test_goal_dag.py",
      "sha256": "3245d3702ea2e77827cc42e360d0ce638c0f70eab5c988d29d794ba5ebaf97ef"
    }
  ],
  "superseded_executions": [
    {
      "kind": "PLANNING_TEST",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "-m",
        "pytest",
        "-o",
        "addopts=",
        "--import-mode=importlib",
        "omega_engine_atlas/coda_atlas/F004_papers/plans/test_goal_dag.py",
        "omega_engine_atlas/coda_atlas/F004_papers/plans/test_validate_wdp_rust_routes.py"
      ],
      "cwd": "/workspace/paper-dag-and-publication-review",
      "environment": {
        "OMEGA_SYMBOL_GAME_HOST": "/tmp/coda-rust-target/debug/omega_symbol_game"
      },
      "exit_code": 1,
      "status": "FAIL",
      "output": "============================= test session starts ==============================\nplatform linux -- Python 3.12.14, pytest-9.1.1, pluggy-1.6.0\nrootdir: /workspace/paper-dag-and-publication-review\nconfigfile: pytest.ini\nplugins: anyio-4.14.2\ncollected 85 items\n\nomega_engine_atlas/coda_atlas/F004_papers/plans/test_goal_dag.py ....... [  8%]\n............F..............................F..............               [ 76%]\nomega_engine_atlas/coda_atlas/F004_papers/plans/test_validate_wdp_rust_routes.py . [ 77%]\n...................                                                      [100%]\n\n=================================== FAILURES ===================================\n_______________________ test_committed_dag_is_canonical ________________________\n\n    def test_committed_dag_is_canonical() -> None:\n        text = goal_dag.DAG_FILE.read_text(encoding=\"utf-8\")\n        rows = [json.loads(line) for line in text.splitlines()]\n        expected = \"\".join(\n            goal_dag.canonical_line(row) + \"\\n\" for row in sorted(rows, key=lambda row: row[\"id\"])\n        )\n>       assert text == expected\nE       assert '{\"id\": \"BRID...e replay.\"}\\n' == '{\"id\": \"BRID...sults\\').\"}\\n'\nE         \nE         Skipping 250033 identical leading characters in diff, use -v to show\nE         - : \"PO001-HETEROGENEOUS-LEAN\", \"kind\": \"formalization\", \"title\": \"Formal heterogeneous endpoint-Hom realization\", \"statement\": \"Construct vertex blocks or corners in a common matrix ring and prove that the actual heterogeneous-fiber cup and differential transport faithfully to the concrete strict-poset Lean algebra. Include a degree-zero selector detector and exact scope of graded Jacobi.\", \"status\": \"open\", \"depends_on\": [\"PO001-FORMAL-REPLAY\", \"PO001-ALL-DEGREE-CURVED\"], \"depends_reason\": {\"PO001-FOR...\nE         \nE         ...Full output truncated (129 lines hidden), use '-vv' to show\n\nomega_engine_atlas/coda_atlas/F004_papers/plans/test_goal_dag.py:197: AssertionError\n_____________ test_upgrade_residuals_survive_removal_of_both_plans _____________\n\n    def test_upgrade_residuals_survive_removal_of_both_plans() -> None:\n        root = goal_dag.repo_root(HERE)\n        nodes, report = goal_dag.validate(goal_dag.DAG_FILE, root)\n        assert report.errors == []\n        ids = set(nodes['MS-PO001-RESIDUAL'].depends_on)\n>       assert ids == {\n            'PO001-HIGHER-COHERENCE', 'PO001-ALL-DEGREE-CURVED',\n            'PO001-GAUGE-RECTIFICATION', 'PO001-NATIVE-TRANSPORT',\n            'PO001-CHARGE-CURVATURE', 'PO001-REGGE-REALIZATION',\n            'PO001-EFFECTIVE-ENCLOSURES', 'PO001-FORMAL-REPLAY',\n        }\nE       AssertionError: assert {'PO001-ALL-D...US-LEAN', ...} == {'PO001-ALL-D...HERENCE', ...}\nE         \nE         Extra items in the left set:\nE         'PO001-HETEROGENEOUS-LEAN'\nE         Use -v to get more diff\n\nomega_engine_atlas/coda_atlas/F004_papers/plans/test_goal_dag.py:426: AssertionError\n=========================== short test summary info ============================\nFAILED omega_engine_atlas/coda_atlas/F004_papers/plans/test_goal_dag.py::test_committed_dag_is_canonical\nFAILED omega_engine_atlas/coda_atlas/F004_papers/plans/test_goal_dag.py::test_upgrade_residuals_survive_removal_of_both_plans\n========================= 2 failed, 83 passed in 1.56s =========================\n"
    }
  ],
  "corrections": "Canonical DAG ordering was restored. The original-residual test now requires retention of the eight original goals and permits additional well-formed residuals. The failed planning attempt is retained separately.",
  "dependency_profile": {
    "lean": "4.34.0",
    "mathlib": "5ed2965256430c3649e86755f9576b54eca72435",
    "packages": {
      "plausible": "118aa17ee84656b8bd727fef7c458ee8c833385c",
      "LeanSearchClient": "ddf04cf3949fa556442341e87d47f9f6e6074707",
      "importGraph": "e928b72544873815af278d38681b31c0293588e3",
      "proofwidgets": "106ff4fafc74ef4ac99d81dbf3ab399118f497a5",
      "aesop": "355695d523e41d0554926416cba2a2b3544fbbc9",
      "Qq": "6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259",
      "batteries": "f2effa3d803fda822b1f97b806c47cf2adfbcbc2",
      "Cli": "e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204",
      "mathlib": "5ed2965256430c3649e86755f9576b54eca72435"
    },
    "validation": "Cached Git HEAD revisions equal all nine committed dependency pins; focused commands use current lake env."
  }
}

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/operator_incidence_pr_review.json`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/operator_incidence_pr_review.json`
- sha256: `16b0640d9d079e76551931522a7ba15dd5ab1a6a4fafcb0679b057aac4333081`
- words: 522

```json
{
  "schema": "omega.po001.operator-incidence-pr-review.v1",
  "status": "PASS",
  "authority_effect": "None",
  "recorded_at_utc": "2026-10-14T03:29:26.745022+00:00",
  "pull_request": "private-upstream pull request 959",
  "original_head": "a8d9745979c62fe3701fb72b84a7c5be7c43d8ed",
  "main_during_review": "2ec57aaa96d0b99068114a81e6795c7ba4cbf37f",
  "reviewed_scope": "PR merge-base diff; operator Rust/Python, typed mathematical proofs, supplementary Lean assumptions, claim ledgers, DAG bindings and paper artifacts. No GitHub Actions or publication deposit used.",
  "findings": [
    {
      "priority": 2,
      "path": "omega_engine_atlas/coda_atlas/F004_papers/plans/README.md",
      "issue": "Present-tense all-eight-open and no-fresh-Lean prose contradicted the later scoped algebra/gauge supplement.",
      "resolution": "Explicitly distinguish the cleanup baseline from the two later completed goals and supplementary Lean profile."
    }
  ],
  "code_verdict": "No code defect found within the inspected and tested profile. Finite tests do not establish the written theorem for every finite poset.",
  "additional_controls": {
    "reference_posets": 219,
    "reference_scope": "Every labeled four-vertex strict poset: independent permutation chain oracle, flat completion, Bianchi and curvature square.",
    "native_and_reference": "Compare both equal and differing saturated products on 0->1->2->4 versus 0->3->4; retained paths have different lengths."
  },
  "baseline": {
    "receipt": "code/operator_incidence_verification.json",
    "source_commit": "a8d9745979c62fe3701fb72b84a7c5be7c43d8ed",
    "all_10_source_commitments_verified": true,
    "note": "Original receipt bytes are preserved; current expanded test sources are committed separately."
  },
  "versions": {
    "python": "3.12.14",
    "pytest": "9.1.1",
    "sympy": "1.14.0",
    "rustc": "1.99.0 (b940084d7 2026-09-28)",
    "cargo": "1.99.0 (5f94df478 2026-08-27)",
    "lean": "4.34.0",
    "lean_commit": "293d5d0c0c3f3dded4688b3ccd6a33939ac5102b",
    "mathlib_commit": "5ed2965256430c3649e86755f9576b54eca72435"
  },
  "executions": [
    {
      "kind": "CODE_DEMO_RUST",
      "cwd": "repository root",
      "command": [
        "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/cargo",
        "test",
        "--offline",
        "--locked",
        "--manifest-path",
        "omega_engine/crates_rs/Cargo.toml",
        "-j",
        "1",
        "-p",
        "omega_homology",
        "--test",
        "restriction_dga"
      ],
      "environment": {
        "CARGO_HOME": "/workspace/.toolchains/cargo",
        "CARGO_TARGET_DIR": "/tmp/coda-rust-target",
        "CARGO_INCREMENTAL": "0",
        "CARGO_PROFILE_DEV_DEBUG": "0",
        "CARGO_PROFILE_TEST_DEBUG": "0",
        "RUSTC": "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/rustc"
      },
      "exit_code": 0,
      "passed": 10,
      "scope": "Only the new exact homology target; existing unrelated contract-binding warnings do not certify those contracts."
    },
    {
      "kind": "CODE_DEMO_PYTHON",
      "cwd": "repository root",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "-m",
        "pytest",
        "-o",
        "addopts=",
        "--import-mode=importlib",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_operator_incidence_dga.py",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_gauge_rectification.py"
      ],
      "exit_code": 0,
      "passed": 50,
      "scope": "Two independent exact paper-control files; no unrestricted theorem inferred."
    },
    {
      "kind": "CODE_DEMO_PYTHON",
      "cwd": "repository root",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "-m",
        "pytest",
        "-o",
        "addopts=",
        "--import-mode=importlib",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_review_boundaries.py",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_curved_bicomplex.py",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_quantum_sheaf_contextuality.py"
      ],
      "exit_code": 0,
      "passed": 25,
      "scope": "Existing curved, normal-form and Bell-gluing regression controls; three named files."
    },
    {
      "kind": "CODE_DEMO_PYTHON",
      "cwd": "repository root",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "-m",
        "pytest",
        "-o",
        "addopts=",
        "--import-mode=importlib",
        "omega_engine_atlas/coda_atlas/F004_papers/plans/test_goal_dag.py",
        "omega_engine_atlas/coda_atlas/F004_papers/plans/test_validate_wdp_rust_routes.py"
      ],
      "environment": {
        "OMEGA_SYMBOL_GAME_HOST": "/tmp/coda-rust-target/debug/omega_symbol_game"
      },
      "exit_code": 0,
      "passed": 85,
      "scope": "Planning, source-custody and native-registry controls, not mathematical proof."
    },
    {
      "kind": "LEAN4_PROOF",
      "cwd": "repository root",
      "command": [
        "/workspace/.toolchains/lean-4.34.0-linux/bin/lean",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4/AllDegreeCurvature.lean"
      ],
      "environment": {
        "LEAN_PATH": "/workspace/.toolchains/mathlib4-v4.34.0/.lake/build/lib/lean:/workspace/.toolchains/mathlib4-v4.34.0/.lake/packages/batteries/.lake/build/lib/lean:/workspace/.toolchains/mathlib4-v4.34.0/.lake/packages/Qq/.lake/build/lib/lean:/workspace/.toolchains/mathlib4-v4.34.0/.lake/packages/aesop/.lake/build/lib/lean:/workspace/.toolchains/mathlib4-v4.34.0/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/workspace/.toolchains/mathlib4-v4.34.0/.lake/packages/proofwidgets/.lake/build/lib/lean:/workspace/.toolchains/mathlib4-v4.34.0/.lake/packages/plausible/.lake/build/lib/lean:/workspace/.toolchains/mathlib4-v4.34.0/.lake/packages/importGraph/.lake/build/lib/lean"
      },
      "scope": "Supplementary profile; original rc1/de5 package not replayed.",
      "exit_code": 0,
      "declarations": 6,
      "axiom_report": [
        "'Paper001AllDegree.ParityDGA.differential_odd_is_even' depends on axioms: [propext]",
        "'Paper001AllDegree.ParityDGA.curvature_even' depends on axioms: [propext]",
        "'Paper001AllDegree.ParityDGA.covariant_leibniz' depends on axioms: [propext]",
        "'Paper001AllDegree.ParityDGA.covariant_square' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Paper001AllDegree.ParityDGA.bianchi' depends on axioms: [propext]",
        "'Paper001AllDegree.ParityDGA.invertible_endpoints_preserve_zero' depends on axioms: [propext]"
      ]
    }
  ],
  "native_registry": {
    "command": [
      "/workspace/.toolchains/review-venv/bin/python",
      "omega_engine_atlas/coda_atlas/F004_papers/plans/validate_wdp_rust_routes.py",
      "--binary",
      "/tmp/coda-rust-target/debug/omega_symbol_game",
      "--refresh-bindings",
      "--render"
    ],
    "exit_code": 0,
    "scope": "graph_structure_current_file_digests_and_named_anchors_only",
    "result": {
      "nodes": 104,
      "edges": 109,
      "implemented_routes": 82,
      "open_obligations": 6,
      "artifacts_checked": 157,
      "graph_digest_sha256": "c6cca77d2ec2b2741978986256f3684dd7565448554cda566358b86ac3d82f94"
    }
  },
  "limits": [
    "The original rc1/de5 Lean package remains unreplayed; only the recorded supplementary kernel compiled.",
    "All 219-poset enumeration is in the independent Python model; the native target has the separately listed finite controls.",
    "The six remaining PO-001 goals and native quantum reconstruction premises remain unaccepted.",
    "The original source archives and receipts were preserved."
  ],
  "current_source_sha256": {
    "omega_engine/crates_rs/omega_homology/src/restriction_dga.rs": "28b57a61fdacbf43acc2edf147db989118215d4e232b26eb50334765e8985d7c",
    "omega_engine/crates_rs/omega_homology/tests/restriction_dga.rs": "3aa4bcd1601cb34463de65be79b2e4adbbcf260110f6f99086f0e909d202be17",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/operator_incidence_dga.py": "7ab53fbd907f8052b0816beb3336f7b2e425a4d94ae856a3d257e8de4bd43922",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/operator_incidence_examples.py": "6603826c2f23d30a08e4facdd9ee784a7a5115cfe4cff7005b5b2c5efdef1204",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_gauge_rectification.py": "2793809b9b1f9ee78a31d16927ca4e8f9be86bf174f69e22bd8f36f8e5acc8e2",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_operator_incidence_dga.py": "2346c6f746f4477b4515d25d217e67fa74d5ac4a0f4e3c9b83b953325b88a2a9",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/covering_edge_descent.md": "f767b9cb9b3ea80a76ac028b78be9b4478571cd9e2a3930fb53dd7a6335856fb",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/covering_edge_descent_claim_ledger.yaml": "f3c323345df6352c5a11e89f3d91bb57566709cb0e7b693a25d5a59f9b9e241e",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4/AllDegreeCurvature.lean": "7325faa7e55d87fd5d3391fbab8af8aa3fdf2960436f909a4c07d728e8181a04",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4/lakefile.lean": "9c7b9f40f4449abd67afb62f6eec13141f323ba91552182b63cb2ea5bad93274"
  }
}

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/operator_incidence_verification.json`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/operator_incidence_verification.json`
- sha256: `9369449e15db27a3691e939214b1ac81bdd456bebbae416c8a74de83f937c1d3`
- words: 661

```json
{
  "schema": "omega.po001.operator-incidence-verification.v1",
  "status": "PASS",
  "authority_effect": "None",
  "recorded_at_utc": "2026-10-14T02:52:04.035392+00:00",
  "worktree_head_during_verification": "06009b4dbb34fdeaf678c55fd764add4dd92f891",
  "goal_ids": [
    "PO001-ALL-DEGREE-CURVED",
    "PO001-GAUGE-RECTIFICATION"
  ],
  "proof_scope": {
    "written": "Finite strict-chain endpoint-Hom algebra over a commutative unital ring (or bounded Banach operators); full graded identities, flatness detector, declared vertexwise GL gauge no-go and saturated-path flat-extension iff/uniqueness.",
    "lean": "Universal parity-algebra kernel under explicit DGA laws, and invertible-endpoint zero preservation. No poset construction, graded Jacobi or saturated-path formalization.",
    "computation": "Exact rational shape-bounded implementation (1..8 vertices, dimensions 1..4), complete components and verified inverse data. Finite tests do not establish the written universal theorem."
  },
  "versions": {
    "python": "3.12.14",
    "pytest": "9.1.1",
    "sympy": "1.14.0",
    "rustc": "1.99.0 (b940084d7 2026-09-28)",
    "cargo": "1.99.0 (5f94df478 2026-08-27)",
    "lean": "4.34.0",
    "lean_commit": "293d5d0c0c3f3dded4688b3ccd6a33939ac5102b",
    "mathlib_commit": "5ed2965256430c3649e86755f9576b54eca72435"
  },
  "executions": [
    {
      "kind": "CODE_DEMO_PYTHON",
      "cwd": "repository root",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "-m",
        "pytest",
        "-o",
        "addopts=",
        "--import-mode=importlib",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_operator_incidence_dga.py",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_gauge_rectification.py"
      ],
      "exit_code": 0,
      "passed": 48,
      "scope": "Two independent exact paper-control files; no unrestricted theorem inferred."
    },
    {
      "kind": "CODE_DEMO_RUST",
      "cwd": "repository root",
      "command": [
        "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/cargo",
        "test",
        "--offline",
        "--locked",
        "--manifest-path",
        "omega_engine/crates_rs/Cargo.toml",
        "-j",
        "1",
        "-p",
        "omega_homology",
        "--test",
        "restriction_dga"
      ],
      "environment": {
        "CARGO_HOME": "/workspace/.toolchains/cargo",
        "CARGO_TARGET_DIR": "/tmp/coda-rust-target",
        "CARGO_INCREMENTAL": "0",
        "CARGO_PROFILE_DEV_DEBUG": "0",
        "CARGO_PROFILE_TEST_DEBUG": "0",
        "RUSTC": "/workspace/.toolchains/rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/rustc"
      },
      "exit_code": 0,
      "passed": 9,
      "scope": "Only the new exact homology target; existing unrelated contract-binding warnings do not certify those contracts."
    },
    {
      "kind": "LEAN4_PROOF",
      "cwd": "repository root",
      "command": [
        "/workspace/.toolchains/lean-4.34.0-linux/bin/lean",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4/AllDegreeCurvature.lean"
      ],
      "environment": {
        "LEAN_PATH": "/workspace/.toolchains/mathlib4-v4.34.0/.lake/build/lib/lean:/workspace/.toolchains/mathlib4-v4.34.0/.lake/packages/batteries/.lake/build/lib/lean:/workspace/.toolchains/mathlib4-v4.34.0/.lake/packages/Qq/.lake/build/lib/lean:/workspace/.toolchains/mathlib4-v4.34.0/.lake/packages/aesop/.lake/build/lib/lean:/workspace/.toolchains/mathlib4-v4.34.0/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/workspace/.toolchains/mathlib4-v4.34.0/.lake/packages/proofwidgets/.lake/build/lib/lean:/workspace/.toolchains/mathlib4-v4.34.0/.lake/packages/plausible/.lake/build/lib/lean:/workspace/.toolchains/mathlib4-v4.34.0/.lake/packages/importGraph/.lake/build/lib/lean"
      },
      "exit_code": 0,
      "declarations": 6,
      "axiom_report": [
        "'Paper001AllDegree.ParityDGA.differential_odd_is_even' depends on axioms: [propext]",
        "'Paper001AllDegree.ParityDGA.curvature_even' depends on axioms: [propext]",
        "'Paper001AllDegree.ParityDGA.covariant_leibniz' depends on axioms: [propext]",
        "'Paper001AllDegree.ParityDGA.covariant_square' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Paper001AllDegree.ParityDGA.bianchi' depends on axioms: [propext]",
        "'Paper001AllDegree.ParityDGA.invertible_endpoints_preserve_zero' depends on axioms: [propext]"
      ],
      "scope": "Supplementary profile; original rc1/de5 package not replayed."
    },
    {
      "kind": "CODE_DEMO_PYTHON",
      "cwd": "repository root",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "-m",
        "pytest",
        "-o",
        "addopts=",
        "--import-mode=importlib",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_review_boundaries.py",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_curved_bicomplex.py",
        "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_quantum_sheaf_contextuality.py"
      ],
      "exit_code": 0,
      "passed": 25,
      "scope": "Existing curved, normal-form and Bell-gluing regression controls; three named files."
    },
    {
      "kind": "CODE_DEMO_PYTHON",
      "cwd": "repository root",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "-m",
        "pytest",
        "-o",
        "addopts=",
        "--import-mode=importlib",
        "omega_engine_atlas/coda_atlas/F004_papers/plans/test_goal_dag.py",
        "omega_engine_atlas/coda_atlas/F004_papers/plans/test_validate_wdp_rust_routes.py"
      ],
      "environment": {
        "OMEGA_SYMBOL_GAME_HOST": "/tmp/coda-rust-target/debug/omega_symbol_game"
      },
      "exit_code": 0,
      "passed": 85,
      "scope": "Planning, source-custody and native-registry controls, not mathematical proof."
    },
    {
      "kind": "source_binding_check",
      "cwd": "repository root",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "omega_engine_atlas/coda_atlas/F004_papers/plans/validate_wdp_rust_routes.py",
        "--binary",
        "/tmp/coda-rust-target/debug/omega_symbol_game",
        "--refresh-bindings",
        "--render"
      ],
      "exit_code": 0,
      "result": {
        "artifacts_checked": 157,
        "authority_effect": "None",
        "declared_new_routes": 74,
        "edges": 109,
        "evidence_scope": "graph_structure_current_file_digests_and_named_anchors_only",
        "graph_digest_sha256": "e97d28a65ba2073112e9f9b44b38825c8aeb658cfc78dd41a780b693a169f31b",
        "implemented_routes": 82,
        "nodes": 104,
        "open_obligation_routes": 6,
        "open_obligations": 6,
        "schema_version": "omega.wdp.architecture-dag.v1",
        "topological_order": [
          "WDP",
          "PREGEN",
          "N_HODGE",
          "N_DAG",
          "N_QUESTION_QUOTIENT",
          "N_APPM_T1",
          "N_WDP_21_16_WDP",
          "N_PROD_KERNEL_NEXT_1",
          "N_PROD_KERNEL_STUB_1",
          "N_PROD_P3_NEXT_1",
          "N_PROD_P5_NEXT_1",
          "N_PROD_P4_NEXT_1",
          "N_WDP_APPX_REPORT_DOMAIN",
          "N_PROD_KERNEL_KILL",
          "N_PROD_P1_KILL",
          "N_PROD_P2_KILL",
          "N_PROD_P3_KILL",
          "N_PROD_P4_NEXT_2",
          "N_PROD_P5_KILL",
          "N_FINITE_BELIEF_GAME",
          "GENESIS",
          "N_DAG_HOST",
          "N_CONTINUATION_QUOTIENT",
          "N_PROD_P2_NEXT_1",
          "N_PROD_P1_NEXT_1",
          "N_PROD_KERNEL_NEXT_2",
          "N_PROD_P3_NEXT_2",
          "N_PROD_P5_NEXT_2",
          "ONGOING",
          "N_GENESIS",
          "N_GENESIS_QUESTIONS",
          "N_GENESIS_PASSAGE",
          "N_GENESIS_REFUSAL",
          "N_DAG_PY",
          "N_PROD_P2_NEXT_2",
          "N_PROD_P1_NEXT_2",
          "N_REV_SMRM_P1_LOSS",
          "CODA",
          "N_ONGOING",
          "O_HISTORY",
          "N_GENESIS_LGGR",
          "N_GENESIS_INFORMATION",
          "N_GENESIS_BOOLEAN",
          "N_GENESIS_TRANSLATION",
          "DDC",
          "N_CODA",
          "LGGR",
          "N_DDC",
          "PO",
          "N_LGGR",
          "N_LGGR_COLOR_MINIMUM",
          "FQM",
          "PO035",
          "N_TRACE",
          "N_PO_CHART",
          "N_PO_LEAKAGE",
          "N_GENESIS_STABLE_CARRIER",
          "PO001",
          "N_LGGR_CHROMATIC_RECEIPT",
          "PO034",
          "FSP",
          "MUB6",
          "N_PACKET",
          "N_STORAGE",
          "O_OPERATIONAL",
          "N_FINITE_BELL_EXTENSION",
          "GR",
          "N_GAUGE",
          "O_METRIC",
          "N_CERT",
          "N_PO_PROJECTION_RECEIPT",
          "N_GENESIS_SEQUENTIAL_COMPOSITION",
          "N_GENESIS_PASSAGE_LGGR",
          "N_GENESIS_INDEPENDENCE",
          "N_GENESIS_JOINT",
          "N_GENESIS_STREAM",
          "N_GENESIS_RESOURCE_EXTENSION",
          "N_PO001_OPERATOR_DGA",
          "N_PO001_GAUGE_EXTENSION",
          "PO033",
          "N_PRODUCT",
          "FTC",
          "N_SIGN",
          "N_O8_CRITICAL_SCALING",
          "N_WEYL",
          "O_MUB6",
          "N_MUB6_FINITE_WORK",
          "N_HOST",
          "N_REGGE",
          "N_SO4",
          "N_APPM_T4",
          "N_GENESIS_TRACE",
          "N_JOINT_DYNAMICS",
          "N_ADAPTIVE",
          "N_NEVILLE",
          "O_ANALYTIC",
          "N_APPM_T2",
          "N_APPM_T3",
          "N_JOINT_CONTINUUM",
          "N_MUB",
          "N_PY",
          "O_RELEASE",
          "N_GENESIS_BELL_EXPERIMENT",
          "N_ENCLOSURE"
        ]
      },
      "binary_sha256": "6559d2c1badf04275e34976543e6365cb472470557875b4d06c6aec37800ac95",
      "scope": "Existing registry verifier checks current file commitments and anchors. The new algebra is exercised by the focused cargo target, not exposed through this host."
    },
    {
      "kind": "source_binding_check",
      "cwd": "repository root",
      "command": [
        "/workspace/.toolchains/review-venv/bin/python",
        "omega_engine_atlas/coda_atlas/F004_papers/plans/goal_dag.py",
        "check"
      ],
      "exit_code": 0,
      "nodes": 267,
      "done": 126,
      "paired_bindings": 126,
      "anchors_checked": 737,
      "external_unverified": 31,
      "strict_exit_code": 1,
      "scope": "Strict mode intentionally refuses the same 31 unavailable external citations."
    }
  ],
  "pinned_package_replay": {
    "status": "NOT_RUN",
    "lean_toolchain": "leanprover/lean4:v4.34.0-rc1",
    "mathlib_commit": "de5ce8a9a66a4aa68a9bdbb35b63a06d34d9ca11",
    "reason": "Available Lean/mathlib profile differs from the paper pins; no full download/build was attempted within the local disk budget."
  },
  "remaining_obligations": [
    "Typed higher coherence",
    "Native history/transport correspondence",
    "Charge versus operator norm",
    "Metric Regge realization",
    "Effective geometric enclosures",
    "Pinned formal replay; poset and path construction are not formalized",
    "Other gauge actions and physical operational availability",
    "Native quantum carrier reconstruction and positive Bell gluing"
  ],
  "source_sha256": {
    "omega_engine/crates_rs/omega_homology/src/restriction_dga.rs": "28b57a61fdacbf43acc2edf147db989118215d4e232b26eb50334765e8985d7c",
    "omega_engine/crates_rs/omega_homology/tests/restriction_dga.rs": "90737364c276bfb15c2cd14af236e5e0b902f2b3dd353b88a798e50492b00106",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/operator_incidence_dga.py": "7ab53fbd907f8052b0816beb3336f7b2e425a4d94ae856a3d257e8de4bd43922",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/operator_incidence_examples.py": "6603826c2f23d30a08e4facdd9ee784a7a5115cfe4cff7005b5b2c5efdef1204",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_gauge_rectification.py": "00acbfebaff2615edb2f6ba9065d788542f37b74835daa5f7033522904dd459c",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/code/tests/test_operator_incidence_dga.py": "3e58a39519f8030647b7b9659bb2dd2a1011721d21c5d81e081ce17ee874c94c",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/covering_edge_descent.md": "f767b9cb9b3ea80a76ac028b78be9b4478571cd9e2a3930fb53dd7a6335856fb",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/covering_edge_descent_claim_ledger.yaml": "f3c323345df6352c5a11e89f3d91bb57566709cb0e7b693a25d5a59f9b9e241e",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4/AllDegreeCurvature.lean": "7325faa7e55d87fd5d3391fbab8af8aa3fdf2960436f909a4c07d728e8181a04",
    "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves/lean4/lakefile.lean": "9c7b9f40f4449abd67afb62f6eec13141f323ba91552182b63cb2ea5bad93274"
  },
  "historical_artifacts": "Original source archives, lean4/manifest.json and previous receipts were preserved."
}

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/docs/derivations_2026_10_14.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/docs/derivations_2026_10_14.md`
- sha256: `63f7f5fd05c33061b965a65f3a3f19e76a0c68ea7fe26e4b73d9cd0e1ce5da9b`
- words: 705

```markdown
# All-Degree Operator Algebra and Gauge Rectification

This working supplement discharges `PO001-ALL-DEGREE-CURVED` and
`PO001-GAUGE-RECTIFICATION` for their explicitly declared carriers and action.
It has not been deposited as a new publication.

The table records the initial derivation baseline. The later requested PR #959
review checks 10 Rust tests and 50 focused Python controls, including all 219
labeled four-vertex posets in the reference model and unequal-length saturated
paths in both implementations. Its [separate receipt](../code/operator_incidence_pr_review.json)
records current source commitments. The original 9-test/48-control receipt is
preserved as the baseline, with its hashes bound to the original PR head.

| Layer | Accepted result | Limit |
| --- | --- | --- |
| Written proof | [§4.1](../covering_edge_descent.md#41-curved-differential-derivation-identity-theorem-41): associative strict-chain product, nilpotent internal differential, both graded Leibniz laws, all-degree curvature identity, Bianchi identity and full degree-zero detector of flatness | No lax 2-presheaf or normalized weak-chain subcomplex is constructed |
| Written proof | [§4.4](../covering_edge_descent.md#44-conditional-additive-normal-form-theorem-44): invertible vertexwise gauge covariance, gauge-orbit flatness iff already flat, and unique flat cover extension iff all saturated path products agree | Other actions and physical gauge availability are not classified; arbitrary GL transformations can change fixed Banach norm bounds |
| Rust | `omega_homology::restriction_dga`: reusable exact rational operators, graded Lie bracket, validated inverse action, exhaustive flat-cover extension or disagreeing paths | At most eight vertices and fiber dimensions at most four; every component required; no norm or positivity computation |
| Python | [Independent model](../code/operator_incidence_dga.py), 48 focused controls in two test files | Finite controls are not the all-poset proof |
| Lean | [AllDegreeCurvature.lean](../lean4/AllDegreeCurvature.lean): six declarations, including covariant Leibniz, curvature square, Bianchi and invertible-endpoint zero preservation | Assumes the parity DGA laws; does not construct the incidence differential or prove saturated-chain completion |

The finite controls use noncommuting matrices, heterogeneous fibers, and an
eight-vertex chain with nonzero curvature squares in degrees zero through four.
They also check a non-numerically ordered poset, the zero spaces above the chain
height, the exact diamond obstruction 1/4 versus 1/6, both normal-form mixed
terms, and malformed coverage, carrier, degree, scalar, shape and inverse data.
The rational example |1−t|+|t|=1 for all t in [0,1] refutes uniqueness from an
ℓ¹ optimum alone. Testing only the global identity operator misses curvature;
vertex selectors recover each component.

The graded commutator supplies an exact algebraic Lie bridge, including the odd
connection anticommutator. Written associative expansion gives graded Jacobi;
both implementations check it in the finite profile. The Lean module does not
formalize graded Jacobi or the poset construction.

## Reproduction

From the package root, run only the named Python files:

``​`sh
python -m pytest -o addopts='' code/tests/test_operator_incidence_dga.py code/tests/test_gauge_rectification.py
``​`

From the repository root, with the declared Cargo dependencies available:

``​`sh
cargo test --offline --locked --manifest-path omega_engine/crates_rs/Cargo.toml -j 1 -p omega_homology --test restriction_dga
``​`

The actual runs used Python 3.12.14, pytest 9.1.1, and Rust/Cargo 1.99.0, with
debug information and incremental Rust compilation disabled to fit the local
disk budget. Existing contract-binding build warnings are not validation of
those unrelated contracts. The initial Rust test compilation missed the
`Signed` trait import; it was repaired before the successful final run.

The supplementary Lean replay used Lean 4.34.0, commit
`293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`, and cached mathlib revision
`5ed2965256430c3649e86755f9576b54eca72435`. Set `LEAN_PATH` to the mathlib and
dependency build-library roots and invoke `lean lean4/AllDegreeCurvature.lean`.
The exact invocation and source commitments are in the
[machine receipt](../code/operator_incidence_verification.json).

This differs from the unchanged paper pin, Lean `v4.34.0-rc1` and mathlib
`de5ce8a9a66a4aa68a9bdbb35b63a06d34d9ca11`. That pinned Lake package was not
replayed. The six accepted declarations printed no `sorryAx`; five depend on
`propext`, while `covariant_square` also depends on `Classical.choice` and
`Quot.sound`. These are declaration-specific results, not a blanket audit of
the other Lean sources. Earlier unsuccessful edits were repaired before the
final exit-zero replay; historical manifests were preserved.

## Programme boundary

The two results strengthen the typed composition layer of the WDP/PO programme.
They distinguish a genuine change of representation from changing the admitted
restriction system. They do not derive fibers, scalars, a positive cone,
operational availability, quantum composition, or a carrier quotient from
native Genesis histories. Bell positive gluing remains a separate test, and
generic non-flat H² remains unavailable. Six other PO-001 DAG residuals remain
open or blocked, including higher coherence, native transport and pinned formal
replay. The rendered manuscript and development archive are updated artifacts,
not authorization to publish.

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/docs/descriptions.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/docs/descriptions.md`
- sha256: `92dd5010fa092892f67aef04f60bd62ee478f9a196930588f5e9bf542b32517c`
- words: 1899

```markdown
# From Covering-Edge Descent Complexes to Functorial Presheaves and Coherence Defects (PO-001)

Subtitle: Strict Functorial Completion, Coboundary-Curvature Duality, and the Finite Obstruction Boundary

## Abstract

Covering-edge descent data on a finite poset assigns restriction maps only to adjacent comparable elements. A strict presheaf extension requires path independence of all saturated-chain composites (Path A). Alternatively, declaring maps on every comparable pair gives the composition defect K_{c,b,a} = r_{b,a} ∘ r_{c,b} − r_{c,a} (Path B). We show (d₁ d₀ s)_{c,b,a} = K_{c,b,a}(s(c)), characterize the flat locus, and compute the degree-3 boundary of the section-valued curvature. The operator identity δ₂ K = 0 holds without flatness, whereas δ₂ δ₁ T = K ∘ T − T ∘ K can be nonzero; a generic H² quotient therefore remains unavailable.

The finite computational extensions (Path C) include exact rational distance-to-image LP certificates, an additive normal form under path-independent cover data, bounded-curvature routing, and diamond commutator traces. The normal form retains mixed terms on longer triples. A cost-two distinction ledger records a declared charge rather than an independently derived operator norm. Simplicial face-poset examples verify the operator cocycle without identifying it with Regge deficit angles. Bell marginal restrictions remain flat even for a contextual PR box: contextuality is measured separately by failure of a nonnegative normalized global probability extension. An exact rational enclosure is given for the algebraic number 2(√2 − 1). Cyclotomic matrix fixtures certify finite Wilson-loop identities, gauge covariance, and ordered tetrahedral product closure.

The October 14 working supplement constructs the all-degree strict-chain operator algebra: D²f = K ⌣ f − f ⌣ K and DK = 0. Invertible vertexwise basis changes preserve zero curvature and cannot rectify a non-flat system. Flat cover extension is a separate operation, possible exactly under saturated-path agreement and then unique. Exact bounded Rust and independent Python controls accompany the written proofs. A supplementary Lean parity-algebra kernel is checked under explicit DGA assumptions; the pinned paper package was not replayed. Higher coherence, physical spacetime and generic non-flat cohomology remain outside these results. The supplement has not been redeposited.

## Why This Matters

In distributed state estimation, multi-agent coordination, and categorical data modeling across partially ordered sets, local consistency across covering edges (d₀ s = 0) does not entail global composability (K = 0). This discrepancy exemplifies the Local Green, Global Red (LGGR) principle: local agreement tests can succeed everywhere while chain composition remains obstructed.

This monograph establishes the precise mathematical dividing line between two legitimate paths:
1. Path A (Strict Functorial Completion): Demands path-independence of all saturated-chain compositions, completing covering-edge data into a genuine 1-categorical presheaf.
2. Path B (Curvature Cochain Geometry): Declares comparable-pair restrictions directly and measures composition defects as typed degree-2 curvature cochains K.

Crucially, the work shows that while the operator cocycle identity δ₂ K ≡ 0 holds unconditionally on arbitrary finite posets, the composition δ₂ δ₁ T = [K, T] does not vanish in general. As a result, im(δ₁) is not generally contained in ker(δ₂), preventing a generic H² cohomology quotient on non-flat systems. Path C complements these foundational results with finite exact algorithms: primal-dual LP certificates over ℚ, bounded-curvature routing algorithms with cemetery DAG logging, and cyclotomic non-abelian gauge holonomies over ℚ(ζ₈).

## Core Theorems

- Proposition 2.1a (Strict Completion from Covering Edges — Path A): Let P be a finite poset equipped with Banach fibers F(a) and contractive linear maps r_{b,a}: F(b) → F(a) on all covering edges a ≺ b. If for every comparable pair a ≤ c, the composition along every saturated chain from a to c is identical, there exists a unique functorial Banach presheaf F̂: Pᵒᵖ → Ban extending the covering data.
- Theorem 3.2 (Coboundary-Curvature Identity): For every section s ∈ C⁰ and every comparable triple a ≤ b ≤ c, direct expansion yields (d₁(d₀ s))(a,b,c) = K_{c,b,a}(s(c)), where intermediate section values cancel identically by linearity.
- Corollary 3.3 (Flat Locus Equivalence): The condition K_{c,b,a} = 0 for all a ≤ b ≤ c is equivalent to d₁ d₀ s = 0 for all sections s ∈ C⁰, and equivalent to satisfying chain composition on all triples.
- Theorem 3.4 (Finite d₂ K Boundary): For any quadruple a ≤ b ≤ c ≤ d, (d₂ K(s))(a,b,c,d) = K_{c,b,a}(r_{d,c} s(d)) − K_{c,b,a}(s(c)), vanishing whenever the lower triple is flat or the section is edge-compatible along the top link.
- Theorem 3.5 (Payload-Curvature LGGR Boundary): Local payload observations factor through the payload-only quotient, but two packets with identical payloads and differing curvatures (k ≠ l) cannot descend unless the equivalence relation explicitly preserves both payload and curvature.
- Theorem 3.6 (Unconditional Operator Cocycle Identity): On any finite poset, for arbitrary fibers and linear restrictions, (δ₂ K)(a,b,c,d) = r_{b,a} ∘ K_{d,c,b} − K_{d,c,a} + K_{d,b,a} − K_{c,b,a} ∘ r_{d,c} ≡ 0 on every quadruple, with zero hypotheses on section compatibility or lower flatness.
- Theorem 3.7 / 4.1 (Curved Differential Derivation & Generic H² Obstruction): On operator cochains C¹(P, Hom), (δ₂ δ₁ T)_{d,c,b,a} = [K, T]_{d,c,b,a} = K_{c,b,a} ∘ T_{d,c} − T_{b,a} ∘ K_{d,c,b}. Because this commutator is generically non-zero on non-flat systems (such as a scalar chain with residual 6), im(δ₁) ⊄ ker(δ₂), showing that ker(δ₂)/im(δ₁) is not a defined generic quotient for Path B.
- Theorem 4.2 (Four-Term Operator Comparison): Rearranging the operator cocycle yields r_{b,a} ∘ K_{d,c,b} + K_{d,b,a} = K_{d,c,a} + K_{c,b,a} ∘ r_{d,c} for all quadruples a ≤ b ≤ c ≤ d.
- Theorem 4.3 (Exact Primal-Dual Distance-to-Image Certification): In declared finite bases, the primal LP min_{t,u} 1ᵀ u subject to −u ≤ Z − D t ≤ u achieves strong duality with max_λ λᵀ Z subject to Dᵀ λ = 0, ‖λ‖_∞ ≤ 1. Feasible primal-dual pairs with equal rational objectives certify the optimal distance D₁(Z) = min_t ‖Z − D t‖₁ over ℚ.
- Theorem 4.4 (Cover-Preserving Additive Normal Form): Under the path-independence hypothesis of Proposition 2.1a, comparable-pair restrictions decompose as r = r̂ + A with A = 0 on covers, giving K_{c,b,a} = r̂_{b,a} ∘ A_{c,b} + A_{b,a} ∘ r̂_{c,b} + A_{b,a} ∘ A_{c,b} − A_{c,a}.
- Theorem 4.5 (Prime Triad Bounded-Curvature Routing Law): Under the Omega Engine Algorithm Prime Triad, packets proceed along covering paths if each step is an elementary cover (Prime 000), adapter maps satisfy descent soundness (Prime 001), and path curvature κ(γ) = ∑ ‖K‖₁ ≤ κ_max (Prime 002). Exceeding budget halts execution and logs a tombstone in the cemetery DAG.
- Theorem 4.6 (DDC Operational Commutator): On an elementary diamond lattice, the 8-letter Discrete Deformation Calculus commutator ⟦Λ, D⟧ = D_{a, b₁} ∘ Λ_{c, b₁} − D_{a, b₂} ∘ Λ_{c, b₂} evaluates to the diamond holonomy defect K_{c, b₁, a} − K_{c, b₂, a}, vanishing if and only if the diamond is flat.
- Theorem 4.9 (Bell Global Probability Gluing Criterion): The contextuality metric Γ_context(e) = min_{p ∈ Δ₁₆} ‖e − M_glue p‖₁ vanishes if and only if a global probability extension exists. Marginal restriction systems remain flat even when e is a contextual PR box (Γ_context = 2).
- Example 4.10 (Rational Enclosure of an Algebraic Number): For the algebraic number q = 2(√2 − 1), exact rational squaring yields 828/1000 < q < 829/1000 with interval width 1/1000.
- Theorem 4.11 & Corollary 4.11a (Exact Non-Abelian Simplicial Gauge Holonomy): Exact representations over cyclotomic field ℚ(ζ₈) certify Q₈, 2T, and SO(4) Wilson loop holonomies, gauge covariance, and exact boundary Bianchi closure ℬ(τ) = Iₙ across all 5 bounding tetrahedra of a 4-simplex with zero rounding error.

## Formal Verification and Computational Artifacts

- Lean 4 Mechanization: The current package has 20 theorem/module sources plus lakefile.lean. Selected concrete incidence, varying-Hom transport and finite ring transport identities are replayed under stable pinned Lean 4.34.0/Mathlib. Graded Jacobi, the full typed 2-category and older full-package roots are not blanket-formalized or replayed; historical receipts retain their old scope.
- Python Computational Reference Engine: Complete suite of exact rational and cyclotomic engines under code/:
  - exact.py, exactsym.py: Exact rational matrix arithmetic and linear solving.
  - cochain_complex.py, curvature_cochain.py: Poset cochain complexes and section-valued curvature operators.
  - operator_incidence_dga.py: All-degree strict-chain operator algebra and declared gauge/flat-cover controls, with reusable Rust ownership in omega_homology.
  - cohomology_quotient.py, curved_bicomplex.py: Operator-valued cochains, operator cocycle checks, and curved differential derivation testing.
  - exact_coda_solver.py: Primal-dual ℓ¹ distance-to-image LP solver over ℚ.
  - prime_triad_router.py: Bounded-curvature routing state machine and cemetery DAG audit.
  - ddc_poset_trace.py: DDC 8-letter rune trace and diamond operational commutator.
  - cyclotomic_gauge.py: Non-abelian 4D simplicial gauge holonomies and boundary Bianchi operators over ℚ(ζ₈).
  - The initial October 14 supplement reports 48 exact controls. The requested PR #959 review extends those two files to 50, including all 219 labeled four-vertex posets in the reference model and unequal-length saturated paths. Historical and focused regression runs retain their separate recorded scopes.
- Interactive Verification Notebook: jupyter_notebooks/00_enter_po001.ipynb provides ordinary-Python replayable demonstrations of core theorems without ambient kernel requirements.

## Scope Boundaries and Non-Claims

- Declared Finite Complexes: All algebraic identities apply to finite posets with linear restriction maps. Results do not assert infinite-dimensional limits, continuous manifolds, smooth fiber bundles, or quantum gravity.
- No Generic H² Quotient: Because δ₂ δ₁ T = [K, T] ≠ 0 in general, im(δ₁) ⊄ ker(δ₂) on non-flat systems. The quotient ker(δ₂)/im(δ₁) is not a defined generic cohomology group; distance-to-image certificates measure distance to im(δ₁), not a full cohomology invariant.
- Higher Coherence Remains Open: The all-degree strict-chain algebra does not construct compositor 2-cells, Mac Lane pentagons or lax 2-presheaves. Gauge classification covers only the explicitly declared vertexwise invertible action; physical availability and other rectification mechanisms remain separate.
- Model Conventions vs. Invariant Norms: The cost-two distinction ledger records a declared accounting charge, not an independently derived operator norm. Similarly, Bell contextuality is measured by failure of global probability extension on the simplex, whereas marginal restrictions are flat.

## Reproduction

Execute package checks and finite test suites directly:

``​`bash
# Install editable package
python -m pip install -e .

# Run the complete package verifier (checks 27 claim IDs, links, notebook replay, tests, and SHA256SUMS)
python scripts/verify_package.py

# Run targeted pytest suite
python -m pytest -q -p no:cacheprovider

# Verify checksum manifest
python scripts/regen_sha256sums.py --check
``​`

## Related Identifiers & Citations

- Canonical Monograph: From Covering-Edge Descent Complexes to Functorial Presheaves and Coherence Defects (Pre-Print v2.0, reviewed 2026-10-02)
- Zenodo Upload: <https://zenodo.org/uploads/23115851> (DOI: 10.5281/zenodo.23115851; former deposit: <https://zenodo.org/records/20710765>)
- Upstream Derivation: CODA Research Programme / Finite Obstruction Calculus (PO-001)
- Companion Literature: Projection Obstruction for Factorized States: Nonlinear Dynamics, Conditional ℓ1 Diagnostics, and Finite-Time Defect Bounds (PO-000, DOI: 10.5281/zenodo.21752743)

Current loss/incidence/geometry continuation (2026-10-14): the positive normalized flat-loss projection refutes a curvature floor from information loss alone; actual path separation gives sharp conditional norm bounds. Concrete common-ring strict-poset Lean operations now prove nilpotence, graded Leibniz and D²=[K,-] from definitions, on deliberately migrated stable dependency pins. Metric-bound rational dihedral/deficit intervals add written containment, precision and separation proofs, reusable native owners and independent Python controls. That receipt predates the heterogeneous block transport; older full-package roots and analytic Lean estimates remain outside the current replay. See docs/loss_incidence_angles_2026_10_14.md and its source-bound receipt. The subsequent five-derivation supplement updates the inventory to 20 theorem/module files plus lakefile.lean.

Five connected derivations (2026-10-14): faithful varying endpoint-Hom Lean
transport; a specified observed 2-category and normal lax functor with units,
interchange and pentagon; exact rational metric hinge transport with a winding
countermodel; minimal protected linear reports and unique lawful descent;
and sharp measured path-error bounds. Native Genesis/DDC and quantum carrier
reconstruction remain separate. See [current proof and execution scopes](five_connected_derivations_2026_10_14.md).

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/docs/five_connected_derivations_2026_10_14.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/docs/five_connected_derivations_2026_10_14.md`
- sha256: `bb1cb33403698a03dfc32f7db46244b399a3a9118ddc975d04bc91dce3a16e81`
- words: 436

```markdown
# Five Connected PO-001 Derivations

This supplement completes five selected goals under the exact scopes in
§§4.1c, 4.2a, 4.7c-d and 4.10c. It follows the merge of PR #967 at
`cba7e58c0e7b4c38aef800efe320f635f47b12b1`. AuthorityEffect: None.

| Goal | Mathematical result | Runtime owner | Formal scope |
| --- | --- | --- | --- |
| PO001-HETEROGENEOUS-LEAN | Faithful varying-Hom corner embedding and intrinsic strict-poset deletion/covariant laws | omega_homology::block_embedding | Actual varying modules and selector; graded Jacobi remains written/native |
| PO001-HIGHER-COHERENCE | Locally thin observed 2-category, kernel-preserving arrows, comparison cells, units, interchange and normal lax functor/pentagon | omega_homology::observed_2category | Ring comparison kernels; full category is written/native |
| PO001-REGGE-REALIZATION | Oriented metric hinge transport, basepoint conjugation, explicit K=W-I observation, and winding countermodel | omega_general_relativity::metric_hinge_transport | Written metric proof and exact rational rotations; no Lean geometry |
| PO001-PROTECTED-QUOTIENT-TRANSPORT | Coarsest finite linear answer quotient and unique functorial descended maps | omega_functional::protected_linear_quotient | Split descent/uniqueness kernels; RREF minimality written/executed |
| PO001-PATH-ERROR-TELESCOPING | Source-bound exact telescoping and sharp induced-l1 weighted bound | omega_functional::path_error | Arbitrary finite ring-word expansion; norm theorem written/executed |

The [execution receipt](../code/five_derivations_verification.json) records
versions, exact commands, exit codes, selected declaration dependencies and
source digests. Independent Python uses SymPy and a different row-space basis
from Rust; quotient coordinates need not match, but their protected classes
and original-question replay do. Finite controls do not establish an
unrestricted operational theory. Historical receipts keep their old limits.

The two new quotient/path goals are tractable children of the broader native
transport programme. That parent remains blocked on actual Genesis/DDC
preservation/reflection, continuation and price semantics and availability.
The quotient presupposes rational linear states/questions, positivity and
physical composition are not derived, and neither information loss nor
operator coherence establishes a quantum carrier. Bell positive gluing stays
separate from operator flatness.

The geometric bridge supplies an entire declared exact input class, not merely
one fixture. Outside rational normal cosines/sines it returns an explicit
refusal; angle enclosures remain applicable. Eight orthogonal sectors have
identity holonomy and nonzero unwrapped deficit, so branch data is essential.
General algebraic rotations, Lorentzian/global realization and physical
reconstruction remain obligations. The observed 2-category is locally thin
by construction; it cannot retain independent higher witnesses between the
same pair of arrows. Zero questions give a codiscrete envelope, while full
questions force flatness. No arbitrary natural transformations are supplied.

Selected Lean replay uses stable 4.34.0 and exact Mathlib 5ed2965 with the
committed dependency lock. It reports no sorryAx. Old roots and old rc1
pins are not blanket-certified. Package hashes, rebuilt TeX/PDF and the new
working archive are custody checks, recorded separately from mathematics;
no Zenodo deposit or final publication approval is implied.

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/docs/loss_incidence_angles_2026_10_14.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/docs/loss_incidence_angles_2026_10_14.md`
- sha256: `c27c771343845fb99a530551adf5eccb421716977a729f85a544e06fce71d989`
- words: 424

```markdown
# Loss, Concrete Incidence, and Geometric Enclosures

This working supplement closes three selected DAG goals under explicit scopes.
It has not been redeposited. Historical source archives, September manifests,
and the earlier October 14 receipts remain unchanged.

The flat-loss projection is positive, normalized, contractive and idempotent,
yet erases a protected question. Its actual curvature is zero. The sharp norm
floors in §4.7b require independently checked direct collapse and composed-path
answer separation. The Rust triangle verifier computes the path product;
neither a record count nor the cost-two convention is used as a measurement.

`ConcreteIncidence.lean` constructs the signed internal deletion and overlapping
cup over a common noncommutative ring. It defines strict-poset components and
proves intrinsic nilpotence, graded Leibniz and the curvature square, including
the independence needed for intermediate extension/restriction. A separate
endpoint-action theorem handles degree zero. A full varying endpoint-Hom block
embedding and graded Jacobi remain explicit formal obligations; the native
heterogeneous matrix implementation has wider scope than this Lean interface.

The project pins deliberately migrate from Lean 4.34.0-rc1 / Mathlib
`de5ce8a9a66a4aa68a9bdbb35b63a06d34d9ca11` to stable Lean 4.34.0 / Mathlib
`5ed2965256430c3649e86755f9576b54eca72435`. The committed Lake manifest locks
all nine dependency revisions, verified against the available caches. Current
focused elaboration uses `lake env lean`, with ignored local cache links.
The old pin was not replayed or relabeled as passing. The older full-package
roots and historical status legend do not acquire a blanket current pass.

The exact scalar owner uses the existing integer square root, alternating
arctangent remainders, rational range reduction, Machin's identity and the
shared rational Interval. The geometry owner extracts dihedral angles from
positive Euclidean Gram matrices and a shared squared-edge table on a closed
hinge cycle. Its sign report records actual interval separation, with a finite
`ContainsZero` result for flat or unresolved cases. The containment and stopping
proofs are in §4.10a-b; they are written analytic proofs, not Lean estimates.
The independent Python reference uses different square-root, arctangent, pi and
linear-algebra algorithms. Finite controls do not prove an unrestricted theory.

The [scoped execution receipt](../code/loss_incidence_angles_verification.json)
records commands, versions, exit codes, outputs, source digests and axiom reports.
The focused artifact rebuild and manifest checks are recorded separately from
mathematical verification. The scalar/metric algorithms do not establish an
identification of Regge deficit with comparable-triple K or arbitrary holonomy.

For WDP and finite QM, the result identifies two distinct requirements: an
operation must preserve protected answers, and its composed paths must satisfy
their declared algebra. Flat probability marginalization may still have a Bell
gluing obstruction. The supplied qubit dephasing control similarly assumes its
carrier. Neither consistency nor information loss alone forces a quantum carrier.

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/docs/quick_start.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/docs/quick_start.md`
- sha256: `d1e442d1aaf04f47a295f7204b99da771efd57a0ee72c9607e1bf7e1e52f6d31`
- words: 282

```markdown
# PO-001 Quick Start (v2.0)

Cover maps give local comparisons. They extend uniquely to a strict presheaf when every saturated-chain product agrees. Otherwise, declared comparable-pair maps have composition defect

$$K_{c,b,a}=r_{b,a}r_{c,b}-r_{c,a}.$$

The core identities are

$$\begin{aligned}
(d_1d_0s)_{c,b,a}&=K_{c,b,a}s(c),\\
(d_2K(s))_{d,c,b,a}&=K_{c,b,a}(r_{d,c}s(d))-K_{c,b,a}s(c),\\
\delta_2K&=0,\\
\delta_2\delta_1T&=K\circ T-T\circ K.
\end{aligned}$$

On the full section space, $K=0$ exactly when $d_1d_0=0$. The operator identity $\delta_2K=0$ does not make $\delta_2\delta_1$ vanish or define a generic $H^2$ quotient.

## Read and replay

From the package root:

``​`bash
python -m pip install -e .
python scripts/verify_package.py
``​`

The [notebook](../jupyter_notebooks/00_enter_po001.ipynb) contains asserted exact examples. The [manuscript](../covering_edge_descent.md), [ledger](../covering_edge_descent_claim_ledger.md), and [review](review_2026_10_02.md) explain their evidential limits. Lean sources are separate from the fresh Python replay.

## Check the inference before using it

| Tempting inference | Required correction |
|---|---|
| A spanning forest supplies a flat completion preserving all cover maps. | All saturated cover-chain products must agree; a diamond with products $1/4$ and $1/6$ refutes the inference. |
| $K=-A$ on every triple. | This specialization requires both inner legs to be covers; longer triples retain mixed terms. |
| $\delta_2K=0$ constructs a lax 2-presheaf. | Categories, typed compositor 2-cells, units, and coherence still need construction. |
| Bell marginal flatness proves noncontextuality. | A PR box has flat marginal maps and no nonnegative normalized global probability extension; its declared gluing distance is $2$. |
| A cost-two ledger charge is a measured curvature norm. | The charge is assigned by convention; an independent norm needs separate evidence. |
| A face-poset cocycle proves Regge geometry. | The fixtures supply no metric or deficit-angle identification. |

These are useful study questions: state the missing hypothesis, identify a counterexample, and explain exactly what the cited finite test establishes.

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/docs/review_2026_10_02.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/docs/review_2026_10_02.md`
- sha256: `d0d33034810ac11a3eb3ec101128de072596f85b44229bc0e49f40e72b9ddbf7`
- words: 855

```markdown
# PO-001 Review and Validation — 2026-10-02

Reviewed against repository main commit `adc3d57001a0491945fce1ccd203f696c57c389b`, package tree `1409264464a455bb1a9603f51c951830e5527097`. This correction retains the existing v2.0 version and the 27 stable claim IDs. It does not publish or update a Zenodo record.

## Reproduced baseline

The existing Python suite passed 93 tests. Checksum verification failed because `code/tests/conftest.py` was absent from `SHA256SUMS`. The README and quick start described v1.0; the canonical manuscript described v2.0. The Markdown companion lacked a later section. The PDF and TeX remained the June v0.2 draft. Eight cited Python test pointers and one solver-class name did not exist.

## Corrections and exact witnesses

| Finding | Resolution and evidence boundary |
|---|---|
| A flat background preserving all cover maps was asserted without path independence. | A contractive diamond has path products $1/4$ and $1/6$, so no such background exists. `decompose_normal_form` now invokes the existing Path A hypothesis check and refuses this input. |
| The normal form asserted $K=-A_{\mathrm{outer}}$ for all triples. | Expand all mixed terms. On a four-node chain the exact values $K=1/15$ and $-A_{\mathrm{outer}}=1/40$ disagree. The shorter cover-cover specialization is retained. |
| The operator cocycle was promoted to lax 2-presheaf coherence. | Retain the exact four-term operator comparison. Arbitrary rectangular $K$ does not type an endomorphism $I+K$ or construct compositor 2-cells. Full higher coherence remains open. |
| A degree-specific derivation identity was promoted to an all-degree curved algebra. | Retain the stated identity and require a separate graded product/all-degree construction for that promotion. |
| A charge assigned as $2m$ was described as an independently measured curvature lower bound. | Identify the declared convention and legacy field. A supplied measurement check does not derive its mathematical interpretation. |
| Rational face-poset fixtures were identified with Regge deficit angles. | Retain the finite operator cocycle. The fixtures need not be orthogonal and contain no metric edge lengths or dihedral angles. |
| Flat Bell marginal maps were equated with an LHV model. | A PR box has operator-flat marginals and positive global probability-gluing distance. Its stacked four-context $L_1$ distance is $2$, independently of $K=0$. |
| The enclosure for $2(\sqrt2-1)$ was called transcendental and cited a missing test. | It is an algebraic example. Exact endpoint squares certify the interval; a shifted endpoint is rejected. No arbitrary transcendental input algorithm is supplied. |
| Any orientation/order mutation was said to create a nonzero Bianchi residual. | Limit sensitivity to selected noncommuting fixtures. Identity or commuting loops can hide such mutations. Distinguish exact multiplicative closure from its generally nonzero additive residual. |
| Duplicate or undeclared restrictions could be silently accepted. | Refuse duplicate declarations, nonidentity self-maps, unknown self-pairs, and invalid empty/unknown chain queries, with regression controls. |

The Bell gluing distinction follows the global-probability-section formulation in [Abramsky and Brandenburger (2011)](https://arxiv.org/abs/1102.0264). The package's exact LP checks use rational empirical models; an irrational-input quantum LP is not replayed.

## Validation

The final `scripts/verify_package.py` run passed:

| Check | Result |
|---|---|
| Finite pytest suite | 109 passed (93 existing plus 16 new parametrized cases) |
| Claim registry | 27 IDs/titles agree across the manuscript appendix and both ledgers |
| Artifact association | Manuscript aliases match; release versions agree; TeX source digest matches canonical Markdown |
| Evidence and links | Explicit Python test pointers and local Markdown file links resolve |
| Notebook | Asserted ordinary Python cells pass in fresh isolated processes from both supported directories |
| Negative controls | Missing evidence function and stale TeX digest are rejected |
| Checksum inventory | 71 payload files match `SHA256SUMS`, including the previously omitted `conftest.py` |
| Installation | Editable package installation succeeds; generated package metadata is excluded from deposit checksums |
| Reader build | 13-page A4 PDF; no missing glyphs or overfull boxes; rendered pages inspected |
| Repeat build | TeX and PDF reproduce byte-for-byte in this environment |
| Historical artifacts | 17 Lean source/manifest/pin and execution-receipt files preserved byte-for-byte |

Environment: Python 3.12.14, pytest 8.3.5, PyYAML 6.0.3, NumPy 2.5.3, Pandoc 3.1.3, XeTeX from TeX Live 2023/Debian, and Poppler 26.05.0.

Canonical Markdown SHA-256: `289137a28a20709b5a237da4f382728bfdda01a333ecf11f2b58b3a423094683`. PDF SHA-256: `aad26c89e944dd439dfa757abe528d3fb9ccd6a320d42c1e0a6d9ba9df5d8451`.

Main advanced to `f421aea24666bfd77b9cb5dba7aff00988db0cbc` during review; the package tree remained unchanged, so the remote commit can use that parent without overwriting concurrent package edits.

Reader formats are built from canonical Markdown by `scripts/build_paper.py`, using the bundled preamble and wrapping filter. The generated TeX records the canonical source SHA-256. A digest associates artifacts with bytes; it is not mathematical evidence.

## Limits and preserved historical evidence

Lean and Lake were unavailable in this environment. No fresh Lean kernel replay, dependency download, or axiom audit was performed. Lean source files, toolchain/dependency pins, `lean4/manifest.json`, and `code/covering_edge_descent_execution_receipt.json` remain historical artifacts. The older manifest lists a selected theorem set, not the full v2.0 inventory. Source presence and finite Python examples do not justify blanket mechanization or axiom-whitelist claims.

The upgrade master plan and earlier change-log entries preserve historical proposals and release language; the current manuscript and ledgers supersede their stronger assertions. The reader build does not invoke `monograph_narrative_harmonizer.py`. Jupyter widgets, continuous physical models, generic cohomology, and nonlinear gauge rectification are outside this replay.

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/jupyter_notebooks/00_enter_po001.ipynb`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/jupyter_notebooks/00_enter_po001.ipynb`
- sha256: `6d76e3411811d67b344a391e01c198d23ae5737d4132eb3c5f6cf4977d3ef473`
- words: 1179

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "po001_intro",
   "metadata": {},
   "source": [
    "# PO-001 — Interactive Front Door\n",
    "\n",
    "**Title:** From Covering-Edge Descent Complexes to Functorial Presheaves and Coherence Defects  \n",
    "**Subtitle:** Strict Functorial Completion, Coboundary-Curvature Duality, and the Finite Obstruction Boundary  \n",
    "**Author:** Jeremy H. Carroll  \n",
    "**AuthorityEffect:** `None`  \n",
    "**Zenodo Record:** [10.5281/zenodo.23115851](https://doi.org/10.5281/zenodo.23115851)  \n",
    "\n",
    "Welcome to the interactive entry point for **PO-001**. This notebook walks through the key structural results:\n",
    "1. **Path A:** Strict completion of covering edges to a functorial Banach presheaf via path-independent saturated chains.\n",
    "2. **Path B:** The degree-2 curvature cochain $K_{c,b,a} = r_{b,a} \\circ r_{c,b} - r_{c,a}$ and the exact differential identity $d_1 d_0 = K$.\n",
    "3. **Degree-3 Boundary:** Evaluating $d_2 K$ across quadruple chains and verifying Theorem 3.4.\n",
    "4. **LGGR Quotient Boundary:** Demonstrating why local payload compatibility does not eliminate global curvature obstruction (Theorem 3.5).\n",
    "\n",
    "*Disclaimer:* All calculations use exact rational arithmetic. Instance checks illustrate mechanism and do not replace formal proofs."
   ]
  },
  {
   "cell_type": "markdown",
   "id": "po001_setup",
   "metadata": {},
   "source": [
    "## 0. Setup and Import from `code/`\n",
    "\n",
    "Start from the package root or the notebook directory. Each example asserts its expected result. The package verifier replays ordinary Python cells in fresh processes; it does not exercise Jupyter widgets or certify every manuscript claim.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 1,
   "id": "po001_code_setup",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "PO-001 computational engine loaded successfully.\n"
     ]
    }
   ],
   "source": [
    "import sys\n",
    "from pathlib import Path\n",
    "\n",
    "ROOT = next((candidate for candidate in (Path.cwd().resolve(), *Path.cwd().resolve().parents)\n",
    "             if (candidate / \"covering_edge_descent.md\").is_file()\n",
    "             and (candidate / \"code/restriction_system.py\").is_file()), None)\n",
    "if ROOT is None:\n",
    "    raise RuntimeError(\"Start this notebook from the PO-001 package or a directory inside it\")\n",
    "sys.path.insert(0, str(ROOT / \"code\"))\n",
    "\n",
    "from covering_edge_poset import FinitePoset, CoverEdge, ComparablePair\n",
    "from restriction_system import RestrictionMap, RestrictionSystem, build_path_a_completion, check_path_a_diamond_independence\n",
    "from cochain_complex import Section0Cochain, coboundary_d0, coboundary_d1\n",
    "from curvature_cochain import compute_curvature_operator, compute_all_curvature_operators, is_flat_system, verify_theorem_3_2_pointwise, evaluate_d2_boundary\n",
    "from payload_quotient import CurvaturePacket, PayloadPrimitiveDifference, certify_local_green_global_red\n",
    "from exactsym import Matrix\n",
    "\n",
    "print(\"PO-001 computational engine loaded successfully.\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "po001_path_a",
   "metadata": {},
   "source": [
    "## 1. Path A: Strict Algebraic Completion\n",
    "\n",
    "The two covering paths commute, so their common product supplies the strict completion. These exact matrix fixtures check the algebraic laws; no Banach norm or contractivity certificate is supplied.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 2,
   "id": "po001_code_path_a",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Diamond path-independent? True\n",
      "Defect matrix:\n",
      "Matrix([[0, 0], [0, 0]])\n",
      "Direct restriction 3 -> 0 completed:\n",
      "Matrix([[1, 3], [0, 1]])\n",
      "Is complete presheaf flat (K == 0)? True\n"
     ]
    }
   ],
   "source": [
    "poset = FinitePoset(\n",
    "    elements=[\"0\", \"1\", \"2\", \"3\"],\n",
    "    relations=[(\"0\", \"1\"), (\"1\", \"3\"), (\"0\", \"2\"), (\"2\", \"3\")],\n",
    ")\n",
    "dims = {\"0\": 2, \"1\": 2, \"2\": 2, \"3\": 2}\n",
    "\n",
    "# Covering restrictions commuting around diamond\n",
    "r_31 = RestrictionMap(\"3\", \"1\", Matrix([[1, 1], [0, 1]]))\n",
    "r_10 = RestrictionMap(\"1\", \"0\", Matrix([[1, 2], [0, 1]]))\n",
    "r_32 = RestrictionMap(\"3\", \"2\", Matrix([[1, 2], [0, 1]]))\n",
    "r_20 = RestrictionMap(\"2\", \"0\", Matrix([[1, 1], [0, 1]]))\n",
    "\n",
    "cov_sys = RestrictionSystem(poset, dims, [r_31, r_10, r_32, r_20])\n",
    "is_indep, defect = check_path_a_diamond_independence(poset, cov_sys, \"0\", \"1\", \"2\", \"3\")\n",
    "\n",
    "print(f\"Diamond path-independent? {is_indep}\")\n",
    "print(f\"Defect matrix:\\n{defect}\")\n",
    "\n",
    "# Complete to full presheaf\n",
    "presheaf = build_path_a_completion(poset, dims, [r_31, r_10, r_32, r_20])\n",
    "print(f\"Direct restriction 3 -> 0 completed:\\n{presheaf.get_restriction('0', '3').matrix}\")\n",
    "print(f\"Is complete presheaf flat (K == 0)? {is_flat_system(presheaf)}\")\n",
    "assert is_indep\n",
    "assert defect == Matrix.zeros(2, 2)\n",
    "assert presheaf.get_restriction(\"0\", \"3\").matrix == Matrix([[1, 3], [0, 1]])\n",
    "assert is_flat_system(presheaf)\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "po001_path_b",
   "metadata": {},
   "source": [
    "## 2. Path B: Theorem 3.2 Verification ($d_1 d_0 = K$)\n",
    "\n",
    "When comparable pairs are declared directly and do not commute, $K_{c,b,a} = r_{b,a} \\circ r_{c,b} - r_{c,a} \\ne 0$.\n",
    "Theorem 3.2 establishes that applying $d_1 d_0$ to an arbitrary section $s$ exactly yields $K_{c,b,a}(s(c))$."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 3,
   "id": "po001_code_path_b",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Theorem 3.2 holds (d1(d0 s) == K(s(c)))? True\n",
      "d1(d0 s) value:\n",
      "Matrix([[3], [4]])\n",
      "K(s(c)) value:\n",
      "Matrix([[3], [4]])\n"
     ]
    }
   ],
   "source": [
    "# Linear chain 0 < 1 < 2\n",
    "poset_chain = FinitePoset(elements=[\"0\", \"1\", \"2\"], relations=[(\"0\", \"1\"), (\"1\", \"2\")])\n",
    "dims_chain = {\"0\": 2, \"1\": 2, \"2\": 2}\n",
    "\n",
    "r_21 = RestrictionMap(\"2\", \"1\", Matrix([[1, 2], [3, 4]]))\n",
    "r_10 = RestrictionMap(\"1\", \"0\", Matrix([[2, 0], [1, -1]]))\n",
    "defect_mat = Matrix([[1, -1], [2, 0]])\n",
    "r_20 = RestrictionMap(\"2\", \"0\", r_10.matrix * r_21.matrix - defect_mat)\n",
    "\n",
    "sys_curv = RestrictionSystem(poset_chain, dims_chain, [r_21, r_10, r_20])\n",
    "\n",
    "s = Section0Cochain(poset_chain, {\n",
    "    \"0\": Matrix([[5], [7]]),\n",
    "    \"1\": Matrix([[-3], [4]]),\n",
    "    \"2\": Matrix([[2], [-1]]),\n",
    "})\n",
    "\n",
    "matches, d1_d0_val, k_val = verify_theorem_3_2_pointwise(sys_curv, s, \"0\", \"1\", \"2\")\n",
    "print(f\"Theorem 3.2 holds (d1(d0 s) == K(s(c)))? {matches}\")\n",
    "print(f\"d1(d0 s) value:\\n{d1_d0_val}\")\n",
    "print(f\"K(s(c)) value:\\n{k_val}\")\n",
    "assert matches\n",
    "assert d1_d0_val == k_val == Matrix([[3], [4]])\n",
    "assert not is_flat_system(sys_curv)\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "po001_d2",
   "metadata": {},
   "source": [
    "## 3. Theorem 3.4: Degree-3 Curvature Boundary ($d_2 K$)\n",
    "\n",
    "On a 4-element chain $0 < 1 < 2 < 3$, Theorem 3.4 establishes:\n",
    "$$d_2 K(s) = K_{c,b,a}(r_{d,c} s(d)) - K_{c,b,a}(s(c)).$$\n",
    "We evaluate both expressions and verify their exact algebraic equality."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 4,
   "id": "po001_code_d2",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Theorem 3.4 holds (d2 K == lower curvature difference)? True\n",
      "d2 K result:\n",
      "Matrix([[0], [0]])\n",
      "Lower difference:\n",
      "Matrix([[0], [0]])\n"
     ]
    }
   ],
   "source": [
    "poset_4 = FinitePoset(elements=[\"0\", \"1\", \"2\", \"3\"], relations=[(\"0\", \"1\"), (\"1\", \"2\"), (\"2\", \"3\")])\n",
    "dims_4 = {\"0\": 2, \"1\": 2, \"2\": 2, \"3\": 2}\n",
    "\n",
    "r_32 = RestrictionMap(\"3\", \"2\", Matrix([[2, 1], [0, 1]]))\n",
    "r_21 = RestrictionMap(\"2\", \"1\", Matrix([[1, 0], [1, 1]]))\n",
    "r_10 = RestrictionMap(\"1\", \"0\", Matrix([[3, 1], [2, 1]]))\n",
    "r_31 = RestrictionMap(\"3\", \"1\", Matrix([[5, 2], [1, 3]]))\n",
    "r_30 = RestrictionMap(\"3\", \"0\", Matrix([[10, 4], [3, 2]]))\n",
    "r_20 = RestrictionMap(\"2\", \"0\", Matrix([[4, 1], [3, 1]]))\n",
    "\n",
    "sys_4 = RestrictionSystem(poset_4, dims_4, [r_32, r_21, r_10, r_31, r_30, r_20])\n",
    "\n",
    "s_3 = Matrix([[3], [-2]])\n",
    "s_2 = Matrix([[1], [4]])\n",
    "\n",
    "d2_val, lower_diff = evaluate_d2_boundary(sys_4, \"0\", \"1\", \"2\", \"3\", s_3, s_2)\n",
    "print(f\"Theorem 3.4 holds (d2 K == lower curvature difference)? {d2_val == lower_diff}\")\n",
    "print(f\"d2 K result:\\n{d2_val}\")\n",
    "print(f\"Lower difference:\\n{lower_diff}\")\n",
    "assert d2_val == lower_diff\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "po001_lggr",
   "metadata": {},
   "source": [
    "## 4. Theorem 3.5: Primitive Difference / LGGR Boundary\n",
    "\n",
    "We test the Local Green, Global Red quotient boundary. A verifier identifying packets solely by local payload cannot observe differences in global curvature."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 5,
   "id": "po001_code_lggr",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Packets payload-equivalent? True\n",
      "Local payload factors through quotient (Green)? True\n",
      "Global curvature factors through quotient (Red)? False\n",
      "LGGR boundary certified? True\n"
     ]
    }
   ],
   "source": [
    "payload = Matrix([[42], [7]])\n",
    "curv_k = Matrix([[0]])\n",
    "curv_l = Matrix([[99]])\n",
    "\n",
    "cert = certify_local_green_global_red(payload, curv_k, curv_l)\n",
    "print(f\"Packets payload-equivalent? {cert['payload_equivalent']}\")\n",
    "print(f\"Local payload factors through quotient (Green)? {cert['local_payload_factors']}\")\n",
    "print(f\"Global curvature factors through quotient (Red)? {cert['global_curvature_factors']}\")\n",
    "print(f\"LGGR boundary certified? {cert['lggr_boundary_confirmed']}\")\n",
    "assert cert[\"payload_equivalent\"]\n",
    "assert cert[\"local_payload_factors\"]\n",
    "assert not cert[\"global_curvature_factors\"]\n",
    "assert cert[\"lggr_boundary_confirmed\"]\n"
   ]
  }
 ],
 "metadata": {
  "language_info": {
   "name": "python"
  },
  "po001_review": {
   "version": "v2.0",
   "date": "2026-10-02",
   "replay_scope": "ordinary Python cells with assertions; package and notebook directories"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/axiom_report.txt`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/axiom_report.txt`
- sha256: `cee5e1cb974e0882a3ebf5badefec03e1fe12a53fee3f427e1e64f18b0293d31`
- words: 236

```text
From Covering-Edge Descent Complexes to Functorial Presheaves and Coherence Defects (PO-001) — theorem-level Lean axiom report
Date: 2026-10-02
Toolchain: Lean (version 4.34.0, commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b, Release)
Lake Version: Lake version 5.0.0-src+293d5d0 (Lean version 4.34.0)
Build command: lake build Paper001a
Mathlib Pinned Revision: de5ce8a9a66a4aa68a9bdbb35b63a06d34d9ca11
Status: 100% verified clean (exit code: 0)
Sorries: 0
Admits: 0
Custom Axioms: 0
Allowed dependencies: Classical.choice, Quot.sound, propext

'Paper001a.strict_completion_from_covering_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.strict_completion_unique_from_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.diamond_path_independence_of_common_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.StrictCompletion.chain_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.StrictCompletion.diamond_from_chain_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.TripleRestriction.d1_d0_eq_curvature' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.TripleRestriction.flat_iff_chainComposable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.TripleRestriction.d1_d0_zero_iff_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.TripleRestriction.nonzero_curvature_not_chainComposable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.scalar_diamond_curvature' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.QuadRestriction.d2_curvature_eq_lower_curvature_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.QuadRestriction.d2_curvature_zero_of_lower_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.QuadRestriction.d2_curvature_zero_of_edge_compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.payload_relation_ignores_curvature' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.payload_classifier_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.curvature_classifier_not_invariant_when_curvature_differs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.curvature_not_factor_through_payload_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.payload_green_curvature_red' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.curvature_factors_when_preserved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.QuadRestrictionOp.delta2_operator_curvature_identically_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.QuadRestrictionOp.curvature_is_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.QuadRestrictionOp.curvature_coboundary_related_zero_iff_isCoboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.QuadRestrictionOp.delta2_delta1_eq_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.QuadRestrictionOp.delta2_delta1_zero_of_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper001a.QuadRestrictionOp.residual_identically_zero' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/lake-manifest.json`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/lake-manifest.json`
- sha256: `447198a8e61f7ba2c982666cce23aeb0faab3e17fa5d19717f621bc65cf2eda3`
- words: 213

```json
{
  "version": "1.2.0",
  "packagesDir": ".lake/packages",
  "packages": [
    {
      "url": "https://github.com/leanprover-community/plausible",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "dfa4f38190d07c37e315953e08b90fe2d95b3c24",
      "name": "plausible",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/LeanSearchClient",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "d6b4c7be5be75ec4917c873ac50c756dc1436372",
      "name": "LeanSearchClient",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/import-graph",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93",
      "name": "importGraph",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/ProofWidgets4",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "df72b022e558978a1c50264cfc4d7fec86fa8e04",
      "name": "proofwidgets",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.lean"
    },
    {
      "url": "https://github.com/leanprover-community/aesop",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "4a174c490d8707121c4a9290800489f105d85e07",
      "name": "aesop",
      "manifestFile": "lake-manifest.json",
      "inputRev": "master",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/quote4",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "dce0ad79c486cb1fb504af04f953c3466b0c6db8",
      "name": "Qq",
      "manifestFile": "lake-manifest.json",
      "inputRev": "master",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/batteries",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "66e469188fe07963e5cf666c7d4433f45b8131c5",
      "name": "batteries",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover/lean4-cli",
      "type": "git",
      "subDir": null,
      "scope": "leanprover",
      "rev": "c24fe6078c630e89b489bffe59b3e20ac30d12c8",
      "name": "Cli",
      "manifestFile": "lake-manifest.json",
      "inputRev": "v4.35.0",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/mathlib4",
      "type": "git",
      "subDir": null,
      "scope": "",
      "rev": "56a005855ea17e0b0958f73ec801ae140b0a1679",
      "name": "mathlib",
      "manifestFile": "lake-manifest.json",
      "inputRev": "56a005855ea17e0b0958f73ec801ae140b0a1679",
      "inherited": false,
      "configFile": "lakefile.lean"
    }
  ],
  "name": "po001",
  "lakeDir": ".lake",
  "fixedToolchain": true
}

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/manifest.json`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/manifest.json`
- sha256: `f6f89212cf0d00f0b49779e0da1a736f790c55288dfc761049bc0899b87eb398`
- words: 228

```json
{
  "date": "2026-09-27",
  "authority_effect": "None",
  "estate_only_files": {},
  "file_count": 10,
  "file_status": {
    "AxiomAudit.lean": "package_context_only (prints theorem axiom dependencies for inspection; no allowlist enforcement)",
    "CohomologyClass.lean": "green_standalone (unconditional operator cocycle delta_2 K = 0; declared coboundary-image relation only; zero sorry)",
    "Core.lean": "package_context_only (import hub)",
    "CurvatureCochain.lean": "green_standalone (Path B curvature d1 d0 = K; zero sorry)",
    "CurvedDerivation.lean": "green_standalone (Theorem 4.1 curved operator derivation identity delta_2(delta_1(T)) = [K, T]; zero sorry)",
    "PrimitiveDifference.lean": "green_standalone (zero sorry)",
    "PrimitiveDifferenceLggr.lean": "package_context_only (PrimitiveDifference / LGGR quotient; zero sorry)",
    "StrictCompletion.lean": "green_standalone (Path A strict completion; zero sorry)",
    "lakefile.lean": "build_configuration (pins Mathlib revision and proof roots)",
    "lean-toolchain": "build_configuration (pins Lean toolchain)"
  },
  "files_by_paper_key": {
    "po001": [
      "AxiomAudit.lean",
      "CohomologyClass.lean",
      "Core.lean",
      "CurvatureCochain.lean",
      "CurvedDerivation.lean",
      "PrimitiveDifference.lean",
      "PrimitiveDifferenceLggr.lean",
      "StrictCompletion.lean",
      "lakefile.lean",
      "lean-toolchain"
    ]
  },
  "lean_home": "lean4",
  "note": "PO-001 formal proof package mechanizes Path A strict completion, Path B coboundary curvature d1 d0 = K, flat locus equivalence, the unconditional operator cocycle delta_2 K = 0, a declared coboundary-image relation, and the PrimitiveDifference / LGGR quotient boundary. Generic H^2 promotion remains open because delta_2 delta_1 need not vanish on non-flat systems.",
  "paper": "covering_edge_descent_to_functorial_presheaves",
  "programme": "projection_obstruction",
  "published_root": "atlas/papers/projection_obstruction/covering_edge_descent_to_functorial_presheaves",
  "status_legend": {
    "broken": "does not compile as written in any current context",
    "green_standalone": "lake env lean exits 0 on the file alone; axioms within {propext, Classical.choice, Quot.sound}; no sorry/admit",
    "package_context_only": "imports sibling modules by name; compiles within package context"
  },
  "verification_command": "cd lean4 && lake update && lake build"
}

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/README.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/README.md`
- sha256: `5be08eaa191329eb552cab9dc9e29464c021e5a50192128e91ce14dfd28b4756`
- words: 736

```markdown
<!-- markdownlint-disable MD013 -->

# Lean 4 Proof Kernels — Paper PO-001

This directory contains Lean sources for selected algebraic kernels of Paper PO-001 (*From Covering-Edge Descent Complexes to Functorial Presheaves and Coherence Defects*). Source presence is distinct from a fresh successful kernel build. The 2026-10-02 review did not have Lean/Lake available and did not replay these sources.

Reproduce the focused current replay from this directory with `lake env lean ConcreteIncidence.lean`,
`lake env lean FlatLossAndCurvature.lean` and `lake env lean AllDegreeCurvature.lean`.
For the new roots, first compile the local dependency with
`mkdir -p .lake/build/lib/lean` and
`lake env lean -o .lake/build/lib/lean/ConcreteIncidence.olean ConcreteIncidence.lean`,
then run `lake env lean HeterogeneousIncidence.lean` and
`lake env lean TransportIdentities.lean`.
Use `lake build` only when intentionally auditing every older declared root. The toolchain and Mathlib revision are pinned by the adjacent
project files.

## Architecture & Module Inventory

- `PrimitiveDifference.lean`: Foundational quotient difference kernel `OmegaCore.PrimitiveDifference`.
- `StrictCompletion.lean`: Path A finite algebraic completion of covering edges to functorial presheaf.
- `CurvatureCochain.lean`: Path B coboundary-curvature theorem $d_1 d_0 = K$, flat locus equivalence, and degree-3 boundary formula $d_2 K$.
- `PrimitiveDifferenceLggr.lean`: Primitive difference quotient boundary and Local Green, Global Red (LGGR) certification.
- `CohomologyClass.lean`: Unconditional operator cocycle condition $\delta_2 K \equiv 0$ and a declared coboundary-image relation. It does not construct a generic $H^2$ quotient.
- `CurvedDerivation.lean`: The stated operator derivation identity over its declared carriers.
- `AllDegreeCurvature.lean`: Universal parity-algebra kernel: all-degree covariant Leibniz, curvature square, Bianchi and invertible-endpoint zero preservation. The poset differential laws are explicit assumptions. The supplementary October 14 replay and exact dependencies are recorded in [the derivation review](../docs/derivations_2026_10_14.md); the pinned package has not been replayed.
- `CurvedDerivationStandalone.lean`, `CODAWitnessStandalone.lean`, `PrimeTriadRouterStandalone.lean`, `ReggeBianchiStandalone.lean`, `SheafContextualityStandalone.lean`: Additional standalone finite kernels. Their assumptions and statements must be inspected individually; their names do not prove the broader geometric or contextuality interpretations corrected in the current manuscript.
- `Core.lean`: Unified import hub aggregating all PO-001 proof modules.
- `AxiomAudit.lean`: `#print axioms` report for inspection; it does not enforce an allowlist. The source tree contains no `sorry`/`admit`.
- `Census.lean`, `DualWitnessStandalone.lean`: Additional source records; this supplement does not replay or extend their proof scope.
- `lakefile.lean`, `lean-toolchain`: Reproducible project and dependency pins.

## Axiom Audit Summary

The historical September 27 manifest records a selected, older theorem list and its reported dependencies. It is not a complete inventory or a fresh v2.0 build receipt. The September source inventory had 16 theorem/module sources; the current tree has 20 plus `lakefile.lean`. Receipts record each successive selected replay and its exact source/dependency digests.

`AxiomAudit.lean` prints dependencies; it does not enforce an allowlist. The historical status legend also allows `Classical.choice`. A source scan for `sorry`/`admit` is weaker evidence than a successful kernel replay and a declaration-specific dependency inspection. No blanket axiom whitelist or full-manuscript mechanization claim is made by the current review. The manifest and proof sources are preserved as historical artifacts. None of this constructs a generic cohomology quotient.

## Current concrete replay

The new [derivation review](../docs/loss_incidence_angles_2026_10_14.md) and
[source-bound receipt](../code/loss_incidence_angles_verification.json) supersede
the earlier reproduction limits for the three explicitly replayed roots.
`ConcreteIncidence.lean` constructs intrinsic strict-poset operations over a
common noncommutative ring and proves nilpotence, graded Leibniz and the
curvature square from definitions. Degree zero has a separate endpoint-action
proof. `FlatLossAndCurvature.lean` proves the exact positive normalized flat-loss
example. These add two modules to the older 16-module source inventory.

Current stable Lean 4.34.0 and Mathlib 5ed2965 are deliberate new pins, with all
nine dependency revisions locked in lake-manifest.json. The former rc1/de5ce8
pair and its historical manifest remain historical, unreplayed evidence.
The main word algebra uses propext and Quot.sound; intrinsic poset operations
and the rational matrix controls also use Classical.choice. No sorryAx occurs
in the current accepted declaration outputs. That receipt predates the heterogeneous endpoint-Hom block embedding.
The new five-derivation receipt below updates its scope; graded Jacobi and
every older root remain outside the current replay.

## Heterogeneous and transport replay

`HeterogeneousIncidence.lean` defines the actual varying endpoint-Hom cochains,
coordinate corner injection/extraction, strict-poset zero extension and
restriction, and intrinsic deletion/covariant squares through a faithful map.
Its declaration dependencies are propext, Classical.choice and Quot.sound.
`TransportIdentities.lean` defines comparison labels and finite recursive
path products, proving mixed horizontal composition, interchange, unit and
compositor identities, split descent uniqueness and arbitrary finite
telescoping. Its printed dependencies use propext. No sorryAx is accepted.
These algebraic kernels do not formalize RREF minimality, norm estimates, the
full typed 2-category or metric/transcendental geometry. Graded Jacobi is
written and natively tested, with no new Lean proof claimed.
See [the current supplement](../docs/five_connected_derivations_2026_10_14.md).

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/scripts/obstruction-preamble.tex`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/scripts/obstruction-preamble.tex`
- sha256: `89ff62d1379012e3912935909fb35e55bf9b7d0ed5503e3d25227779e51b7a1a`
- words: 382

```tex
% House preamble for the projection-obstruction paper line.
%
%  Typesetting is not evidence for any claim.
%
% Reviewed 2026-10-02. The `paper-build` skill names a shared
% obstruction-paper-kit preamble; no such file exists in this tree, so this
% deposit carries its own and the archive is self-contained.
%
% xelatex, not pdflatex: the manuscript uses twelve non-ASCII characters
% (section sign, en and em dash, superscript one and two, script ell, capital
% Pi, omega, subscript one, less-or-equal, greater-or-equal, nu) that pdflatex
% cannot set without per-character declarations.

\usepackage{etoolbox}
\usepackage{fontspec}
\usepackage{unicode-math}
\setmainfont{Latin Modern Roman}
% Latin Modern Mono, not DejaVu or Consolas: it ships with every
% TeX distribution, so the archive builds on a machine that has
% only TeX Live or MiKTeX and no extra fonts installed.
\setmonofont{Latin Modern Mono}[Scale=0.85]
\setmathfont{Latin Modern Math}

\usepackage{amsmath,amssymb,amsthm}
\providecommand{\llbracket}{\lBrack}
\providecommand{\rrbracket}{\rBrack}
\usepackage[margin=1in]{geometry}
\usepackage{longtable,booktabs,array}
\usepackage{microtype}
\usepackage{enumitem}
\setlist{nosep,leftmargin=1.4em}

\usepackage[dvipsnames]{xcolor}
\usepackage[colorlinks=true,linkcolor=RoyalBlue,urlcolor=RoyalBlue,
            citecolor=RoyalBlue,breaklinks=true]{hyperref}
% fvextra, not plain fancyvrb: `breaklines` is an fvextra option, and
% fancyvrb alone answers "Package keyval Error: breaklines undefined".
% pandoc defines the Highlighting environment itself, so this preamble sets
% the options globally rather than redefining the environment and racing it.
\usepackage{fvextra}
\usepackage{framed}
\fvset{breaklines=true,breakanywhere=true,fontsize=\small}

% The manuscript tables contain long claim and evidence identifiers. Small type and a
% relaxed tolerance keep them inside the text block instead of overflowing.
\AtBeginEnvironment{longtable}{\small}
\setlength{\tabcolsep}{4pt}
\renewcommand{\arraystretch}{1.15}

% Pandoc emits \tightlist; define it so the run does not fail when the
% template that normally supplies it is not used.
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}

% Blockquotes carry the paper's refusal boxes and vocabulary notes, so they
% need to read as set-apart rather than merely indented.
\definecolor{quoterule}{gray}{0.75}
\renewenvironment{quote}
  {\begin{leftbar}\small}
  {\end{leftbar}}

% Long file and declaration names are the paper's main source of overfull
% boxes: `po000_l003_double_commutator_estimates.lean` and friends are set in
% typewriter, which by default neither hyphenates nor breaks, so a name wider
% than the remaining line runs into the margin. [htt] lets typewriter text
% hyphenate; the underscore and the other separators below give TeX explicit
% break points inside an identifier, which is what a reader would break at
% anyway.
\usepackage[htt]{hyphenat}
\usepackage{xurl}
\emergencystretch=3em
\sloppy

\usepackage{etoolbox}
\usepackage{titlesec}
\titleformat{\section}{\normalfont\Large\bfseries}{\thesection}{0.6em}{}
\titleformat{\subsection}{\normalfont\large\bfseries}{\thesubsection}{0.6em}{}

\setcounter{secnumdepth}{0}   % the manuscript numbers its own sections
\setcounter{tocdepth}{2}

\usepackage{fancyhdr}
\pagestyle{fancy}
\fancyhf{}
\setlength{\headheight}{14pt}
\fancyhead[L]{\footnotesize PO-001: Covering-Edge Descent}
\fancyhead[R]{\footnotesize PO-001 \textbullet\ v2.0 \textbullet\ 2026-10-02}
\fancyfoot[C]{\thepage}
\renewcommand{\headrulewidth}{0.4pt}

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/scripts/wrap_code.lua`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/scripts/wrap_code.lua`
- sha256: `e3b7d7a2f3b81c477e21b1b7cc086494a3f47932fe0cbaa2f2ccdc55abbc93cd`
- words: 31

```text
-- Long evidence identifiers must remain readable inside manuscript tables.
function Code(element)
  if FORMAT:match('latex') and #element.text > 24
     and element.text:match('^[A-Za-z0-9_./: %-]+$') then
    return pandoc.RawInline('latex', '\\nolinkurl{' .. element.text .. '}')
  end
end

```
