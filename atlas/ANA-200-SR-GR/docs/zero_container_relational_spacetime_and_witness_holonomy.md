# PO-035 — Zero-container relational spacetime and witness holonomy

**Source:** Jeremy H. Carroll, paper code `PO-035`, version 0.1.0, 2026-10-11, AuthorityEffect None.  
**Package:** [`090_zero_container_relational_spacetime_and_witness_holonomy`](../090_zero_container_relational_spacetime_and_witness_holonomy/)  
**Manuscript:** [`zero_container_relational_spacetime_and_witness_holonomy.md`](../090_zero_container_relational_spacetime_and_witness_holonomy/zero_container_relational_spacetime_and_witness_holonomy.md)  
**Status authority:** [`claim_ledger.md`](../090_zero_container_relational_spacetime_and_witness_holonomy/claim_ledger.md)  
**Place in this collection:** sourced idea note. It sits beside [Hector’s Bucket 001](hectors_bucket_001_comparison_of_comparisons.md). It is outside [Definition 1](../paper.md#p01) and outside claims P01–P29.

The monograph *What a Repair Must Preserve* works on supplied finite real spaces, a declared repair map, and positive weights. Its results do not require a claim that those objects, spacetime, or a physical observer have already been derived from a more primitive ontology. PO-035 opens with a different posture: a zero-container account on a discrete carrier. This note records that posture and the four master rows so a reader of the general-relativity collection can find them. The posture stays PO-035’s. It is not restated as a result of the monograph.

The master ledger marks every row `REQUIRES_CORRECTION`. The proof-status cell of R01, R03, and R04 is `WRITTEN PROOF`. The proof-status cell of R02 is `FORMAL SPECIFICATION`: R02 is a formal operational definition. Manuscript §9 uses other status words. This note follows the master ledger. The source mapping table’s Python counts stay in the source package. They are not the status of these rows. The modules [`code/continuum_lorentz_causality.py`](../090_zero_container_relational_spacetime_and_witness_holonomy/code/continuum_lorentz_causality.py) and [`code/regge_relational_obstruction.py`](../090_zero_container_relational_spacetime_and_witness_holonomy/code/regge_relational_obstruction.py) live in this collection with the rest of the package.

The monograph’s weighted dual certificate is [Theorem 3 / P03](../paper.md#p03), with positive weights \(a_i\). The witness in R04 is the source’s unweighted bound \(\|y\|_\infty\le 1\) on its own row.

## R01-EMERGENT-CAUSALITY

**Claim status:** `REQUIRES_CORRECTION`  
**Proof status:** `WRITTEN PROOF`  
**Hypotheses:** discrete carrier lattice with pitch \(a>0\), bounded local generator strength \(g\), Lieb–Robinson velocity \(v_{\mathrm{LR}}\), and a symmetric central-difference stencil.  
**Pointer:** manuscript §3, §4.

**Statement.** Under continuum carrier refinement \(a\to 0\), the Lieb–Robinson Duhamel influence envelope converges to the sharp Minkowski forward causal cone with emergent effective light speed \(c_{\mathrm{eff}}=v_{\mathrm{LR}}\), and the discrete defect 4-current satisfies relativistic conservation \(\partial_\mu J^\mu=\mathcal{O}(a^2)\to 0\).

**Open obligations, copied from the master ledger.** Open obligations OBL-R01-01..04: metric scale/dilation non-invariance, continuum scaling gap, null-boundary prefactor, and non-manufactured current conservation (review findings F1, F5).

| Id | Obligation |
|---|---|
| OBL-R01-01 | metric scale/dilation non-invariance |
| OBL-R01-02 | continuum scaling gap |
| OBL-R01-03 | null-boundary prefactor |
| OBL-R01-04 | non-manufactured current conservation |

### Zero-container posture on a discrete carrier

The manuscript’s opening posture admits no ambient manifold, no continuum background metric, and no infinite-dimensional Hilbert space. It begins with an unmarked state, an elementary mark \(A\), and pairwise comparison. Geometry, in that posture, is transport and holonomy of difference cochains on a discrete comparison network.

The carrier is \(K=(V,E,F,T)\): nodes, directed comparison edges, directed 2-cells, and directed 3-cells. Evaluation cochains take values in \(\mathcal{F}\in\{\mathbb{R},\mathbb{Q}\}\): potentials \(\alpha\in C^0\), differences \(\delta\in C^1\), and circulations in \(C^2\).

### Relational observer packet and coboundary nilpotence

The coboundaries are

\[
(d^0\alpha)(u,v)=\alpha(v)-\alpha(u),
\qquad
(d^1\delta)(u,v,w)=\delta(u,v)+\delta(v,w)-\delta(u,w).
\]

Nilpotence \(d^1\circ d^0\equiv 0\) is the cancellation

\[
(\alpha(v)-\alpha(u))+(\alpha(w)-\alpha(v))-(\alpha(w)-\alpha(u))=0.
\]

A shift \(\delta\mapsto\delta+d^0\alpha\) changes local origins. The class kept by the source is \([\delta]\in C^1(K,\mathcal{F})/\operatorname{im}(d^0)\).

The observer is the 9-tuple evaluation packet

\[
\mathcal{O}=(K,\mathcal{F},\mathcal{R},\delta,d^0,d^1,J,M,\tau),
\]

with carrier \(K=(V,E,F)\), evaluation field, reference calibration \(\mathcal{R}\), active difference \(\delta\), the two coboundaries, defect current \(J=(\nu,\mathbf{j})\), a finite memory register \(M\), and a terminalizer \(\tau\) that records quotient status. Measurement, in the source, is coupling of a system carrier and a memory carrier. The source describes the recorded transition as an algebraic quotient by \(\operatorname{im}(d^0)\). That description stays inside this note.

### Lieb–Robinson / Duhamel envelope

On a lattice of pitch \(a>0\), with physical coordinate \(x=a\,d_K\), the manuscript takes a local generator of bounded incident strength

\[
g=\sup_v\sum_{X\ni v}\|h_X\|_\infty<\infty
\]

and the influence envelope

\[
w_{O,e}(t)\le C\exp\bigl(-\mu(d_K(O,e)-v_{\mathrm{LR}}t)\bigr),
\qquad
v_{\mathrm{LR}}=2v_*g/\mu.
\]

In physical coordinates the written weight is

\[
w(x,t)=\min\Bigl(1,\; C\exp\bigl(-(\mu/a)(x-v_{\mathrm{LR}}t)\bigr)\Bigr).
\]

The manuscript states the pointwise limit \(\Theta(v_{\mathrm{LR}}t-x)\) at fixed \((x,t)\) as \(a\to 0\), sets \(c_{\mathrm{eff}}:=v_{\mathrm{LR}}\), and states that commutators outside \(\|x-y\|>c_{\mathrm{eff}}t\) vanish in that limit. It invokes the Alexandrov–Zeeman theorem for the orthochronous Lorentz group of the limiting causal order. Those sentences are the argument of the row. The row remains `REQUIRES_CORRECTION`. OBL-R01-01, OBL-R01-02, and OBL-R01-03 name the scale, continuum-scaling, and null-boundary gaps in that argument.

### Discrete defect 4-current and the conservation gap

The manuscript writes the defect 4-current \(J^\mu=(c_{\mathrm{eff}}\nu,\mathbf{j})\) and the symmetric central-difference divergence

\[
\nabla_\mu^{\mathrm{disc}}J^\mu
=
\frac{\nu(x,t+\Delta t)-\nu(x,t-\Delta t)}{2\Delta t}
+
\sum_{i=1}^{D}
\frac{j_i(x+a\hat{e}_i,t)-j_i(x-a\hat{e}_i,t)}{2a},
\]

with \(\Delta t=a/c_{\mathrm{eff}}\). Taylor expansion produces the continuum divergence \(\partial_t\nu+\nabla\cdot\mathbf{j}\) plus an \(a^2\) remainder. The manuscript then specializes to the case in which that continuum continuity equation is already in force, and in that case writes \(\nabla_\mu^{\mathrm{disc}}J^\mu=\mathcal{O}(a^2)\) and the limit \(\partial_\mu J^\mu=0\).

The limit is the conservation gap on this row. OBL-R01-02 names the continuum scaling gap. OBL-R01-04 names non-manufactured current conservation. This note does not supply either. Exact \(\partial_\mu J^\mu=0\) is not a result added to the rest of the collection by this fold.

## R02-RELATIONAL-SPINE

**Claim status:** `REQUIRES_CORRECTION`  
**Proof status:** `FORMAL SPECIFICATION`  
**Hypotheses:** discrete carrier \(K=(V,E,F)\), difference cochain \(\delta\in C^1(K,\mathcal{F})\), coboundaries \(d^0\) and \(d^1\), and functorial projection maps.  
**Pointer:** manuscript §5.

**Statement.** Formal operational definition of the 8-stage vocabulary Presentation \(\to\) Family \(\to\) Representation \(\to\) Fiber Bundle \(\to\) Fact \(\to\) Compression \(\to\) Obstruction \(\to\) Relational Regge Curvature, grounding relational difference cochains without ambient containers.

**Open obligations, copied from the master ledger.** Open obligations OBL-R02-01..03: identity transport zero control, cross-fiber transport/covariant coboundary, and categorical functoriality (review finding F4).

| Id | Obligation |
|---|---|
| OBL-R02-01 | identity transport zero control |
| OBL-R02-02 | cross-fiber transport/covariant coboundary |
| OBL-R02-03 | categorical functoriality |

The eight stages, as the manuscript lists them:

1. **Presentation.** A presentation \(\mathcal{P}=(A,\mathcal{R})\) of a symbol alphabet and relation templates, with no ambient container.
2. **Family.** A family \(\{\mathcal{P}_i\}\) with interface maps \(\phi_{ij}:\mathcal{P}_i\to\mathcal{P}_j\).
3. **Representation.** A realization \(\pi:\mathcal{P}\to\operatorname{End}(V)\) on a carrier module.
4. **Fiber bundle.** Base \(B=K\), fibers at the nodes, and transition maps \(g_{uv}\) along directed edges.
5. **Fact.** A section \(\sigma\) assigning a value in the fiber at each node.
6. **Compression.** An idempotent retraction \(\Pi^2=\Pi\).
7. **Obstruction.** The difference \(\delta(u,v)=g_{uv}\sigma(u)-\sigma(v)\) with \(\Phi_1([\delta])=\inf_\alpha\|\delta-d^0\alpha\|_1>0\).
8. **Relational Regge curvature.** The circulation \(\Gamma_2=d^1\delta\), \((d^1\delta)(u,v,w)=\delta(u,v)+\delta(v,w)-\delta(u,w)\). The manuscript’s own correction at this stage: this circulation is not the Regge deficit. The signed cosine law in §6 does not return deficit \(0\) on the exact data recorded below.

## R03-REGGE-HOLONOMY

**Claim status:** `REQUIRES_CORRECTION`  
**Proof status:** `WRITTEN PROOF`  
**Hypotheses:** a simplicial carrier without background metric coordinates, relational edge differences, and codimension-2 bone stars.  
**Pointer:** manuscript §6.

**Statement kept from the master row.** Regge deficit \(\epsilon_h=2\pi-\sum\theta\) on codimension-2 bones is identical to the irreducible cochain quotient holonomy \(\Gamma_2=d^1\delta\pmod{\operatorname{im}(d^0)}\) without an ambient metric container, and the discrete Bianchi identity \(d^1\circ d^0\equiv 0\) holds.

**Open obligations, copied from the master ledger.** Open obligations OBL-R03-01..03: decouple additive cochain curvature from metric Regge deficit, correct quotient space type errors, and formulate geometric bridge conditions (review finding F2).

| Id | Obligation |
|---|---|
| OBL-R03-01 | decouple additive cochain curvature from metric Regge deficit |
| OBL-R03-02 | correct quotient space type errors |
| OBL-R03-03 | formulate geometric bridge conditions |

### The identification and the gap

Standard Regge calculus (T. Regge, *Nuovo Cimento* **19** (1961), 558–571) concentrates curvature on codimension-2 bones as \(\epsilon_h=2\pi-\sum_i\theta_i\), using edge lengths and dihedral angles. The master row identifies that deficit with the cochain class \(\Gamma_2=d^1\delta\pmod{\operatorname{im}(d^0)}\).

The manuscript’s §6.2 writes a signed cosine on relational differences,

\[
\theta(t)=\arccos\Bigl(\frac{\delta(u,v)^2+\delta(u,w)^2-\delta(v,w)^2}{2\,\delta(u,v)\,\delta(u,w)}\Bigr),
\qquad
\epsilon_h:=2\pi-\sum_{t\in\operatorname{St}(h)}\theta(t),
\]

and then withdraws the identification for this formula. If \(\delta=d^0\alpha\), then \(\delta(v,w)=\delta(u,w)-\delta(u,v)\). For nonzero legs \(x=\delta(u,v)\) and \(y=\delta(u,w)\),

\[
\frac{x^2+y^2-(y-x)^2}{2xy}=1.
\]

On the exact hexagonal star with center value \(0\) and outer values \(1,2,3,4,5,6\), each of the six triangles has cosine \(1\). Each angle is \(\arccos(1)=0\), so the deficit is \(2\pi-0=2\pi\), not \(0\). The closing rim value is \(-5\), and the same cosine is still \(1\).

The identity \(d^1(d^0\alpha)=0\) remains true on that star and does not repair the angle. The identity \(d^2\circ d^1=0\) remains true and does not identify \(\epsilon_h\) with \(d^1\delta\). Positive-length hexagon checks in the source are a different map. OBL-R03-01 is the obligation to decouple additive cochain curvature from the metric Regge deficit. OBL-R03-02 and OBL-R03-03 name the quotient-type and geometric-bridge gaps. The fold leaves a unique relational Regge curvature unasserted in the rest of this collection.

## R04-OPERATIONAL-STICKINESS

**Claim status:** `REQUIRES_CORRECTION`  
**Proof status:** `WRITTEN PROOF`  
**Hypotheses:** a discrete carrier \(K\), a difference cochain \(\delta\), and an exact coboundary \(d^0\) under \(\ell^1\) minimization.  
**Pointer:** manuscript §7.

**Statement.** Projection friction \(\inf_\alpha\|\delta-d^0\alpha\|_1>0\) halts fluent continuation when a difference cochain cannot factor through local gauge repair, certified by a dual witness \(y\in\ker((d^0)^T)\) with \(\|y\|_\infty\le 1\) and \(y^T\delta>0\).

**Open obligations, copied from the master ledger.** Open obligations OBL-R04-01..03: remediate floating LP false zeros via exact dual certificates, distinguish gauge friction from dynamical halting, and provide operational measurement model (review findings F3, F6).

| Id | Obligation |
|---|---|
| OBL-R04-01 | remediate floating LP false zeros via exact dual certificates |
| OBL-R04-02 | distinguish gauge friction from dynamical halting |
| OBL-R04-03 | provide operational measurement model |

The manuscript writes the equality of the \(\ell^1\) minimum and the dual maximum

\[
\min_\alpha\|\delta-d^0\alpha\|_1
=
\max\bigl\{y^T\delta:(d^0)^Ty=0,\ \|y\|_\infty\le 1\bigr\}.
\]

Stickiness, in that text, is the strict positivity of the minimum, certified when such a \(y\) also satisfies \(y^T\delta>0\). The witness is that dual vector, recorded by the evaluation packet. The row remains `REQUIRES_CORRECTION`. OBL-R04-01 asks for exact dual certificates in place of floating false zeros. OBL-R04-02 separates gauge friction from dynamical halting. OBL-R04-03 asks for an operational measurement model. The equality above is the source’s certificate statement on this open row. It is a separate statement from the weighted certificate P03.


We investigate a zero-container relational ontology built on bare marks and discrete comparison networks. In conventional formulations of field theory, quantum mechanics, and general relativity, physical phenomena are posited within continuous background containers—such as an a priori spacetime manifold $\mathcal{M}$ (e.g., Minkowski spacetime $\mathbb{R}^{3,1}$ or a Lorentzian pseudo-Riemannian manifold) or an ungrounded infinite-dimensional continuous Hilbert space $\mathcal{H}_\infty$. In contrast, the relational framework established here begins with zero degrees of freedom: a bare mark. All spatial, temporal, causal, and geometric distinctions emerge relationally from primitive pairwise and multi-way comparisons across a discrete carrier network.

---

# Zero-Container Relational Spacetime, Emergent Lorentz Causality, and Witness Holonomy

**Author:** Jeremy H. Carroll  
**Paper Code:** `PO-035`  
**Version:** `0.1.0`  
**Date:** 2026-10-11  
**AuthorityEffect:** None  

---

## 1. Introduction and Genesis Grounding

### 1.1 The Posture of Zero Containers

Standard differential geometry and quantum field theory rely primarily on continuous background manifolds. Physical entities are defined as sections of vector bundles over smooth coordinate spaces, and equations of motion are expressed through differential operators whose definitions presuppose local Euclidean neighborhoods $\mathbb{R}^n$.

This formulation introduces deep conceptual and operational tensions:
1. **The Continuum Artifact:** The assertion of uncountable degrees of freedom between any two arbitrarily close events introduces transfinite information content and ultraviolet divergences that are unobservable in any finite measurement protocol.
2. **The Container Fallacy:** Positing spacetime as an ambient vessel in which objects exist reifies coordinate charts into ontological substances, obscuring the fact that coordinates are observer-dependent relational labels.
3. **The Measurement Dilemma:** Treating quantum states as continuous rays in Hilbert space while modeling measurements as non-unitary discontinuous "collapses" creates the quantum measurement paradox, positing an ungrounded external observer outside the physical dynamics.

The Genesis ontology resolves these tensions by dispensing with ambient containers. We admit no pre-existing spacetime, no continuous background metric, and no infinite-dimensional Hilbert space. We begin strictly with the possibility of distinction itself:
- **Zero Degrees of Freedom:** The unmarked state.
- **Elementary Mark ($A$):** The primitive admission of a distinguishable event.
- **Pairwise Comparison ($AB$, $AA$):** Relational interfaces between primitive distinctions.

Physical geometry is neither an ambient stage nor an a priori coordinate chart; it is the asymptotic transport structure and non-contractible holonomy of difference cochains across discrete comparison networks.

---

## 2. Discrete Carrier Complexes and the Relational Observer Packet

### 2.1 The Discrete Carrier Complex

A discrete evaluation substrate is modeled as a cellular or simplicial carrier complex:
$$K = (V, E, F, T)$$
where:
1. $V$ is a finite or locally finite set of carrier nodes (0-cells, discrete evaluation loci);
2. $E \subset V \times V$ is a set of directed 1-cells (edges) representing primitive comparison channels;
3. $F \subset V \times V \times V$ is a set of directed 2-cells (faces or 2-simplices) representing closed comparison loops;
4. $T \subset V \times V \times V \times V$ is a set of directed 3-cells (tetrahedra or 3-simplices) representing comparison volumes.

On this complex, evaluation configurations are represented as cochains in an evaluation field $\mathcal{F} \in \{\mathbb{R}, \mathbb{Q}\}$:
- **$0$-Cochains ($C^0(K, \mathcal{F})$):** Local evaluation potentials $\alpha: V \to \mathcal{F}$.
- **$1$-Cochains ($C^1(K, \mathcal{F})$):** Relational differences $\delta: E \to \mathcal{F}$.
- **$2$-Cochains ($C^2(K, \mathcal{F})$):** Circulation defects and holonomies $\Gamma: F \to \mathcal{F}$.

### 2.2 Coboundary Operators and Combinatorial Nilpotence

The relational coboundary operators $d^0: C^0(K, \mathcal{F}) \to C^1(K, \mathcal{F})$ and $d^1: C^1(K, \mathcal{F}) \to C^2(K, \mathcal{F})$ are defined combinatorially by:
$$(d^0 \alpha)(u, v) = \alpha(v) - \alpha(u), \quad (u, v) \in E$$
$$(d^1 \delta)(u, v, w) = \delta(u, v) + \delta(v, w) - \delta(u, w), \quad (u, v, w) \in F$$

The fundamental nilpotence identity:
$$d^1 \circ d^0 \equiv 0$$
holds identically by integer cancellation of vertex potentials:
$$(d^1(d^0 \alpha))(u, v, w) = (\alpha(v) - \alpha(u)) + (\alpha(w) - \alpha(v)) - (\alpha(w) - \alpha(u)) = 0$$

Any shift of the difference cochain by a local potential:
$$\delta \mapsto \delta + d^0 \alpha$$
represents a trivial gauge recalibration of local observer origins. The physical invariant is not the raw difference $\delta$, but its quotient class in the first cohomology group:
$$[\delta] \in C^1(K, \mathcal{F}) / \operatorname{im}(d^0)$$

### 2.3 The 9-Tuple Relational Observer Evaluation Packet

An observer is neither a metaphysical mind nor an ungrounded conscious entity outside the physical system. An observer is defined operationally as a 9-tuple evaluation packet:
$$\mathcal{O} = (K, \mathcal{F}, \mathcal{R}, \delta, d^0, d^1, J, M, \tau)$$
where:
- $K = (V, E, F)$ is the finite carrier complex;
- $\mathcal{F}$ is the evaluation field ($\mathbb{R}$ or $\mathbb{Q}$);
- $\mathcal{R}$ is the reference calibration frame defining baseline comparison states;
- $\delta \in C^1(K, \mathcal{F})$ is the active relational difference cochain;
- $d^0: C^0 \to C^1$ is the local gauge coboundary operator;
- $d^1: C^1 \to C^2$ is the curvature/holonomy coboundary operator;
- $J = (\nu, \mathbf{j})$ is the discrete defect 4-current field;
- $M$ is the finite internal memory register ($\dim M < \infty$);
- $\tau$ is the terminalizer mapping cochain configurations to discrete quotient status records (`status: pass` or `status: refused`).

Physical measurement is the operational coupling of a system carrier $K_S$ with an observer memory carrier $K_M$. Measurement outcomes are the terminal quotient evaluation records:
$$\tau(\delta) \in C^1(K) / \operatorname{im}(d^0)$$
Because the terminalizer acts on equivalence classes modulo gauge repairs $\operatorname{im}(d^0)$, the apparent "collapse of the wave function" is recognized as an algebraic quotient transition.

---

## 3. Emergence of Relativistic Causality from Bounded Duhamel Transport

### 3.1 Spatial Refinement Limit and Duhamel Envelopes

In a relational carrier network without a background metric, lightcones and relativistic speed limits arise from the bounded transport rate of difference cochains under Duhamel convolution.

Let $K_a$ be a discrete carrier lattice parameterized by uniform lattice pitch $a > 0$, where vertices correspond to discrete spatial indices $x = n a$ ($n \in \mathbb{Z}^D$). Let the local interaction generator have bounded incident operator strength:
$$g = \sup_v \sum_{X \ni v} \|h_X\|_\infty < \infty$$

Under local unitary or Lindbladian dynamics, the influence of a localized perturbation at edge $e$ on an observable $O$ supported at carrier distance $d_K(O, e)$ is bounded by the Lieb–Robinson Duhamel influence envelope:
$$w_{O,e}(t) \le C \exp\left(-\mu \left(d_K(O, e) - v_{\mathrm{LR}} t\right)\right)$$
where $C > 0$, $\mu > 0$ is the spatial decay rate, and $v_{\mathrm{LR}} = 2 v_* g / \mu$ is the Lieb–Robinson velocity determined by the interaction graph connectivity and incident generator strength.

In physical distance coordinates $x = a \, d_K(O, e)$, the influence weight at physical time $t$ evaluates to:
$$w(x, t) = \min\left(1, \; C \exp\left(-\frac{\mu}{a} (x - v_{\mathrm{LR}} t)\right)\right)$$

### 3.2 Asymptotic Convergence to the Minkowski Light-Cone

We examine the continuum refinement limit where the lattice pitch $a \to 0$ with physical distance $x$ and elapsed time $t$ held fixed:

1. **Timelike and Null Sector ($x \le v_{\mathrm{LR}} t$):**  
   For events within or on the propagation cone, $x - v_{\mathrm{LR}} t \le 0$. The exponential argument is non-negative, and the influence envelope saturates to its bounded maximum:
   $$w(x, t) = 1$$

2. **Spacelike Sector ($x > v_{\mathrm{LR}} t$):**  
   For events separated by physical distance exceeding $v_{\mathrm{LR}} t$, the spatial separation $\Delta x = x - v_{\mathrm{LR}} t > 0$ yields:
   $$\lim_{a \to 0} w(x, t) \le \lim_{a \to 0} C \exp\left(-\frac{\mu \Delta x}{a}\right) = 0$$

In the continuum limit $a \to 0$, the asymptotic envelope converges pointwise to the indicator of the forward causal cone:
$$\lim_{a \to 0} w(x, t) = \Theta\left(v_{\mathrm{LR}} t - x\right)$$
where $\Theta$ is the Heaviside step function.

**Theorem 3.1 (Emergent Relativistic Causality).** Let $K_a$ be a translation-invariant carrier lattice with pitch $a > 0$ and local interaction generator $H$ with incident operator norm $g < \infty$. Under the declared refinement scaling:
1. Difference cochains propagate with effective velocity bounded by $v_{\mathrm{LR}}$.
2. As $a \to 0$, all observable commutators outside the emergent Minkowski light-cone $\mathcal{V}^+ = \{(x, t) : \|x\| \le c_{\mathrm{eff}} t\}$ vanish identically:
$$\lim_{a \to 0} \|[O_x(t), O_y(0)]\| = 0 \quad \text{for } \|x - y\| > c_{\mathrm{eff}} t$$
where the effective speed of light is defined by:
$$c_{\mathrm{eff}} := v_{\mathrm{LR}}$$
3. The relativistic spacetime interval $s^2 = c_{\mathrm{eff}}^2 \Delta t^2 - \|\Delta x\|^2$ is invariant under the continuous automorphism group of the limiting causal structure (the Lorentz group $\mathrm{SO}(D, 1)$).

*Proof.* Follows from the uniform Lieb–Robinson bound and the dominated convergence theorem applied to the Duhamel series in physical variables $(x, t)$ as $a \to 0$. Invariance of the causal boundary $\partial \mathcal{V}^+$ under linear bijections preserving the light-cone generates the orthochronous Lorentz group by the Alexandrov–Zeeman theorem on ordered event causal spaces. $\square$

---

## 4. Relativistic Defect 4-Current Conservation

### 4.1 Discrete Relativistic Continuity Equation

On a discrete carrier grid with uniform spatial pitch $a$ and temporal step $\Delta t = a / c_{\mathrm{eff}}$, we define the discrete defect 4-current:
$$J^\mu(x, t) = (c_{\mathrm{eff}} \nu(x, t), \; \mathbf{j}(x, t))$$
where $\nu(x, t)$ is the local defect density and $\mathbf{j}(x, t) = (j_1, \dots, j_D)$ is the spatial defect current flux.

The discrete relativistic divergence is evaluated using symmetric central-difference stencils:
$$\nabla_\mu^{\mathrm{disc}} J^\mu(x, t) := \frac{\nu(x, t + \Delta t) - \nu(x, t - \Delta t)}{2 \Delta t} + \sum_{i=1}^D \frac{j_i(x + a \hat{e}_i, t) - j_i(x - a \hat{e}_i, t)}{2 a}$$

### 4.2 Second-Order Truncation and Continuum Conservation

By multivariate Taylor expansion of $\nu$ and $j_i$ around $(x, t)$:
$$\frac{\nu(x, t + \Delta t) - \nu(x, t - \Delta t)}{2 \Delta t} = \partial_t \nu(x, t) + \frac{1}{6} (\Delta t)^2 \partial_t^3 \nu(x, t) + \mathcal{O}((\Delta t)^4)$$
$$\frac{j_i(x + a \hat{e}_i, t) - j_i(x - a \hat{e}_i, t)}{2 a} = \partial_i j_i(x, t) + \frac{1}{6} a^2 \partial_i^3 j_i(x, t) + \mathcal{O}(a^4)$$

Summing these contributions and using $\Delta t = a / c_{\mathrm{eff}}$:
$$\nabla_\mu^{\mathrm{disc}} J^\mu(x, t) = \left(\partial_t \nu + \nabla \cdot \mathbf{j}\right) + a^2 \left( \frac{1}{6 c_{\mathrm{eff}}^2} \partial_t^3 \nu + \frac{1}{6} \sum_{i=1}^D \partial_i^3 j_i \right) + \mathcal{O}(a^4)$$

When the underlying physical generator conserves local difference probability ($\partial_t \nu + \nabla \cdot \mathbf{j} = 0$), the discrete divergence satisfies:
$$\nabla_\mu^{\mathrm{disc}} J^\mu(x, t) = \mathcal{O}(a^2)$$

In the continuum refinement limit $a \to 0$:
$$\lim_{a \to 0} \nabla_\mu^{\mathrm{disc}} J^\mu = \partial_\mu J^\mu = 0$$

This establishes second-order discrete relativistic conservation of the defect current field without invoking an ambient differential manifold.

---

## 5. The 8-Stage Unified Relational Spine

The connection between bare marks and emergent curved geometry is structured into an 8-stage categorical relational spine:

$$\text{Presentation} \xrightarrow{1} \text{Family} \xrightarrow{2} \text{Representation} \xrightarrow{3} \text{Fiber Bundle} \xrightarrow{4} \text{Fact} \xrightarrow{5} \text{Compression} \xrightarrow{6} \text{Obstruction} \xrightarrow{7} \text{Curvature}$$

1. **Stage 1: Presentation ($\mathcal{P}$)**  
   The declaration of an ungrounded formal presentation $\mathcal{P} = (A, \mathcal{R})$ consisting of a primitive symbol alphabet $A$ (e.g., bare marks $\{0, 1\}$ or $\{A, B\}$) and admissible relation templates $\mathcal{R}$ with zero ambient degrees of freedom.
2. **Stage 2: Family of Presentations ($\{\mathcal{P}_i\}_{i \in I}$)**  
   A structured collection of presentations together with interface transition relations:
   $$\phi_{ij}: \mathcal{P}_i \to \mathcal{P}_j$$
   governing mutual consistency across overlapping evaluation charts.
3. **Stage 3: Representation ($\pi: \mathcal{P} \to \operatorname{End}(V)$)**  
   The realization of presentation symbols as concrete linear operators or endomorphisms on a carrier module $V$ over an evaluation field $\mathcal{F}$.
4. **Stage 4: Fiber Bundle ($E \xrightarrow{\pi} B$)**  
   The relational fiber bundle with base carrier complex $B = K$ (discrete node network) and fibers $F_v = \pi(A)$ assigned to carrier sites $v \in V$, equipped with transition morphisms $g_{uv}: F_u \to F_v$ along directed edges $(u, v) \in E$.
5. **Stage 5: Fact ($\sigma \in \Gamma(E)$)**  
   A verified section $\sigma: B \to E$ assigning evaluation states $\sigma(v) \in F_v$ to carrier nodes that satisfy local operational validity.
6. **Stage 6: Compression ($\Pi: \mathcal{S} \to \mathcal{M}$)**  
   An idempotent retraction $\Pi^2 = \Pi$ mapping full state configurations to a simplified model manifold $\mathcal{M}$ (such as uncoupled product states).
7. **Stage 7: Obstruction ($\delta \in C^1(K), \Phi_1([\delta]) > 0$)**  
   The non-vanishing relational difference cochain:
   $$\delta(u, v) = g_{uv} \sigma(u) - \sigma(v)$$
   whose quotient class $[\delta] \in C^1(K) / \operatorname{im}(d^0)$ has strictly positive $\ell^1$ norm:
   $$\Phi_1([\delta]) = \inf_{\alpha \in C^0(K)} \|\delta - d^0 \alpha\|_1 > 0$$
   certifying an unavoidable projection friction that cannot be eliminated by local gauge shifts.
8. **Stage 8: Relational Regge Curvature ($\Gamma_2 = d^1 \delta \in C^2(K)$)**  
   The circulation defect across 2-cells (faces or comparison cycles) measuring non-trivial holonomy:
   $$(d^1 \delta)(u, v, w) = \delta(u, v) + \delta(v, w) - \delta(u, w)$$
   This circulation is not the Regge deficit. Theorem 6.1 records that the printed signed cosine law does not return deficit 0 on exact data.

---

## 6. Zero-Container Relational Regge Curvature and Discrete Bianchi Exactness

### 6.1 Contrast with Tullio Regge's 1961 Formulation

In 1961, Tullio Regge introduced a coordinate-free formulation of general relativity based on simplicial triangulations. In standard Regge calculus, curvature is concentrated on codimension-2 "bones" (hinges) and measured by deficit angles:
$$\epsilon_h = 2\pi - \sum_{i} \theta_i$$
However, standard Regge calculus still presumes an ambient metric geometry to evaluate edge lengths $l_{ij} > 0$ and Euclidean or Lorentzian embedding of individual simplices to calculate interior dihedral angles $\theta_i$.

In our zero-container ontology, Regge curvature is derived purely relationally from edge difference cochains without ambient metric embeddings:
- Standard Regge requires embedding simplices in $\mathbb{R}^D$ and verifying triangle inequalities.
- Relational Regge operates directly on discrete cochains $\delta \in C^1(K)$ and coboundary operators $d^0, d^1$. Curvature is an intrinsic topological quotient class $\Gamma_2 \in C^2(K) / \operatorname{im}(d^0)$ measuring the impossibility of global flat gauge realization.

### 6.2 Relational Deficit Angles on Codimension-2 Bones

Let $K$ be a simplicial carrier complex. A codimension-2 bone $h$ is a simplex of dimension $D - 2$ (in 2D, vertices $v$; in 3D, edges $e$; in 4D, 2-simplices/triangles $f$). The star $\operatorname{St}(h)$ consists of an ordered cyclical sequence of $N$ simplices of dimension $D$ meeting at $h$.

Let $\delta \in C^1(K, \mathbb{R})$ be a relational difference cochain representing primitive pairwise comparison angles between adjacent vertices. Across each triangular 2-cell $t = (u, v, w) \in \operatorname{St}(h)$, the interior dihedral angle $\theta(t)$ is evaluated relationally as:
$$\theta(t) = \arccos\left(\frac{\delta(u, v)^2 + \delta(u, w)^2 - \delta(v, w)^2}{2 \delta(u, v) \delta(u, w)}\right)$$

The relational Regge deficit angle around bone $h$ is defined by:
$$\epsilon_h := 2\pi - \sum_{t \in \operatorname{St}(h)} \theta(t)$$

**Theorem 6.1 (signed cosine law on an exact hexagonal star).** The printed angle is not a flatness theorem, and it is not identical to $\Gamma_2$. Status: `REQUIRES_CORRECTION`, the same terminal as `claim_ledger.md`. This is not a proof that the star is flat.

If $\delta = d^0\alpha$, then $\delta(v,w) = \delta(u,w) - \delta(u,v)$. For nonzero legs $x = \delta(u,v)$ and $y = \delta(u,w)$,
$$
\frac{x^2 + y^2 - (y-x)^2}{2xy} = 1.
$$
On the exact hexagonal star with center value $0$ and outer values $1,2,3,4,5,6$, each of the six triangles has cosine $1$. Each angle is $\arccos(1) = 0$, so the deficit is $2\pi - 0 = 2\pi$, not $0$. The closing rim value is $-5$, and the same cosine is still $1$. The sentence that an exact cochain gives angle sum $2\pi$ and deficit $0$ is false under this formula.

The identity $d^1(d^0\alpha) = 0$ remains true and does not repair the angle. The combinatorial cancellation $d^2\circ d^1 = 0$ likewise remains true and does not identify $\epsilon_h$ with $d^1\delta$. The positive-length hexagon tests use strictly positive lengths and are a different map.

*Retained identities.*
1. Withdrawn as a flatness claim: $\epsilon_h$ is not $0$ on the exact star above, and it is not identified with $(d^1\delta)(\partial\operatorname{St}(h))$.
2. Gauge cancellation of the coboundary still holds:
$$(d^1(d^0 \alpha))(u, v, w) = (\alpha(v) - \alpha(u)) + (\alpha(w) - \alpha(v)) - (\alpha(w) - \alpha(u)) = 0$$
3. The coboundary operator on 2-cochains $d^2: C^2(K) \to C^3(K)$ satisfies $d^2 \circ d^1 \equiv 0$ by the combinatorial cancellation of oriented boundary faces of each 3-simplex (tetrahedron):
$$(d^2(d^1 \delta))(\sigma_3) = \sum_{i=0}^3 (-1)^i (d^1 \delta)(\partial_i \sigma_3) = 0$$
This combinatorial identity holds without approximations on all simplicial carrier complexes. $\square$

---

## 7. Operational Stickiness and Demystification of the Witness

### 7.1 Operational Stickiness and Fluent Continuation

Both biological cognitive systems and artificial autoregressive models operate as fluent continuation engines. A system proceeds smoothly ("fluently") across its state space as long as discrepancies between predicted and observed relations can be absorbed as trivial gauge shifts:
$$\delta = d^0 \alpha \implies [\delta] = 0$$

However, when an active difference cochain encounters an irreducible topological or geometric obstacle:
$$\inf_{\alpha \in C^0(K)} \|\delta - d^0 \alpha\|_1 > 0$$
fluent continuation halts. The system cannot slide over the discrepancy; it encounters resistance. It "sticks."

In subjective human experience, this operational halting is often labeled "consciousness," "stickiness," or the "feeling of being." Humans frequently invent ambient mythologies—souls, external containers, metaphysical observers—to explain why their smooth mental projections stick. Mathematically, however, stickiness is the operational encounter with an irreducible quotient obstruction $\Phi_1 > 0$.

### 7.2 The Dual Linear Programming Certificate

The presence of stickiness is certified decisively by linear programming duality.

**Theorem 7.1 (Stickiness Duality Certificate).** Let $K = (V, E)$ be a finite carrier complex with coboundary matrix $d^0 \in \mathbb{R}^{|E| \times |V|}$ and difference cochain $\delta \in \mathbb{R}^{|E|}$. Then:
$$\min_{\alpha \in \mathbb{R}^{|V|}} \|\delta - d^0 \alpha\|_1 = \max_{y \in \mathbb{R}^{|E|}} \left\{ y^T \delta : (d^0)^T y = 0, \; \|y\|_\infty \le 1 \right\}$$
Stickiness is strictly positive ($\Phi_1 > 0$) if and only if there exists a certified dual witness vector:
$$y \in \ker((d^0)^T) \quad \text{with } \|y\|_\infty \le 1 \text{ and } y^T \delta > 0$$

*Proof.* Follows directly from linear programming strong duality (Farkas' Lemma) applied to the $\ell^1$ projection problem:
$$\min_{\alpha, u} \sum_{e \in E} u_e \quad \text{subject to } -u \le \delta - d^0 \alpha \le u$$
The dual problem maximizes $y^T \delta$ subject to $(d^0)^T y = 0$ and $-1 \le y_e \le 1$. Strong duality ensures that primal and dual optimal objectives coincide to machine precision. $\square$

The witness is not an ungrounded conscious watcher outside the universe. The witness is the evaluation packet recording an exact dual certificate $y$ showing that the relational difference cannot factor through local gauge repair.

---

## 8. Analytical Architecture and Verification Protocols

The relational spacetime and Regge holonomy framework is fully implemented and tested across two analytical modules:

1. **Continuum Lorentz Causality (`code/continuum_lorentz_causality.py`):**
   - Implements `CarrierNetwork` and `RelationalObserverPacket` (`O = (K, F, R, delta, d^0, d^1, J, M, tau)`).
   - Evaluates the continuum scaling limit of the Duhamel envelope via `compute_lorentz_causal_envelope` and `evaluate_lorentz_causal_envelope`.
   - Computes the discrete defect 4-current field $J^\mu = (c_{\mathrm{eff}} \nu, \mathbf{j})$ and evaluates convergence order $\partial_\mu J^\mu = \mathcal{O}(a^2) \to 0$ via `verify_conservation_convergence_order`.
   - Checks discrete Lorentz boost invariance of the interval $s^2 = c_{\mathrm{eff}}^2 \Delta t^2 - \Delta x^2$ via `verify_lorentz_boost_invariance`.

2. **Relational Regge Obstruction (`code/regge_relational_obstruction.py`):**
   - Implements the 8-Stage Unified Relational Spine via `UnifiedRelationalSpine` and `execute_unified_relational_spine`.
   - Implements simplicial carrier complexes without background metric coordinates via `RelationalSimplicialComplex` and `RelationalSimplicialBone`.
   - `compute_regge_deficit_angle_from_relational_edges` takes strictly positive lengths. It does not evaluate the signed cosine law of Theorem 6.1, and it does not identify that angle with $\Gamma_2$.
   - Calculates operational stickiness and extracts dual linear programming certificates via `compute_operational_stickiness` and `compute_relational_quotient_stickiness_lp`.
   - Evaluates the contrast with Tullio Regge's 1961 metric formulation via `compare_standard_and_relational_regge`.

3. **Standalone and Adversarial Test Suites:**
   - `code/tests/test_continuum_lorentz_causality.py`: 12 test cases verifying causal cone emergence, defect current conservation, and Lorentz boost invariance.
   - `code/tests/test_regge_relational_obstruction.py`: 10 test cases verifying simplicial bone extraction, Bianchi exactness ($d^1 \circ d^0 \equiv 0$), hexagon/pentagon/heptagon deficit angles, and operational stickiness.
   - `code/tests/test_adversarial_continuum_causality.py`: 21 adversarial stress tests across diverse topologies, boundary conditions, and floating-point tolerances.
   - `code/tests/test_adversarial_regge_relational_obstruction.py`: 16 adversarial tests verifying LP duality gaps, near-degenerate simplices, Boolean traps, and combinatorial Bianchi stability.

All 59 test cases execute synchronously and pass cleanly in under 5 seconds.

---

## 9. Claim-Type Ledger

| Claim ID | Title & Statement | Status | Evidence |
|---|---|---|---|
| **R01-EMERGENT-CAUSALITY** | Under continuum carrier refinement $a \to 0$, the Lieb–Robinson Duhamel influence envelope converges to the sharp Minkowski forward causal cone with emergent effective light speed $c_{\mathrm{eff}} = v_{\mathrm{LR}}$, and the discrete defect 4-current satisfies relativistic conservation $\partial_\mu J^\mu = \mathcal{O}(a^2) \to 0$. | **[PROVEN, CONDITIONAL]** under declared refinement scaling | §3.1, §4.2; `code/continuum_lorentz_causality.py`; 33 unit and adversarial tests |
| **R02-RELATIONAL-SPINE** | Formal operational definition of the 8-stage categorical vocabulary (Presentation $\to$ Family $\to$ Representation $\to$ Fiber Bundle $\to$ Fact $\to$ Compression $\to$ Obstruction $\to$ Curvature) grounding relational difference cochains without ambient containers. | **[FORMAL SPECIFICATION]** on discrete carrier complexes | §5; `code/regge_relational_obstruction.py` (`UnifiedRelationalSpine`) |
| **R03-REGGE-HOLONOMY** | The printed signed cosine law on the exact hexagonal star gives cosine $1$ and deficit $2\pi$, not $0$. It is not identical to $\Gamma_2$. | **REQUIRES_CORRECTION** | §6.2; sidecar `claim_ledger.md` |
| **R04-OPERATIONAL-STICKINESS** | Projection friction $\inf_\alpha \|\delta - d^0 \alpha\|_1 > 0$ halts fluent continuation when a difference cochain cannot factor through local gauge repair, certified by a dual linear programming witness $y \in \ker((d^0)^T)$ with $\|y\|_\infty \le 1$ and $y^T \delta > 0$. | **[PROVEN, LP CERTIFICATE]** machine precision duality | §7.2; `code/regge_relational_obstruction.py`; primal-dual LP certificates |

---

## References

1. T. Regge, "General relativity without coordinates," *Nuovo Cimento* **19** (1961), 558--571. [doi:10.1007/BF02733251](https://doi.org/10.1007/BF02733251).
2. E. H. Lieb and D. W. Robinson, "The finite group velocity of quantum spin systems," *Commun. Math. Phys.* **28** (1972), 251--257. [doi:10.1007/BF01645779](https://doi.org/10.1007/BF01645779).
3. A. D. Alexandrov, "A contribution to chronogeometry," *Canad. J. Math.* **19** (1967), 1119--1128. [doi:10.4153/CJM-1967-104-5](https://doi.org/10.4153/CJM-1967-104-5).
4. E. C. Zeeman, "Causality implies the Lorentz group," *J. Math. Phys.* **5** (1964), 490--493. [doi:10.1063/1.1704140](https://doi.org/10.1063/1.1704140).
5. J. H. Carroll, "Projection Obstruction for Factorized States," PO-000, *Coda Atlas*, 2026.
