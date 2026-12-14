# PO-035 — Zero-container relational spacetime and witness holonomy

**Source:** Jeremy H. Carroll, paper code `PO-035`, version 0.1.0, 2026-10-11, AuthorityEffect None.  
**Package:** [`090_zero_container_relational_spacetime_and_witness_holonomy`](../../../003_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/)  
**Manuscript:** [`zero_container_relational_spacetime_and_witness_holonomy.md`](../../../003_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/zero_container_relational_spacetime_and_witness_holonomy.md)  
**Status authority:** [`claim_ledger.md`](../../../003_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/claim_ledger.md)  
**Place in this collection:** sourced idea note. It sits beside [Hector’s Bucket 001](hectors_bucket_001_comparison_of_comparisons.md). It is outside [Definition 1](../paper.md#p01) and outside claims P01–P29.

The monograph *What a Repair Must Preserve* works on supplied finite real spaces, a declared repair map, and positive weights. Its results do not require a claim that those objects, spacetime, or a physical observer have already been derived from a more primitive ontology. PO-035 opens with a different posture: a zero-container account on a discrete carrier. This note records that posture and the four master rows so a reader of the general-relativity collection can find them. The posture stays PO-035’s. It is not restated as a result of the monograph.

The master ledger marks every row `REQUIRES_CORRECTION`. The proof-status cell of R01, R03, and R04 is `WRITTEN PROOF`. The proof-status cell of R02 is `FORMAL SPECIFICATION`: R02 is a formal operational definition. Manuscript §9 uses other status words. This note follows the master ledger. The source mapping table’s Python counts stay in the source package. They are not the status of these rows. The modules [`code/continuum_lorentz_causality.py`](../../../003_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/code/continuum_lorentz_causality.py) and [`code/regge_relational_obstruction.py`](../../../003_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/code/regge_relational_obstruction.py) remain at those paths. This note cites them and does not re-home them.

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
