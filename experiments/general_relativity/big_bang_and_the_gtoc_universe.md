# 000 Big Bang And The Gtoc Universe

## 010_GENERAL_RELATIVITY Monograph Series (000_big_bang_and_the_gtoc_universe)

**Date:** 2026-07-29 · **Version:** v1.0  
**License:** Creative Commons Attribution 4.0 International (CC-BY-4.0)  
**Status:** RELEASED  
**Authority:** `AuthorityEffect::None`  

## Mechanism inventory

| Slot | Value / Description |
| --- | --- |
| **Primitive Differences** | $\delta c = \text{defect mass}$ |
| **Carriers / Structure** | Finite Graph 0-Cochain / Hilbert Space |
| **Cochain complex** | $C^n \xrightarrow{d^n} C^{n+1} \xrightarrow{d^{n+1}} C^{n+2}$ |
| **Coboundary maps** | $\delta^0, \delta^1$ (degree-parametric $d^n$) |
| **ZeroRel** | Preserved under $L_1$ quotient |
| **Licensed repairs** | Predecessor-side exactifying fillers ($\operatorname{im} d^n$) or separately licensed residual updates |
| **Quotient / Q1** | Finite-dimensional / $\ell^1$ Quotient $C^{n+1}/\operatorname{im} d^n$ |
| **Residuals** | $\delta c \neq 0$ boundary defect |
| **Witnesses** | Replayable Python / Rust Certifiers |
| **Observers / profiles** | Operational Observer |
| **Anomalons** | None |
| **CompletionLaw** | Finite Cochain Completion |
| **Terminal / route** | Route to Anomalon Estate |
| **AuthorityEffect** | None |

## The Simplicial Big Bang: DDA Ascent from Primitive Difference to Regge and Higher-Cochain Frontiers

**Date:** 2026-07-26
**Version:** v0.4.2 (all-degree unit repair cost; finite Lean ascent through `C5`)
**Series:** GTOC Foundations (Extension)
**Requires:** Paper 0 (δ0: difference, cuts), Paper 1 (δ1: succession, orientation), Paper 2 (δ2: weights, L1 norm), Paper 3 (δ3: signed cochains, exchange characters); the refusal machinery — the `Refused(NoLiftFound)` terminal — is published paper 008 (*Conditional Lift Descent for Finite Observer-Relative Obstruction Systems*, `research/published/008_…`) with ENC-0551 (lift-completeness decision protocol) and the `omega_lifts`/`omega_types` gates. **Not** the tower's `papers/coda_q` (Q-layer quarantine), which this paper does not use. "Refusal Calculus" is this paper's collective name for that published-008 machinery.


> [!NOTE]
> **Status Box & Claim Audit**
>
> * **Main Claim:** Primitive Difference supports a degree-parametric DDA obstruction calculus. A successor-side probe lift can expose a residual that local probes miss; it does not by itself exactify that residual. Exactification requires a separately licensed update or genuinely new predecessor-degree repair freedom and, for an already open residual, cannot remain faithful to the old successor diagnostic. These boundaries are established at every cochain degree and upgraded to additive quotient cohomology. An open unit-weight residual has minimum old-repair cost one under any zero-separating natural weight. Exact finite Lean packets replay the construction from `C1 -> C2` through `C4 -> C5`, and a finite-`F2` Rust mirror accepts simplex degrees 1 through 62. The route to Regge calculus and higher physics remains a typed correspondence atlas, not a forced dimensional derivation.
> * **Non-claim:** This paper does not derive physical general relativity, spacetime dimension, quantum mechanics, string theory, M-theory, the actual cosmological Big Bang, or the Einstein field equations. Regge and post-GR identifications are structural correspondences until explicit bridge theorems exist.
> * **Authority:** None. This document proposes a conceptual mapping; it carries no physical or operational authority.
>
> **Claim Hygiene Audit:**
>
> 1. **What it supports:** The all-degree laws `exact -> closed`, `LGGR -> non-exact`, evaluator-family incompleteness and retained-family refinement monotonicity, persistence of open defects under faithful cochain transport, exact-reflecting survivor transport, split-embedding invariance of all DDA statuses, the necessity of new repair freedom plus successor-diagnostic change in an open exactifying lift, and the unit-open cost-one theorem; an additive `H^n = ker d^n / im d^(n-1)` quotient; and finite detect-then-repair certificates through `C5`.
> 2. **What it does not support:** Any general rule equating cochain degree with spacetime dimension, continuum limits, physical dynamics, or a derivation of Einstein or string dynamics.
> 3. **The narrowest defensible claim:** For a cochain residual, declaring the next closure evaluator can reveal global red while leaving the old repair image unchanged. A true exactifying lift cannot be only a repackaging of old repairs.
> 4. **The next tests needed:** a non-split cell-attachment/relative-cohomology theorem, a uniform Lean simplex-incidence and open-witness theorem, an actual Cech or Postnikov evaluator tower, proof-carrying sparse distance solvers beyond `F2`, and a precise Regge observable-to-cochain bridge.
>
> **Interpretive gradient.** Primitive Difference, the degree-parametric DDA laws, additive quotient cohomology, and finite cellular packets from `C1` through `C5` are mechanized. The finite-`F2` Rust mirror is implementation-checked through its degree-62 unit packet. Orientation remains an adopted Paper-1 rule; the forced-L1 result retains Paper 2's hypotheses. Each finite packet separates successor detection from explicit repair. Angular deficit is standard Regge curvature but does **not** force a 3D lift. Four-dimensional Regge calculus, sums over geometries, RG flow, higher gauge theory, and string/M-theory form fields remain correspondences, catalogued in `dda_ascent_atlas.md`.


§0 — Why a Researcher Should Care, and Where This Sits

**Why care.** Discrete-gravity and higher-gauge programs choose carriers, dimensions, and field content before solving their obstruction problems. DDA supplies a common bookkeeping language for what a refinement actually does: expose a defect, change a representative, enlarge a repair image, transport structure, or terminalize a certified result. The new all-degree kernel prevents those operations from being conflated. This paper uses that kernel to audit the route from a primitive cut to Regge and higher-cochain theories while stating exactly where proof ends and correspondence begins.

**Related work (nearest neighbors).** (i) Classical obstruction theory and Postnikov towers: the closest mathematical model of stagewise extension blocked by cohomology classes. (ii) Cech/sheaf descent: the clean mathematical form of local green/global red. (iii) Higher gauge theory, gerbes, and differential cohomology: the natural continuation through `C2`, `C3`, and higher form data. (iv) Regge calculus — T. Regge, "General relativity without coordinates," *Il Nuovo Cimento* **19**, 558–571 (1961): the standard simplicial GR target, not a DDA consequence. (v) CDT, spin foams, and asymptotic safety: post-GR comparison branches. (vi) Internal: `dda_ascent_atlas.md`, [index:index:DDAAscent.lean](omega_engine/research/_indexes/_master_index.yaml), [index:index:AdditiveDDA.lean](omega_engine/research/_indexes/_master_index.yaml), the four [index:index:BigBang*Lift.lean](omega_engine/research/_indexes/_master_index.yaml) finite packets, `omega_discrete_deformation_algebra::degree_tower`, the GR/LQG kinematical shadows, and papers 041/042.

**Notation.** At degree $n+1$, $\Phi_n$ measures distance from $\operatorname{im} d^n$ and $\Gamma_{n+1}$ measures the next closure defect $d^{n+1}x$. A **probe lift** refines the successor evaluator; an **exactifying lift** enlarges the predecessor repair source. `Refused(NoLiftFound)` is the refusal terminal of published paper 008. The original $\Phi_1$, $Q^1$, $H^1$, and $\delta^0$–$\delta^3$ notation remains as the low-degree specialization.


§1 — The No-Container Thesis and the DDA Lift Mechanism

This paper does not begin with an ambient spacetime manifold, a cosmic singularity, or a pre-existing vacuum. It begins with the **No-Container Thesis**: space and time do not act as hosts; they are the relational structure of difference itself.

In this model, the "Big Bang" is not an explosion *in* space, but the first declared **Difference ($\partial$)**. The research question is then conditional: given declared evaluators and repair families, which later complexifications are permitted, obstructed, or still unsupported by a bridge theorem?

**The DDA mechanism.** For every degree $n$, the mechanized kernel separates diagnosis from repair:

1. A cochain segment $C^n \xrightarrow{d^n} C^{n+1} \xrightarrow{d^{n+1}} C^{n+2}$ is declared with $d^{n+1}d^n=0$.
2. A residual $x\in C^{n+1}$ is tested against the old repair image. $\Phi_n(x)>0$ means $x\notin\operatorname{im}d^n$.
3. A **probe lift** may add or refine $C^{n+2}$ and $d^{n+1}$. It can reveal $\Gamma_{n+1}(x)>0$. Because it leaves $\operatorname{im}d^n$ unchanged, detection is not exactification.
4. A flat gauge repair stays inside the old image and therefore cannot clear a nonzero quotient class.
5. An **exactifying lift** enlarges the predecessor degree $C^n$ and supplies a new filler $y_{\mathrm{new}}$ with $d^ny_{\mathrm{new}}=x$, or an explicit update changes $x$ to a repaired residual. The mechanized Lean theorem establishes under its declared hypotheses that a filler for a formerly non-exact residual cannot be an old repair in disguise.
6. Only a preservation-checked packet whose after-state has $\Phi=\Gamma=0$ is a resolving finite Lambda step. A positive diagnostic is a trigger, not a license or terminal.

There is therefore no single automatic "dimension increment." DDA walks in two cochain directions: successor-side evaluator growth and predecessor-side repair growth. Physical carrier dimension requires an additional realization theorem. The running all-degree record is `dda_ascent_atlas.md`.

The repair-cost law is also degree-parametric. In an additive tower, if `x`
is open then `x - d^n y` is nonzero for every old repair `y`. Any
natural-number weight that separates zero gives a lower bound of one; when
`x` itself has weight one, the zero repair attains it. Thus `Phi_n=1` follows
abstractly from openness plus unit weight. The simplex modules supply concrete
incidence realizations rather than the logical source of that lower bound.


§2 — Typed Ascent and Correspondence Boundaries

### Lift 0 → 1: The Declared Cut (δ0)

**State before lift:** Nothing. No carrier, no difference, no structure.

**Obstruction:** Vacuity. Under the non-vacuity requirement (Paper 0 §5, repaired), a system with no exhibited difference is not taken on terms. There is nothing to diagnose.

**DDA declaration:** Declare on terms the first cut $\partial\{a,b\}$ — a primitive difference holding two pole-tokens apart. Representing that relation as an edge $e_{ab}$ between vertices $a$ and $b$ is the first simplicial realization.

**Carrier after declaration:** $K_1=\{a,b,e_{ab}\}$ — a single combinatorial edge. No order, numerical magnitude, orientation, signature, or physical length has yet been derived.

**Regge reading:** An edge is the matching combinatorial slot for a future Regge length assignment `[INTERPRETIVE]`; the cut alone does not supply that length.

*Genesis-Bias note [SCOPE FENCE]:* "State before lift: Nothing" is a **terms statement** (no system is taken on terms without an exhibited difference — Paper 0 §5), not a temporal creation event inside an antecedent domain. No prior container, clock, vacuum, or probability space is imported here (charter Genesis-Bias rule).


### Adopted Step 1 → Directed-1: Succession Supplies Orientation (δ1)

**State before lift:** A graph of unordered edges $K_1$ (multiple cuts declared under M2).

**Obstruction:** Multiple differences exist, and undirected incidence already supports undirected paths (e.g., edges $\{0,1\}$ and $\{1,2\}$ support the path $0\text{--}1\text{--}2$ without any global edge orientation). What is absent is **causal precedence** and **chain-orientation bookkeeping** — an ordering relation distinguishing directed succession chains $a_0 \prec a_1 \prec \dots \prec a_n$ from symmetric edge incidence.

**DDA Lift:** Under M3 (Acyclic-Incidence Admission — adopted; Paper 1, 2026-07-15 restatement) `[STANDARD — Paper 1; an adopted terms rule, not a derived necessity]`, acyclic dependence among cuts introduces the relation $\prec$ (immediate material incidence). This equips each edge with an **orientation** — a direction from source to target. The DDA operation is: for each edge $e_{ab}$ where $a \prec b$ is exhibited, replace the unordered 1-simplex with a **directed 1-simplex** $\vec{e}_{ab}$.

**Carrier after lift:** $K_{1}^{\to}$ — a directed graph (a poset of succession). Chains $a_0 \prec a_1 \prec \cdots \prec a_n$ of causal succession are now exhibitable (distinct from undirected incidence paths). Depth is defined. The sign object ($+1/-1$, the orientation parity) is born.

**Regge reading:** A directed simplicial graph is a possible kinematical neighbor of causal triangulation `[INTERPRETIVE]`. A partial order can model causal precedence, but this adopted orientation does not derive physical time, Lorentzian signature, or CDT dynamics.


### Lift Directed-1 → Weighted-1: Multiplicity Forces the $L^1$ Metric (δ2)

**State before lift:** A directed graph $K_{1}^{\to}$ with chains and orientation, but no metric — edges are relationally directed but carry no magnitude.

**Obstruction:** When multiple difference families are exhibited on the same carrier, the system must answer: "how many witnesses does this residual carry?" Under Multiplicity Rescaling (K7) and disjoint additivity, the aggregation of witness counts is forced to be orbit-uniform $L^1$ (Paper 2, forced ℓ¹ theorem) `[STANDARD — Paper 2, proven there under its declared hypotheses]`. Any attempted $L^2$ or higher-norm aggregation is refused (R2a/R2b split). The obstruction is that the unweighted graph cannot distinguish "a difference carried at 3 loci" from "a difference carried at 7 loci." Without weights, the residual mass $\Phi_1$ is undefined.

**DDA step:** Assign **weights** $w(e)\in\mathbb{Z}_{\geq0}$ (witness multiplicities) to each edge, subject to $L^1$ additivity: $\|w\|_1=\sum_e|w(e)|$ for disjoint edge families. This supplies an additive combinatorial magnitude.

**Carrier after step:** $K_{1,w}^{\to}$ — a weighted directed graph with an $L^1$-additive tally. No inner product, phase, $L^2$ structure, physical unit, or geometric realization is implied.

**Regge reading:** After an additional realization map and geometric consistency conditions, such weights could parameterize edge lengths on a Regge 1-skeleton `[INTERPRETIVE]`. The forced aggregation theorem alone does not derive a piecewise-flat metric.


### Probe Lift Weighted-1 → 2: A Face Detects Cycle Frustration (δ3)

**State before lift:** A weighted directed graph $K_{1,w}^{\to}$.

**Obstruction:** When three or more edges form a **closed loop** (with a combinatorial simplicial boundary orientation $a \to b \to c \to a$ in the underlying graph — distinct from a directed causal cycle $a \prec b \prec c \prec a$, which cannot occur in an acyclic succession poset $K_1^\to$), the signed cochain evaluated around that loop may not vanish. On the 1-dimensional carrier there are no faces yet — $C^2 = 0$, so $\delta^1$ is trivial and every 1-cochain is closed; the parity constraint is evaluated by **pairing $h$ with the loop** (the holonomy): does the product of edge signs around the cycle equal $+1$ (consistent) or $-1$ (frustrated)? If frustrated, $\Phi_1 > 0$ on that cycle. The residual is a 1-cocycle that is not a coboundary — a non-trivial element of $H^1(K;\mathbb{Z}_2) = C^1/\operatorname{im}\delta^0$ on the graph. (The face-wise $\delta^1$ test only becomes available *after* the 2-simplex injection below.)

**What flat repair tries:** Re-referencing — reassigning the vertex labels $f \in C^0$ to absorb the sign frustration via $\delta^0 f$. But the cocycle is cohomologically non-trivial: no reference assignment can absorb it `[PROVEN — elementary $\mathbb{Z}_2$ parity argument; worked example below]`. The Refusal Gate returns `Refused(NoLiftFound)`.

**Worked example [MECHANIZED].** Take the combinatorially oriented 3-cycle $a \to b \to c \to a$ (simplicial boundary loop, not a causal cycle in $\prec$) with unit weights and sign cochain $h=(+,+,-)$. Every vertex relabeling changes an even number of edge signs, so no flat gauge clears the odd frustration. Lean enumerates all eight relabelings and checks a lower bound of one frustrated edge together with an attaining gauge: $\Phi_1([h])=1$. Declaring the face gives $d^1h=1$, so the old residual becomes an **open** obstruction. Crucially, the face leaves $\operatorname{im}d^0$ unchanged: $h$ is still non-exact. A separate one-edge update changes $h$ to zero, after which the residual is exact and closed at cost one. The combined receipt is `QM.BigBangTriangleLift.detect_then_repair_triangle`.

**DDA operation:** Declare the **2-simplex closure probe** $\sigma^2_{abc}$ with combinatorial boundary orientation $\partial \sigma^2_{abc} = e_{ab}+e_{bc}+e_{ca}$ (simplicial boundary convention over $\mathbb{F}_2$, independent of acyclic causal order $\prec$). This exposes $\Gamma_2=1$; it is a detection lift, not a repair certificate. Resolution then requires the explicit cochain update above or an exactifying lift that adds genuinely new predecessor-degree repair freedom. The exchange-character theorem from Paper 3 remains a separate scalar classification result `[STANDARD — Paper 3, proven there]`; it is not what repairs this cycle.

**Carrier after probe:** $K_2$ is a 2-complex with a declared $C^2$ evaluator. The old sign class has not silently vanished; its failure is now visible. Only the separately verified repaired cochain has $\Phi_1=\Gamma_2=0$.

**Regge reading:** The 2-skeleton of a Regge triangulation. Faces carry area, and the orientation-matching across shared edges (the glueing constraints) is the simplicial analogue of manifold consistency. The bosonic/fermionic exchange characters act as topological sign constraints in the simplicial state-sum.


### Higher-Cochain Replays through `C4 -> C5` [MECHANIZED]

The next two rungs repeat the triangle logic on simplex boundaries. They are
cochain-degree witnesses, not physical dimensional-forcing arguments.

* **Tetrahedral boundary:** `C1=F2^6`, `C2=F2^4`, and `C3=F2`. Every edge
  occurs in two faces, so `d2 d1=0`. A one-face residual has `Phi2=1` over
  all 64 edge repairs. Declaring the 3-cell exposes `Gamma3=1` while the
  residual remains outside `im d1`. A separate cost-one face update reaches
  `im d1 ∩ ker d2`. Receipt:
  `QM.BigBangTetrahedronLift.detect_then_repair_tetrahedron`.

* **4-simplex boundary:** `C2=F2^10`, `C3=F2^5`, and `C4=F2`. Every triangle
  occurs in two tetrahedral facets, so `d3 d2=0`. A one-facet residual has
  `Phi3=1` over all 1,024 triangle repairs. Declaring the 4-cell exposes
  `Gamma4=1` without exactification. A separate cost-one facet update reaches
  `im d2 ∩ ker d3`. Receipt:
  `QM.BigBangPentachoronLift.detect_then_repair_pentachoron`.

* **5-simplex boundary:** `C3=F2^15`, `C4=F2^6`, and `C5=F2`. Pairwise
  incidence cancellation yields `d4 d3=0`. A one-4-facet residual has
  `Phi4=Gamma5=1`; its lower bound follows structurally from non-exactness,
  not from enumerating all 32,768 repairs. A cost-one update reaches
  `im d3 ∩ ker d4`. Receipt:
  `QM.BigBangFiveSimplexLift.detect_then_repair_five_simplex`.

The Rust degree tower constructs the same finite-`F2` simplex segment for
degrees `1..=62`, verifies Exact/Survivor/Open diagnostics, and checks
detect-then-repair packets. Its multi-bit minimum-distance search is explicitly
bounded; degree 62 succeeds here only because the unit residual supports an
exact membership-and-weight shortcut.

`BigBang100.AdditiveDDA.AdditiveCochainTower.unit_open_cost_one_certificate`
establishes in Lean the unit-cost statement for every degree and every additive coefficient
group equipped with a zero-separating natural weight. What remains open in the
uniform Lean simplex family is the incidence identity and open unit-witness
construction, not the cost lower bound.

These packets establish finite cellular shapes needed to ask higher-form
questions. They do not identify the cochains with `B2/H3` or `C3/G4` fields,
make degree 62 a spacetime dimension, or supply gauge groups, quantization,
actions, or dynamics.


### Correspondence Boundary 2 → 3: Angular Deficit Does Not Force Tetrahedra

**State:** A 2-dimensional simplicial complex $K_2$ with weighted, oriented triangles.

**Standard geometry:** When triangles share a vertex, $\epsilon=2\pi-\sum_i\theta_i$ is intrinsic Gaussian curvature concentrated at that codimension-two hinge `[STANDARD — Regge 1961]`. Five unit equilateral triangles give $\epsilon=\pi/3$.

**Correction:** Nonzero deficit is not a consistency failure. It is a valid curved 2D Regge geometry, such as a cone point. Embedding or bending the triangles in three dimensions does not change their intrinsic angle sum, and a tetrahedron does not automatically absorb the deficit. The former integer-link "forcing" conjecture PL-GTOC-BB2 is therefore retired as the wrong target: discreteness of attainable angle sums does not imply that curvature requires a higher-dimensional carrier.

**DDA verdict:** No `Refused(NoLiftFound)` terminal is licensed by $\epsilon\ne0$ alone. A 3D carrier may be declared on terms for an independently declared 3D question, but it is not forced by this 2D observable.

**Candidate 3D branch:** If $K_3$ is separately declared, Regge curvature is concentrated on edges and the action has the standard form $S_3=\sum_e\epsilon_e l_e$.

**Status:** Standard Regge correspondence; no DDA dimensional-forcing theorem.


### Conditional Target 3 → 4: Four-Dimensional Regge Calculus

**Adopted branch:** Take $K_3$ to represent a three-dimensional spatial slice and separately declare a clock/order relating slices.

**Boundary:** A single spatial triangulation does not encode a history of spatial triangulations. That observation does not prove that DDA forces three spatial dimensions plus one time dimension. Lower-dimensional gravity, alternative history objects, and non-simplicial dynamics remain possible. No computed $\Phi_n$ or refusal theorem currently selects $K_4$.

**Candidate realization:** If the branch is declared on terms, 4-simplices connect tetrahedral boundary data and produce a four-dimensional Regge complex. Curvature is concentrated on triangles.

The standard Regge action is

$$S_R = \sum_{\text{triangles } t} \epsilon_t \cdot A_t$$

where $\epsilon_t$ is the deficit angle around triangle $t$ and $A_t$ is its area. The Regge equations $\frac{\partial S_R}{\partial l_i} = 0$ are the discrete Einstein equations `[STANDARD — Regge 1961]`.

**DDA status:** Four-dimensional Regge calculus is a standard target theory and an important bridge candidate. The bridge from Primitive Difference to its carrier, signature, action, and dynamics is open; this paper no longer claims that "static freezing" establishes the lift.


### Candidate Post-GR Branch A: Families and Sums over Geometries

**Starting point:** Suppose a four-dimensional Regge carrier and boundary data have been declared on terms. The same boundary can have many candidate bulk fillings.

**Candidate problem:** Selecting one filling does not compare all declared fillings, their equivalences, or their weights. A DDA treatment would need an explicitly declared family $\mathcal F(\Sigma_{\mathrm{in}},\Sigma_{\mathrm{out}})$, an equivalence relation, an evaluator, and a finite or convergent aggregation rule. Non-uniqueness alone is not yet a computed cohomology obstruction.

The familiar candidate expression is a state sum,

$$Z(\Sigma_{\mathrm{in}}, \Sigma_{\mathrm{out}})
= \sum_{K_4 \in \mathcal F(\Sigma_{\mathrm{in}},\Sigma_{\mathrm{out}})}
w(K_4).$$

Taking $w(K_4)=e^{iS_R[K_4]}$ is one physics-motivated declaration. CDT and spin-foam models are standard neighboring frameworks that sum over discrete configurations. Neither a state sum nor a family index is, by itself, a fifth spacetime dimension.

**DDA status:** Open. No $4\to5$ dimensional-forcing theorem is claimed. A future theorem must specify the family carrier, comparison cochains, evaluator, and repair or convergence certificate.


### Candidate Post-GR Branch B: Scale and Renormalization

**Starting point:** A regulated family of discrete models may depend on a cutoff or coarse-graining parameter $\Lambda$.

**Candidate problem:** Predictions should be compared across scale, and a continuum limit requires controlled transport of couplings and observables. This calls for a scale-indexed family

$$\Lambda \longmapsto (K_\Lambda,\,g_\Lambda,\,E_\Lambda,\,\Phi_\Lambda),$$

plus explicit coarse-graining maps and invariance or convergence criteria. The scale parameter is not an additional spacetime coordinate. Euclidean dynamical triangulations and asymptotic-safety calculations are standard neighboring programs; their phase structure and fixed-point tests do not establish a DDA lift.

**DDA status:** Open. This paper has neither a $5\to6$ theorem nor a proof that any GTOC residual diverges in the ultraviolet. A DDA/RG bridge would require functorial transport across scales and a certified residual whose vanishing characterizes the proposed fixed point.


### Higher-Cochain Branch: Gerbes, String Fields, and M-Theory Flux

The cochain ladder has another continuation that must not be confused with increasing spacetime dimension. Degree-two potentials with degree-three curvature are the natural discrete shape of gerbe and string $B$-field data ($B_2$ and $H_3=dB_2$). Degree-three potentials with degree-four flux similarly resemble the M-theory pair $C_3$ and $G_4=dC_3$.

These are **correspondence targets**, not outputs of Primitive Difference. The current DDA laws explain how a class can be detected at its successor degree, transported, or exactified by a genuinely new predecessor-side filler. They do not select a spacetime dimension, string spectrum, gauge group, action, compactification, or quantum dynamics. The separate [DDA Ascent Atlas](dda_ascent_atlas.md) records this branch and its missing bridges rung by rung.


§3 — The DDA Chain Summary

| Stage or branch | Declared problem | DDA operation | Result | Status |
|---|---|---|---|---|
| Primitive Difference | No comparison carrier | Declare a first cut on terms | A typed difference exists | ADOPTED primitive; not a creation event |
| $1 \to 1^{\to}$ | Edges lack declared causal precedence / chain orientation | Adopt succession | Directed succession chains become expressible (distinct from undirected incidence paths) | ADOPTED under Paper 1 |
| $1^{\to} \to 1_w^{\to}$ | Residual magnitude is unavailable | Declare witness multiplicity and $L^1$ aggregation | Additive finite weights | PROVEN under Paper 2 hypotheses |
| $C^1 \to C^2$ probe/repair | Hollow frustrated cycle | Declare face probe; then apply a separate cost-one edge update | $\Phi_1=1$, $\Gamma_2=1$ before repair; exact and closed after | MECHANIZED |
| $C^2 \to C^3$ probe/repair | Hollow tetrahedral boundary with one-face residual | Declare volume probe; then apply a separate cost-one face update | $\Phi_2=1$, $\Gamma_3=1$ before repair; exact and closed after | MECHANIZED |
| $C^3 \to C^4$ probe/repair | Hollow 4-simplex boundary with one-facet residual | Declare 4-cell probe; then apply a separate cost-one facet update | $\Phi_3=1$, $\Gamma_4=1$ before repair; exact and closed after | MECHANIZED |
| $C^4 \to C^5$ probe/repair | Hollow 5-simplex boundary with one-4-facet residual | Declare 5-cell probe; then apply a separate cost-one 4-facet update | $\Phi_4=1$, $\Gamma_5=1$ before repair; exact and closed after | MECHANIZED |
| $K_2 \to K_3$ physical correspondence | Nonzero 2D angular deficit | No forced operation follows | Intrinsic curved 2D geometry remains valid | OLD FORCING CLAIM REFUTED |
| $K_3 \to K_4$ | A 3D spatial carrier lacks a declared history | Separately declare history/signature/dynamics, then construct a Regge 4-complex | Candidate discrete GR carrier | CONDITIONAL CORRESPONDENCE |
| Post-GR family | Multiple fillings share boundary data | Declare a family, equivalence, evaluator, and state-sum rule | Comparison of geometries | OPEN; not a fifth dimension |
| Scale family | Predictions vary with cutoff | Declare coarse-graining transport and a convergence residual | RG comparison | OPEN; not a sixth dimension |
| Higher cochains beyond $C^4$ | Higher gluing/flux data are declared | Continue $C^4\to C^5\to\cdots$ | Higher-form candidate carriers | GENERIC PREDICATE, ADDITIVE COHOMOLOGY, AND UNIT-OPEN COST LAW MECHANIZED; finite Lean packet through $C^5$ and Rust unit family through degree 62; physical bridges open |


§4 — The Regge-GTOC Dictionary

| GTOC concept | Mathematical or physical neighbor | Verified role |
|---|---|---|
| Declared cut ($\delta 0$) | Edge/primitive relation | Supplies comparison data, not a metric by itself |
| Material succession ($\delta 1$) | Directed graph | Adopted causal precedence and chain-orientation bookkeeping (beyond undirected paths) |
| $L^1$ multiplicity norm ($\delta 2$) | Additive edge/chain weight | Certified finite aggregation under stated hypotheses |
| Cycle frustration ($H^1\neq0$) | Sign or holonomy obstruction | Quotient residual not removable by old gauges |
| Successor-side probe | Declare the next coboundary/cell evaluator | Can expose an open defect; does not enlarge the old exact image |
| Predecessor-side exactifying lift | Add a genuinely new filler | Can make a named residual exact |
| Licensed residual update | Change the cochain itself | Can repair a finite witness when its cost and policy are explicit |
| Faithful cochain transport | Passive representation change | Preserves open defects; cannot count as repair |
| 2D angular deficit | Gaussian curvature at a vertex | Valid intrinsic 2D curvature; no 3D forcing |
| 3D angular deficit | Regge curvature at an edge | Standard 3D Regge correspondence |
| 4D angular deficit | Regge curvature at a triangle | Standard 4D Regge correspondence; Einstein dynamics require the action |
| `NoLiftFound` | Exhausted declared repair search | Licensed only with a finite search space or separate impossibility theorem |
| Family of fillings | State-sum/path-integral neighbor | Parameter family, not an extra spacetime dimension |
| Scale-indexed family | Renormalization-group neighbor | Coarse-graining parameter, not an extra spacetime dimension |
| $B_2/H_3$ and $C_3/G_4$ | String/M-theory higher-form data | Correspondence targets for higher cochains only |


§5 — Tests, Refutations, and Limits

Earlier versions proposed a forced dimensional chain. No rung in that dimensional-forcing chain is established: a nonzero angular deficit is valid intrinsic two-dimensional curvature (so 2D curvature does not force a 3D carrier), and higher cochain degrees, filling families, and scale parameters do not force higher spacetime dimensions. Those forcing claims are retired rather than weakened.

The surviving research program is falsifiable through explicit bridge obligations:

1. The degree-parametric cochain laws must continue to compile using only standard Lean core axioms (with no custom project axioms): exact implies closed, open implies non-exact, LGGR implies evaluator-family incompleteness and non-exactness, faithful transport preserves openness, survivor transport requires exact reflection, and exactifying an open residual forces a nonfaithful old successor diagnostic.
2. Every proposed finite lift must report both diagnostics: what the successor probe detects and what predecessor-side repair or residual update makes exact. The triangle, tetrahedral, 4-simplex, and 5-simplex certificates are the regression cases; the all-degree unit-open theorem is the shared repair-cost lower bound.
3. A general cell-attachment theorem must characterize when pullback/restriction creates, preserves, or destroys cohomology classes. Until then, "add a higher cell" is not a repair theorem.
4. A Primitive-Difference-to-Regge bridge must explicitly construct dimension, signature, edge-length data, deficit angles, action, and dynamics. Without those maps, GR remains a target correspondence.
5. Post-GR family and scale branches need declared carriers, equivalences, cochain transports, evaluators, and convergence certificates. A parameter may not be relabeled as a physical dimension.
6. Finite $C^2/C^3/C^4/C^5$ witnesses and an all-degree additive cohomology object now exist, but string and M-theory correspondences still require differential-cohomology realization maps, gauge data, quantization, actions, and dynamics. Cochain degree alone may not be used to infer physical spectrum or spacetime dimension.

Any physical identification that lacks its bridge stays `OPEN` or `INTERPRETIVE`; the generic DDA algebra does not promote it.


§6 — Topological Obstructions and the Fermion Sign Problem

Finite sign-cochain instances are useful regression tests for DDA diagnosis because gauge repair, loop holonomy, and residual cost can be computed exactly. The three-edge witness below is not a reduction of the general fermion sign problem and does not solve it.

Within this narrow model, a sign obstruction is represented by the interaction between an **$L^1$ weight sector** and a **$\mathbb{Z}_2$ sign cochain**:

### 6.1 The Core Obstruction: Sign Frustration at $\delta 3$

In this finite sign-cochain model, sign frustration is represented as topological frustration on a discrete carrier complex:

* **The Complex:** On a lattice, transitions between states are represented as oriented edges (1-simplices).
* **The Sign Cochain:** The fermions introduce a sign cochain $h \in C^1(G; \mathbb{Z}_2)$ representing the anticommutation relations.
* **The Obstruction:** If the product of signs around a closed loop (a cycle) is $-1$, the loop is frustrated. This frustration represents a non-zero $Q^1$ cohomology obstruction:
  $$[h] \neq 0 \in H^1(G; \mathbb{Z}_2)$$
  Because the class is non-zero, no local gauge (a Marshall sign rule) in $\operatorname{im} d^0$ makes all transition weights positive.

### 6.2 The Refusal Gate on Flat Simulations

* In standard Monte Carlo algorithms, a non-zero sign class can cause severe signal-to-noise cancellation in $Z=\sum_i w_i\operatorname{sign}(i)$.
* A GTOC refusal is licensed only after the carrier, gauge family, evaluator, tolerance, and repair search have been declared. A certificate with $\Phi_1>0$ can then reject a claim of sign-free exactness inside that scope.
* This diagnosis does not make the underlying $L^1$ weights invalid, and it does not by itself establish hardness or invalidate every estimator.

### 6.3 Detection and Licensed Repair

A successor-side face injection can expose sign holonomy through $\Gamma_2$, but it leaves the old gauge image unchanged. It therefore cannot, by itself, turn a non-exact sign cochain into an exact one. A resolution must name a residual update, a genuinely new predecessor-side filler, a non-faithful quotient, or a changed evaluator, and then certify the new $\Phi/\Gamma$ values.

* **Meron-cluster algorithms:** The meron-cluster method is a standard specialized sign-problem construction `[STANDARD — Chandrasekharan & Wiese, "Meron-cluster solution of fermion sign problems," Phys. Rev. Lett. 83, 3116 (1999)]`. Treating its cluster cancellation as DDA requires an explicit map from cluster sectors to cochains and a certificate showing exactly which residual is removed. Cell injection is not assumed.
* **Bosonization and representation changes:** These can change variables, carrier, evaluator, or quotient. The mechanized faithful-transport theorem shows that a passive injective cochain re-encoding cannot erase an open defect. Any claimed repair must identify the non-faithful step or the added repair freedom.

No general fermion sign problem is solved here. The triangle theorem is a finite detection-and-repair regression witness only.

### 6.4 The Real Complexity Limit

For a declared finite graph, testing whether a sign cochain is a coboundary is polynomial-time $\mathbb{Z}_2$ linear algebra `[STANDARD]`. That narrow test must not be confused with curing a generic fermionic Monte Carlo sign problem, whose generic removal is computationally hard `[STANDARD — Troyer & Wiese, "Computational complexity and fundamental limitations to fermionic quantum Monte Carlo simulations," Phys. Rev. Lett. 94, 170201 (2005)]`. Any claim that an "optimal DDA lift" is itself NP-hard still needs a dedicated reduction and remains `[INTERPRETIVE]`.


Changelog

**Version Note: v4.2 (2026-07-16)** — Proved the coefficient-independent all-degree
  unit-open cost-one theorem under a zero-separating natural weight. The
  uniform simplex obligation is now specifically the incidence identity and
  open unit-witness construction, not a new finite distance enumeration.

**Version Note: v4.1 (2026-07-16)** — Proved evaluator-refinement monotonicity and
  split cochain-embedding invariance for exact, closed, open, and survivor
  status. These are partial cell-attachment/EPK variance results; arbitrary
  non-split attachments and actual Cech/Postnikov towers remain open.

**Version Note: v4.0 (2026-07-16)** — Added all-degree additive quotient cohomology,
  evaluator-completeness and exactification-fidelity laws, a structural
  5-simplex `C4 -> C5` Lean certificate, and the finite-`F2` Rust degree tower
  with a tested degree-62 unit packet. No cochain degree was promoted to a
  physical dimension; all GR, string, M-theory, and post-GR bridges remain
  open.

**Version Note: v3.1 (2026-07-16)** — Extended the exact finite ascent through `C4`:
  added tetrahedral `C2 -> C3` and 4-simplex `C3 -> C4` detect/non-exact/repair
  packets with `Phi2=Phi3=1`, updated the atlas and theorem ladder, and retained
  all higher-gauge, string, M-theory, Regge, and spacetime identifications as
  open realization bridges.

**Version Note: v3.0 (2026-07-16)** — Rebuilt the ascent around a degree-parametric cochain kernel. Split successor-side detection from predecessor-side exactification; mechanized the generic laws and the frustrated-triangle detect-then-repair certificate; retired the false claim that face attachment alone makes the sign class exact; refuted the claim that intrinsic 2D angular deficit forces a 3D lift; replaced literal post-GR fifth/sixth dimensions with typed family and scale branches; and added a separate higher-cochain atlas for gerbes, string $B_2/H_3$, M-theory $C_3/G_4$, and open bridge obligations. No physical theory is claimed as derived.

**Version Note: v2.1-adv +review (2026-07-16)** — External review fixes (PR #1029): the Lift 1w→2 obstruction paragraph now states the correct evaluation mechanism on the 1-dimensional carrier — $C^2 = 0$ so $\delta^1$ is trivial pre-lift; frustration is detected by holonomy pairing with the loop, with $H^1 = C^1/\operatorname{im}\delta^0$ on the graph, and the face-wise $\delta^1$ test available only after the 2-simplex injection (matches the worked example, which already used holonomy). Claim Ledger BB-C4/BB-C5 transition labels fixed to the paper's notation.
**Version Note: v2.1-adv (2026-07-16)** — Adversary pass (stage 2), patches applied in-place: fixed the **Requires mis-pointer** — the `Refused(NoLiftFound)` refusal machinery is *published* paper 008 (Conditional Lift Descent) + ENC-0551 + `omega_lifts`/`omega_types`, **not** the tower's `papers/coda_q` (the phrase "Refusal Calculus" occurs nowhere in the tower papers); verified and filled all five external citations (Regge 1961 → Il Nuovo Cimento 19, 558–571; Troyer–Wiese → PRL 94, 170201 (2005); Bombelli–Lee–Meyer–Sorkin → PRL 59, 521–524 (1987); Chandrasekharan–Wiese → PRL 83, 3116 (1999); Weinberg 1979 → Einstein Centenary Survey, 790–831), removing every `[VERIFY]` tag; tightened the Interpretive-gradient sentence — δ1's lift is **adopted-and-declared** (M3), not derived, matching BB-C4. No hedge weakened; no scope widened.
**Version Note: v2.1 (2026-07-16)** — Improver hygiene pass (Stage 1 of the paper pipeline). Added §0 (why-care, related work, notation pointer); added the frustrated-triangle worked example with $\Phi_1 = 1$ by enumeration and the five-triangle deficit instance $\epsilon = \pi/3$; fixed the 2D hinge to the **vertex** (codimension-2), matching the §4 dictionary; narrowed the 2→3 flat-repair forcing claim to the integer-weighted form and typed it `[CONJECTURE]` (PL-GTOC-BB2); retitled M3 to its current Paper-1 name (Acyclic-Incidence Admission, adopted); demoted "THIS IS GENERAL RELATIVITY" to the typed standard identification; added the Lift 4→5 honesty note (the literal 5-complex is this paper's device, not CDT/spin-foam literature); softened the 5→6 triangulation-growth claim; typed the FSP complexity claims (poly-time $[h]=0$ vs Troyer–Wiese hardness vs the interpretive DDA-optimization gloss); added the Genesis-Bias scope fence at Lift 0→1; inline claim tags throughout. No scope widened; several claims narrowed. Companion Claim Ledger created; obligations PL-GTOC-BB1..BB3 logged in `research/encyclopedia/proof_ledger_20260716.md`.
**Version Note: v2 (2026-07-16)** — rewrite: obstruction-driven DDA chain.

<!-- LIBRARY_SHELF_BEGIN -->

Research library shelf (external candidates)

**Date:** 2026-07-26  
**AuthorityEffect:** None  

Curated Filter–Select–Read shelf after library enrichment/reindex (12,581 LIB entries; see `runs/library/thin_dedupe_receipt.json`).  
Full table: [`_support/library_shelf.md`](_support/library_shelf.md)  
Indexes: `omega_engine/research/library/domain_index.yaml`, `concept_index.yaml`.

Top shelf IDs: `LIB-000051`, `LIB-000060`, `LIB-000101`, `LIB-000108`, `LIB-000177`, `LIB-000199`, `LIB-000220`, `LIB-000228` …

Literature comparison is Algorithm Prime step 12 only — no GlobalGreen.
<!-- LIBRARY_SHELF_END -->

<!-- claim-id-body-index:begin -->

Claim-ID body index (packaging)

| ID | Home |
|---|---|
| `BB-C1` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C2` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C3` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C4` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C5` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C6` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C7` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C8` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C9` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C10` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C11` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C12` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C13` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C14` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C15` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C16` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C17` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C18` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C19` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C20` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C21` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C22` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C23` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C24` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C25` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C26` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C27` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C28` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C29` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C30` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C31` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-C32` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-U1` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-U2` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-U3` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-U4` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-U5` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-U6` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-U7` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-U8` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-U9` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |
| `BB-U10` | sibling `big_bang_and_the_gtoc_universe_claim_ledger.md` |

<!-- claim-id-body-index:end -->
