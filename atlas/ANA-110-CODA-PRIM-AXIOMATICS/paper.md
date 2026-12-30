# Primitive Axiomatics of Finite Obstruction Calculus

## Subtitle

Evaluation Preorders, Quotient Residuals, Closure Charge, and Observer-Selected Geometry

**Author:** Jeremy H. Carroll

**Date:** 2026-09-21

**Version:** v2.10.0 Pre-Print

**Lexicon Root Typing:** In the canonical CODA two-root ontology, Root W designates the Genesis admission kernel $K = (X, R, \operatorname{Irr}(R))$ with designated witness $d = (a, b, w : R(a, b))$, capturing primitive difference as an admitted, unentailed non-identification. In strict contrast, Paper A's cochain complex and defect spaces are typed exclusively as **Root P** (the evaluation kernel and quotient defect $Q^1 = C^1 / \operatorname{im}(d_0)$). Root P evaluates inconsistency across local comparisons; it is an evaluation readout, not the admission origin, and Root P is never conflated with Root W.
**Status:** candidate republication v2.10.0 (v2.10 release remediation: S6 morphism invariant audit and 432 retraction, quantum principal minors PSD and Schatten-1 trace distance remediation, concrete 6-vertex RP^2 torsion witness deposit, Lean-backed scope alignment)
**Publication note:** This version is a corrected finite axiomatics republication. The finite degree-1 core is EMBED-strength and Lean-backed; Conditional Reflection remains conjectural pending the initiality-to-reflection lemma.
**Authority:** none conferred by the obstruction diagnostics (Φ₁, Γ₂, R_cl) alone; this document supplies foundational vocabulary, not authority (see §0.2 A9, §2.3, §2.4, and the Boundary fences in [paper_claim_ledger.md](paper_claim_ledger.md))
**Branch material:** quarantined into supplementary notes
**Main claim:** obstruction is quotient residual; closure failure is d₁-charge; measured magnitude is observer-selected

## Abstract

For a finite directed evaluation carrier with a chosen 2-truncated cochain complex and a scalar observer gauge, every observed edge inconsistency carries a quotient residual class, a closure charge, and a bounded obstruction signature $(\Phi_1,\Gamma_2,R_{cl})$. This paper states the primitive axiomatics for finite obstruction calculus and separates proved structure from observer-dependent assumptions. Local comparison is modeled by an evaluation relation whose reflexive-transitive closure is an **Evaluation Preorder**. Pairwise inconsistency over a chosen simplicial carrier gives a finite cochain complex, quotient residual space, and descended closure map. The core diagnostic is the obstruction signature $(\Phi_1,\Gamma_2,R_{cl})$: $\Phi_1$ measures quotient residual mass, $\Gamma_2$ measures $d_1$ closure charge, and $R_{cl}$ records their ratio. Metric magnitude is not universal; it is selected by the observer's scalar gauges, aggregation law, and compatible transformation monoid. The primary foundation (§1.0–§1.10) is developed for finite scalar carriers, while Section 2 develops exact finite extensions: higher-degree cochains (§2.0), discrete gauge physics (§2.1), and finite quantum obstruction calculus (§2.2).

---

Why a researcher should care
----------------------------

Finite evaluation systems often produce local comparisons that cannot be globally reconciled — constraint solvers, distributed logs, model-evaluation traces, sensor networks, proof-search attempts, and multi-agent review pipelines all have this shape. This paper gives a finite diagnostic for that failure: the quotient $Q^1=C^1/\operatorname{im}(d_0)$ separates inconsistency removable by local reference changes from irreducible residual obstruction, while $\kappa^1([h])=d_1h$ separates closed residual obstruction from active closure failure. The payoff is a replayable three-way classification of any observed inconsistency — removable gauge, closed obstruction, or non-closed rupture. (The full boundary of what is *not* claimed is detailed in §2.3, Adversarial Boundary Adjudication, and §2.4, Summary of Claims.)

§0.0 — Related Work and Positioning
-----------------------------------

This paper sits closest to six existing bodies of work; the references below are background anchors, not claims of direct dependence unless explicitly stated:

1. **Classical cohomology and obstruction theory** (Hatcher; Mac Lane) supply the standard cochain, coboundary, quotient, and cohomology background. This paper differs by using only a declared finite $(0,1,2)$-truncated carrier and by treating the quotient residual as an evaluation diagnostic rather than a full topological classification.
2. **Convex duality and finite linear programming** (Rockafellar) underlie the finite $\ell^1/\ell^\infty$ primal–dual certificate; here the dual witness is attached to obstruction detection over a finite evaluation graph.
3. **Functional-equation / aggregation theory** (Aczél) constrains associative aggregation laws; this paper uses those constraints only to type *when* additive $\ell^1$ aggregation is justified, never to claim $\ell^1$ universally.
4. **Sheaf-theoretic contextuality** (Abramsky & Brandenburger) is a near neighbor: both study local data that may fail to glue globally. This paper differs by focusing on scalar observer gauges, quotient-residual magnitude, and $d_1$-closure charge on a chosen finite carrier.
5. **Persistent homology / topological data analysis** (Edelsbrunner & Harer) likewise extracts finite algebraic signatures from combinatorial carriers; this paper diagnoses evaluation inconsistency through $C^1/\operatorname{im}(d_0)$ and $d_1$-closure rather than tracking homology across a filtration.
6. **Matroid rank** (Oxley) grounds the witness-rank language, used here only for finite families of exposed context residuals, not as a replacement for the quotient obstruction theory.

---

§0.1 — Canonical Gap Disposition for Papers 000-020
---------------------------------------------------

This paper is the finite obstruction foundation. It does not claim to contain
the full transport, authority, continuum, or multi-agent composition tower. The
seven cross-paper gaps are therefore disposed as follows.

| Gap | Paper 000 disposition |
| --- | --- |
| Functorial transport coherence | Out of scope for Paper 000; belongs to CODA-MUR/GTLA transport. Paper 000 does not certify multi-step representation changes without $\chi$-coherence. |
| Bounded nerve / Dold-Kan | In scope as a correction: Paper 000 uses a chosen finite nerve/simplicial thickening and its 2-truncated cochain carrier, not a direct identification of $N(P)$ with $\mathsf{DK}(A_\bullet)$. |
| Evaluator gluing defect $\Delta_E$ | Out of scope for Paper 000; belongs to Paper 020 and the higher-degree $Q^2/H^2$ composition layer. |
| Higher-degree obstructions $Q^n$ | Core sections (§1.0–§1.10) define the degree-1 foundation. Section 2.0 develops finite higher-degree cochain extensions ($Q^k, H^k$) on declared finite simplicial complexes, while dynamic higher composition towers belong to companion papers. |
| Infinite-dimensional Banach duality | In scope as a boundary: finite LP duality gives a maximum; Banach/continuum regimes require separated quotients, suprema, and $\varepsilon$-witnesses. |
| Grammar cardinality / observer resolution | In scope as an observer bound; added below as a finite grammar resolution theorem. |
| Role non-impersonation / global coordination | Out of scope for Paper 000; belongs to GTLA. Paper 000 produces obstruction evidence, not authority or role-coordination guarantees. |

Thus Paper 000's narrow claim is:

```text
finite chosen carrier + cochain boundary + separated quotient + observer gauge
=> degree-1 quotient residual and closure-charge diagnostics.
```

Everything requiring transport pentagons, Kleisli authority, role
non-impersonation, continuum finite shadows, or composition-level gluing
cohomology is imported only by later tower papers.

## Falsifiability

A proposed application of this calculus fails if it cannot specify: a finite carrier; declared $d_0, d_1$ with $d_1 d_0 = 0$; a scalar observer gauge or separated quotient norm; and a replayable computation of $(\Phi_1, \Gamma_2, R_{cl})$. Furthermore, two implementations using the *same* declared carrier and gauge must return the *same* signature; any divergence falsifies an implementation or an undeclared assumption.

## Notation

| Symbol | Meaning |
| --- | --- |
| $P=(V,E)$ | finite directed evaluation carrier |
| $C^0, C^1, C^2$ | finite cochain spaces (degrees 0,1,2) |
| $d_0, d_1$ | declared coboundary maps, with $d_1 d_0 = 0$ |
| $Q^1$ | quotient residual space $C^1/\operatorname{im}(d_0)$ |
| $H^1$ | $\ker(\kappa^1)$ — closed residual (cohomology) |
| $\kappa^1$ | descended closure map $[h]\mapsto d_1 h$ |
| $\Phi_1$ | quotient residual mass $\inf_\alpha\lVert h+d_0\alpha\rVert_1$ |
| $\Gamma_2$ | closure-failure mass $\lVert d_1 h\rVert_1$ |
| $R_{cl}$ | closure ratio $\Gamma_2/\Phi_1$ |
| $\mathcal O$ | an observer quotient map on $Q^1$ |
| $\mathfrak O$ | a declared finite observer family |
| $K=(V,\Sigma)$ | finite abstract simplicial complex |
| $C_k(K), C^k(K)$ | finite chain and cochain spaces of degree $k$ |
| $\partial_k, \delta^k$ | simplicial boundary and coboundary operators |
| $Q^k, \kappa^k$ | degree-$k$ quotient residual space and descended closure map |
| $(\Phi_k,\Gamma_{k+1},R_{cl}^{(k)})$ | degree-$k$ obstruction signature and closure ratio |
| $d_0^*$ | discrete divergence adjoint operator |
| $\mathcal{M}_{\text{gauge}}$ | physical gauge orbit space $C^1/\operatorname{im}(d_0)$ |
| $\mathcal{A}_v, \mathcal{S}(\mathcal{H}_v)$ | local matrix algebra $M_{d_v}(\mathbb{C})$ and density state space |
| $[\omega] \in H^2(G; U(1))$ | quantum phase 2-cocycle obstruction to linear lifting |
| $\|\cdot\|_1$ | Schatten-1 (trace) norm $\operatorname{Tr}\lvert A\rvert$ on matrix algebras |
| $P_\rho^{\|\cdot\|_1}(L)$ | trace-norm oblique projection |
| $W$ | dual witness certificate matrix in $\partial\|\cdot\|_1(Q)$ |
| $\mathcal{E}$ | completely positive trace-preserving (CPTP) quantum channel |

The deposited $\Gamma_2$ in this table is raw closure, $\lVert d_1 h\rVert_1$. ANA-108 uses the same printed symbol for repaired closure, $\min_u\lVert d_1 x+a_2 u\rVert_1$. Zero repaired closure means an admitted second-stage repair cancels the next defect. It does not mean $d_1 x=0$. The two quantities are not renamed to one symbol. On $C^0=0$, $C^1=C^2=\mathbb Q$, $d_0=0$, $d_1=I$, $a_2=I$, and $x=1$, the first-stage residual is $1$, raw closure is $1$, and repaired closure is $0$. This paper's label for raw closure $1$ is ActiveClosureFailure. ANA-108's label for the same terms is CoherentResidual. `Aleph.ResidualDistance.gammaRepair_le_gammaRaw` is an integer-list comparison under its hypotheses. It is not an identification of the two closure diagnostics. The deposited PDF and TeX are unchanged.

---

§0.2 — Standing Assumptions and Scope (Reader's Map)
----------------------------------------------------

This section consolidates, near the front, the hypotheses and scope boundaries that the rest of the paper develops in place. It introduces no new commitment: each assumption is established where cited, and the per-result status of every theorem is tabulated in the **Claim-Type Ledger** (§2.4), with the full boundary of non-claims in **Adversarial Boundary Adjudication** (§2.3) and `the Boundary fences in [paper_claim_ledger.md](paper_claim_ledger.md)`.

GTOC implementation role:
Paper 000 supplies the finite degree-1 obstruction window once a regime declares:
(C⁰,C¹,C²,d₀,d₁), d₁d₀=0, a quotient relation, and an observer gauge.

It implements:

* exact repair: [h]=0 in Q¹;
* closed survivor: [h]≠0 and d₁h=0;
* active closure failure: d₁h≠0;
* quotient mass: Φ₁;
* closure mass: Γ₂;
* closure ratio: R_cl when defined.

It does not implement:

* degree-shift invariance GTOC-2;
* per-defect multi-claim routing GTOC-6;
* DDA operation legality GTOC-4;
* lift-license policy GTOC-3;
* terminal-policy and human-promotion separation GTOC-5;
* Q/continuum admission.

GTLA implementation boundary:
Paper 000 can supply obstruction evidence to a GTLA packet. It does not supply ContractAuthority by itself.

For any bounded authority-bearing decision, the checked packet still requires:

* specification identity;
* detector/profile adequacy;
* replayable parser/realizer;
* terminal-policy checker;
* evidence ceiling;
* exact replay or typed refusal;
* IsAuth guard.
* an external authenticated human decision scoped to those checked receipts.

A zero quotient class is evidence for exactness inside the declared obstruction regime. It is not semantic truth or authority. Checked terminal routing remains non-authoritative, and any bounded authority promotion requires a separate authenticated human decision over the checked receipts.

Detector adequacy warning:
A replayable detector/profile is not automatically adequate for a claim. A collapsing detector can make every profile exact. Any authority-bearing GTLA use of this paper must supply a DetectorAdequacy certificate naming the protected distinctions, adversarial cases, and known blind spots for the declared claim scope.

**What this paper establishes in this finite setting (narrowest statement).** For a declared finite 2-truncated cochain carrier $C^0\xrightarrow{d_0}C^1\xrightarrow{d_1}C^2$ with $d_1 d_0 = 0$ and a separated, observer-selected quotient norm, an observed inconsistency $h\in C^1$ determines a quotient residual class $[h]\in Q^1=C^1/\operatorname{im}(d_0)$, a descended closure charge $\kappa^1([h])=d_1 h$, and a diagnostic signature $(\Phi_1,\Gamma_2,R_{cl})$: $\Phi_1$ measures distance from exact repair, $\Gamma_2$ measures non-closure, and $R_{cl}$ records closure charge per unit residual mass (defined for nonzero residual classes, $\Phi_1>0$). Additive $\ell^1$ aggregation and dual $\ell^\infty$ witnesses are valid only under declared finite observer assumptions, not universally.

**Public status sentence.** This paper's finite degree-1 core is EMBED-strength and Lean-backed. The compiled Lean files formalize the triangle replay, $\kappa^1$ well-definedness, the exact-sequence sector split, closure-ratio bound, observer passivity, finite observer-family order, and grammar cardinality bound. No derived-category, ISO, EQUIV, ADJOINT, higher-cohomology, Gromov-seminorm, or cup-product upgrade is claimed here.

**What this paper does not claim.** It does not select a universal norm, derive physics/quantum mechanics/authority, or extend to infinite-dimensional or multi-step composition regimes without the separately declared hypotheses. See §2.3 and the Boundary fences in [paper_claim_ledger.md](paper_claim_ledger.md) for the complete list.

**Primitive Difference and Evaluation Kernel Contract (pre-physical vocabulary).** In the CODA two-root architecture, "primitive difference" strictly designates Root W: the admitted irreflexive relation $K = (X, R, \operatorname{Irr}(R))$ with designated witness $d = (a, b, w : R(a, b))$, representing an unentailed admission boundary. In contrast, Paper A's cochain calculus operates strictly as Root P: the evaluation kernel and quotient defect $Q^1 = C^1 / \operatorname{im}(d_0)$ diagnosing local comparisons on declared carriers. Root P is an evaluation readout, not the admission origin. A symbol such as $D(x,y)=y-x$ or $d_0\alpha$ is admissible only after declaring: the carrier or site set being compared; the orientation/comparison maps; the codomain or edge stalk; the admissible repair class; the closure witness $d_1d_0=0$ when quotient closure is used; the observer gauge/norm that turns a residual into a number; and the terminal-policy boundary that checks any non-authoritative routing label. Root P and Root W are never conflated.

**Formal-core certification boundary.** The run_004 synthesis establishes the finite directed-graph corpus into a 2-truncated degree-1 cochain carrier at EMBED strength, with Lean-backed kernel lemmas for the listed finite results. It does not establish a derived-category equivalence, ISO/EQUIV/ADJOINT upgrade, universal norm, higher-cohomology tower, cup product, Gromov-seminorm structure, global transport coherence, or authority functor. Those are higher-layer obligations, not hidden assumptions of the finite core.

**Standing Assumptions for the core results.** Unless a result explicitly relaxes one, the degree-1 diagnostics are stated under:

| | Assumption | Established in |
| --- | --- | --- |
| A0 | The carrier is finite. | front matter; §0.1 falsifiability |
| A1 | A coefficient field/ring $R$ is declared. | §1.2 (simplicial route) |
| A2 | A 2-truncated cochain carrier $C^0\to C^1\to C^2$ is declared. | §1.2–§1.3 |
| A3 | $d_1 d_0 = 0$ holds — by construction in the simplicial route, or as a required certificate for an arbitrary declared carrier. | §1.3 |
| A4 | $Q^1$ is finite-dimensional or its quotient is separated. | §1.3 quotient-norm convention |
| A5 | The norm/gauge used for $\Phi_1$ is declared (observer gauge $J$). | §1.3 |
| A6 | $\Gamma_2$ uses the fixed $\ell^1$ norm on $C^2$ (the $(J\to1)$ operator-norm convention of Theorem E); the paper does not provide a selectable $C^2$ gauge family. | §1.3 |
| A7 | A minimizer $f^*$ is used only when attainment is proved; otherwise the object is the infimum. | §1.3; §1.6 |
| A8 | Observer maps are repair-compatible quotient maps of $Q^1$. | §1.7 |
| A9 | No authority follows from $\Phi_1$, $\Gamma_2$, or $R_{cl}$ alone. | front matter; §0.1 |

---

## 1.0 — Carrier-General Defect Systems

### Definitions

The primitive scalar base model defines the local defect between two scalar observations as $D(x, y) := y - x$. In this paper, that formula is the scalar instance of **primitive difference**: a typed, oriented, edge-local comparison under declared carrier, comparison, repair, gauge, and terminal-policy boundaries. It is not a universal metaphysical primitive, not a metric until a gauge is declared, and not an authority signal.

The calculus generalizes beyond this scalar base to a wider class of carriers.

A generic evaluative network is modeled by a **Carrier-General Defect System**:

* A carrier space $K$ assigning local state spaces $\mathcal{F}(v)$
* Evaluative mapping comparisons $r_{b,a} : \mathcal{F}(b) \to \mathcal{F}(a)$
* An edge-local defect datum $\delta_e(s) \in D_e$
* A faithful local measurement gauge $j_e : D_e \to \mathbb{R}_{\ge 0}$

The primitive scalar baseline is recovered when the following restrictions are imposed:

1. **Antisymmetry:** $D(x,y) = -D(y,x)$
2. **Linearity:** $D(x,y) + D(y,z) = D(x,z)$
3. **Faithfulness:** $D(x,y) = 0 \iff x=y$
4. **Scalar measurement:** the measurement gauge is scalar-valued in $\mathbb{R}$.

> **Correction:** The theory is carrier-general at the level of defects, but **scalar-valued** at the level of measurement ($j_e : D_e \to \mathbb{R}_{\ge 0}$). Without the scalar evaluation metric, the magnitude quotient metric $\Phi_1$ is undefined.

> **Status:** CONDITIONAL GENERALIZATION. The exact-sequence formalism extends to any compatible carrier with edge-local defects and scalar-valued gauges. The scalar $\mathbb{R}$ model is the base example, not a proof that all physical or computational carriers reduce to scalar differences.
>
> **[PROVEN, CONDITIONAL] Proposition — Scalar Specialization of the Carrier-General Defect System.** Under the scalar specialization of the carrier-general system, we recover the primitive scalar defect system $D(x, y) = y - x$ as a special case.
>
> *Proof.* Let the stalks be $\mathcal F(v) = \mathbb R$ and comparison maps be the identity $r_{b,a} = \operatorname{id}_{\mathbb R}$. Then for any edge $e = (a \to b)$, the general edge defect formula:
> $$\delta_e(s) = r_{b,a}(s_b) - s_a$$
> specializes exactly to the scalar defect:
> $$\delta_e(s) = s_b - s_a = D(s_a, s_b).$$
> The properties of subtraction in $\mathbb R$ guarantee:
>
> 1. *Antisymmetry:* $D(x,y) = y - x = -(x - y) = -D(y,x)$.
> 2. *Linearity:* $D(x,y) + D(y,z) = (y-x) + (z-y) = z - x = D(x,z)$.
> 3. *Faithfulness:* $D(x,y) = 0 \iff y - x = 0 \iff x = y$.
> Thus, the scalar system is a valid instantiation of the carrier-general defect system. $\square$

---

## §1.1 — The Trace Instrumentation Bridge

Abstract categorical undecidability generating a discrete paradox (producing $\bot$) is disconnected from a continuous scalar defect. We do not claim a full "Ghost Functor" mapping abstract undecidability globally into metric coefficients. Instead, we establish a **Trace Instrumentation Bridge** mapping finitely accumulated partial evaluation histories into directed metric obstruction boundaries.

1. **Finite Trace Extraction:** Let $\tau$ be a finitely recorded trace of partial evaluation attempts defined by evaluation states $V$, traversed dependency edges $E$, and an **externally defined** cost signal scoring success/failure: $\omega_\tau(x \to y) = \text{cost}(\text{eval}(y) \text{ rel } \text{eval}(x))$. Note carefully that the functional cost scoring structure sits as an injected boundary explicit relation outside the generated derived geometry.
2. **Trace Instrumentation Map:** The map $\mathcal{L}_{\text{trace}}(\tau) = (P_\tau, \omega_\tau)$ constructs the graph representing what the evaluator attempted.
3. **[PROVEN, CONDITIONAL] Lemma (Positive Residual for a Non-Exact Finite Trace):** Given a finite observed trace $\tau$ containing a closed dependency loop whose edge costs cannot be exactly resolved ($\omega_\tau \notin \text{im}(d_0)$) in a finite/separated quotient with faithful norm, the induced obstruction carrier certifies an isolated positive defect $\Phi_1(P_\tau, \omega_\tau) > 0$.
4. **[INTERPRETIVE] Bridge (Trace Instrumentation):** Finite traces of partial self-evaluation can be encoded as directed obstruction carriers. The "Lawvere shadow" naming is an instrumentation analogy, not a derivation of metric obstruction from categorical undecidability.

The metric does not score "the truth value of a paradox". Rather, when a system generates an evaluative loop incapable of syntactic exact closure, evaluating the trace network measures the *structural trace inconsistency*.

> **Status:** PROVEN LEMMA & INSTRUMENTATION BRIDGE. The linear-algebra fact is provable; the trace instrumentation bridge is an interpretive model choice. Finite traces of partial self-evaluation can be encoded as directed obstruction carriers. When such traces record non-exact cyclic inconsistency, the quotient norm $\Phi_1$ captures the irreducible residual. Thus $\Phi_1$ measures the metric shadow of a recorded evaluation failure, not abstract undecidability itself.

---

## 1.2 — Evaluation Preorder Emergence

### Forcing Chain

Observation is local. Not all pairs of states are directly comparable. Modeling observed comparability as a relation and closing under identity and composable paths gives:

```text
localization of observation
    → dependency relation 
    → reflexivity + transitivity 
    → Evaluation Preorder (after reflexive-transitive closure)
    → finite directed graph P = (V, E)
```

**Correction on Poset Strictness:**
These cyclic boundaries evaluate to positive residual $\Phi_1 > 0$ and represent stable irreducible residuals, rather than a contradiction of the graph grammar.

**[STANDARD; proved for self-containment] Proposition — Evaluation Preorder Construction.** Local directed comparability induces a reflexive-transitive evaluation preorder.

*Proof.* Let $V$ be the set of observation states, and let $R \subseteq V \times V$ be the relation of directly observed comparison. Define $R^*$ to be the reflexive-transitive closure of $R$.

1. *Reflexivity:* For every state $x \in V$, the closure operation ensures $(x, x) \in R^*$ by appending the identity relation. Hence, $x R^* x$.
2. *Transitivity:* Suppose $x R^* y$ and $y R^* z$. By definition of reflexive-transitive closure, there exist finite sequences of transitions $(x_0, x_1, \dots, x_k)$ and $(y_0, y_1, \dots, y_m)$ in $R  \cup \Delta_V$ such that $x_0 = x, x_k = y_0 = y,$ and $y_m = z$. Concatenating these sequences yields a finite sequence from $x$ to $z$, certifying that $x R^* z$.
Hence, $(V, R^*)$ is a preorder. $\square$

### Simplicial Bridge

The preorder graph $P$ does not by itself equal a cochain complex, and its nerve
is not a Dold-Kan object. A finite preorder first supplies a simplicial set
$N(P)$ whose $n$-simplices are chains

```text
v0 <= v1 <= ... <= vn.
```

To obtain the cochain carrier used in this paper, one must declare the
finite route:

```text
P -> N(P) -> R[N(P)] -> normalized chains -> dual cochains -> 2-truncation
```

where $R$ is the declared coefficient ring or field. This paper uses only the
degree-$0,1,2$ truncation of that route:

```text
0-simplices = vertices V        (observation sites)
1-simplices = edges E            (pairwise comparisons)
2-simplices = triangles S₂(P)   (triple consistency tests)
n-simplices = Sₙ(P)             (n+1-fold consistency)
```

The selected 2-truncated simplicial carrier produces the cochain spaces of
§1.3:

```text
C⁰(P) := ℝ^V     (local state assignments)
C¹(P) := ℝ^E     (pairwise inconsistencies)
C²(P) := ℝ^{S₂}  (triple obstruction)
```

If a Dold-Kan comparison is later required, it applies to the degree-reversed
chain complex

```text
A₂ := C⁰,   A₁ := C¹,   A₀ := C²
∂₂ := d₀,   ∂₁ := d₁,
```

not directly to the simplicial set $N(P)$. The resulting simplicial
$R$-module $\mathsf{DK}(A_\bullet)$ represents the declared homological
2-truncation, not the original nerve itself.

> **Status:** MODEL-DERIVED WITH TRUNCATION BOUNDARY. Local directed observation gives a relation. Passing to its reflexive-transitive closure gives a preorder; choosing a nerve/simplicial thickening and then a finite 2-truncated cochain carrier gives the cochain domains. Without that closure, thickening, coefficient, and truncation choice, a directed graph alone does not canonically supply all higher cochains.

---

## 1.3 — Cohomological Split

### Coboundary Operator

The graph P = (V, E) induces the degree-0 coboundary:

$$
d_0 : C^0(P) \to C^1(P)
(d_0f)_e = f(b) - f(a)     \text{ for } e = (a \to b)
$$

Here $\delta\in C^1$ is the declared observed Primitive Difference datum, while $d_0:C^0\to C^1$ generates admissible exact repairs or local reference changes.

State explicitly:

$$
\delta\sim_{\mathrm{ZeroRel}}\delta' \iff \delta-\delta'\in\operatorname{im}(d_0),
$$

and

$$
\operatorname{Zero}(\delta) \iff \delta\in\operatorname{im}(d_0).
$$

The quotient is then:

$$
Q^1=C^1/{\sim_{\mathrm{ZeroRel}}}.
$$

When 2-simplices S₂(P) are defined, the degree-1 coboundary:

$$
d₁ : C¹(P) → C²(P)
$$

satisfies the structural law:

$$
d₁ ∘ d₀ = 0
$$

In the simplicial cochain construction this is not an extra assumption — it follows from the simplicial identities ($\partial^2 = 0$) together with the antisymmetry of $D$. For an arbitrary declared carrier with hand-chosen $(d_0, d_1)$, $d_1 d_0 = 0$ is not automatic: it is then a required certificate that must be verified.

### Quotient Magnitude (The "Optimization" Reframe)

Given an observed inconsistency signal δ ∈ C¹(P), we define Gauge Equivalence: two fields are equivalent $[\delta] = [\delta']$ if they differ only by a trivial internal reference shift $\delta - \delta' \in \text{im}(d_0)$.

The magnitude of this class is the distance to the exact subspace. In Banach spaces, the norm of a quotient class is the infimum distance:

$$
Φ₁ := ||[\delta]||_{C^1/\text{im}(d_0)} = inf_{f∈C⁰} ||δ - d₀f||_J
h₁ := δ - d₀f*
$$

**Interpretation:**
There is no extra variational principle beyond the quotient norm. However, $\Phi_1$ is not primitive: it is induced by the prior choice of observer gauge $J$. In finite-dimensional settings, or whenever the exact subspace is closed and the infimum is attained, one may write a minimizer $f^*$ and residual $h_1=\delta-d_0f^*$. In general Banach settings the correct object is the infimum unless attainment has been proved.
The components map as:

```text
d₀f*  = removable inconsistency (gauge / exact component)
h₁    = irreducible inconsistency (obstruction / residual)
Φ₁    = ||h₁||₁ = total irreducible obstruction
```

### Residual Quotient Obstruction (Non-closed Algebra)

The always-defined algebraic object mathematically modeling the irreducible residual is the Residual Quotient space:

```text
Q¹(P) := C¹(P) / im(d₀)
```

The closure map descends to the quotient:

```text
κ¹ : Q¹(P) → C²(P)
κ¹([h]) := d₁h
```

This map is well-defined because if $h' = h + d_0 \alpha$, then $d_1 h' = d_1 h + d_1 d_0 \alpha = d_1 h$. Therefore, the condition $d_1 h_1 \ne 0$ is not a failure of the quotient mechanism itself. It measures the **closure charge** ($d_1 h$) of the residual class.

#### The Core Sector Split

Inside the total state evaluation $Q^1(P)$, the structure partitions into two sectors:

```text
closed sector (cohomology):
ZQ¹(P) := ker(κ¹) = H¹(P)

open sector (non-closed residual / closure-charge image):
im(κ¹) = d₁(C¹(P)) =: Curv¹(P) ⊂ C²(P)
```

Here `Curv¹(P)` is an interpretive label for the closure-charge image $\operatorname{im}(d_1)$; the name records an analogy with curvature and does not assert a differential-geometric connection or curvature object.

This implies that, instead of a single scale, each residual class carries three associated diagnostics:

```text
quotient mass:      Φ₁([h]) = inf_{α} ||h + d₀α||₁
closure charge:     Ω₂([h]) = d₁h
closure mass:       Γ₂([h]) = ||d₁h||₁
```

#### The Exact Sequence

The relation between closed and non-closed residuals is recorded by the exact sequence:

```text
0 → H¹(P) → Q¹(P) --κ¹--> im(d₁) → 0
```

Where:

* $Q^1(P)$ contains all irreducible residuals modulo local potential repair.
* $H^1(P)$ contains the globally closed residuals.
* $\text{im}(d_1)$ records the non-closure (closure-charge) defects.

**Interpretation Constraints:**
Every $h_1$ defines a **quotient obstruction class** $[h_1]$. The closed configurations ($[h_1] \in \ker(\kappa^1)$) are the **cohomology classes**; any non-closed $[h_1]$ has nonzero closure charge $\kappa^1([h_1]) = d_1 h_1$. The sequence is an extension, not a canonical direct sum: a splitting $Q^1(P) \cong H^1(P) \oplus \text{im}(d_1)$ requires a chosen section map and is not canonical.

Degree-1 GTOC diagnostic class:
For a declared finite window $C^0\xrightarrow{d_0}C^1\xrightarrow{d_1}C^2$ with $d_1d_0=0$, quotient $Q^1$, and observer gauge:

* $[h]=0$: ExactClass.
* $[h]\ne0$ and $\Gamma_2([h])=0$: ClosedResidual.
* $\Gamma_2([h])>0$: ActiveClosureFailure.
* Missing or ill-typed carrier, gauge, quotient, closure test, or $d_1d_0$ witness: NoRule.

These are mathematical diagnostic classes. They do not imply authority.

Checked terminal routing:
A separate policy checker consumes the diagnostic class plus operation, witness,
budget, stabilization/repair, and policy receipts. Only that checked boundary
may produce a `GtocTerminal` such as `ExactRepair`,
`StabilizedSurvivor`, `OpenObstruction`, `OracleNeeded`, `Refused`, or
`Invalid`.
`ExactClass` is not itself `ExactRepair`, and `ClosedResidual` cannot
produce `StabilizedSurvivor` without an independently checked stabilization
receipt. No diagnostic or terminal route constructs authority.

A nonzero closed residual is not automatically stabilized. Stabilization additionally requires evidence that no admissible repair remains, or that the observer supplies no witness capable of supporting a lift request for that anomaly.

### The Two-Axis Obstruction Signature (Φ₁ and Γ₂)

Instead of collapsing all residual diagnostics into a single $\Phi_1$, we treat the pair $(\Phi_1, \Gamma_2)$ as a **two-axis obstruction signature**.

#### Additional Definitions

```text
Φ₁([h]) := inf_α ||h + d₀α||₁      (irreducible quotient mass)
Γ₂([h]) := ||d₁h||₁                  (closure-failure mass)
Ω₂([h]) := d₁h                       (signed closure charge)
```

These two metrics separate the closed-obstruction regime from the non-closure regime.

**Quotient-norm convention.** Whenever this paper treats $\Phi_1([h])=0$ as equivalent to $[h]=0$, the cochain complex is finite-dimensional, $\operatorname{im}(d_0)$ is closed, or the quotient has been separated by replacing $\operatorname{im}(d_0)$ with its closure. In a non-separated Banach quotient, $\Phi_1([h])=0$ means $h$ lies in the closure of exact repairs, not necessarily that $[h]$ is literally zero in the algebraic quotient. Infimum attainment is likewise asserted only in finite dimensions or under declared closedness/proximinality conditions.

#### Closure Efficiency of a Lift

For any dynamic discrete lift step $P \to P'$ structurally modifying the evaluation network, we evaluate the resulting defect differences:
$E_\Phi := \Phi_1(\text{before}) - \Phi_1(\text{after})$
$E_\Gamma := \Gamma_2(\text{before}) - \Gamma_2(\text{after})$

Those quantities are not automatically comparable. A GTOC/GTLA-compliant version must either restrict to same-carrier operations (fixed carrier, observer, gauge, $d_0/d_1$, and licensed DDA operation) or require a licensed transport:
$$
\chi: C^\bullet(P) \to C^\bullet(P')
$$
with cochain compatibility, gauge-comparison bounds, quotient compatibility, closure compatibility, declared loss ledger, and replay witness. Without that transport certificate, the result is `LiftLicenseNeeded` or `NoRule`, not a numeric repair comparison.

Valid geometric repairs inside a same-carrier framework functionally classify safely according to this signature profile:

* **Quotient repair:** $E_\Phi > 0$, $E_\Gamma \approx 0$
* **Closure repair:** $E_\Gamma > 0$, $E_\Phi$ stable
* **True structural repair:** $E_\Phi > 0$ and $E_\Gamma > 0$
* **Bad lift:** $E_\Phi < 0$ or $\Gamma_2$ actively increases.

> **[PROVEN, CONDITIONAL] Theorem E — ΦΓ Obstruction Signature Bounds**
> For every isolated residual quotient class $[h] \in Q^1(P)$, the signature $\text{Sig}([h]) := (\Phi_1([h]), \Gamma_2([h]))$ satisfies:
>
> 1. $\Phi_1([h]) \ge 0$ and $\Gamma_2([h]) \ge 0$.
> 2. Under the finite/separated quotient convention, $\Phi_1([h]) = 0 \iff [h] = 0$ in $Q^1(P)$.
> 3. $\Gamma_2([h]) = 0 \iff [h] \in H^1(P)$ (the closed residual classes).
> 4. $\Gamma_2([h]) \le \|d_1\|_{J\to1} \Phi_1([h])$.
> 5. **No valid universal positive lower bound** $\Gamma_2 \ge c \cdot \Phi_1$ exists on all $Q^1(P)$ whenever $H^1(P) \ne 0$.
> 6. Restricted to the quotient $Q^1(P)/H^1(P)$ (modding out the closed sector), $\Gamma_2$ is norm-equivalent to the quotient distance to $H^1(P)$.
>
> *Proof.* We verify each point of the signature bound:
>
> 1. By definition, $\Phi_1([h])$ is the infimum of non-negative norms, and $\Gamma_2([h])$ is the sum of non-negative norms. Hence, $\Phi_1([h]) \ge 0$ and $\Gamma_2([h]) \ge 0$.
> 2. In finite dimensions, or whenever $\operatorname{im}(d_0)$ is closed, the quotient space $Q^1(P)=C^1(P)/\operatorname{im}(d_0)$ is separated and its quotient norm is faithful. Hence $\|[h]\|_{Q^1}=0 \iff [h]=0$. Since $\Phi_1([h])=\|[h]\|_{Q^1}$, the claim holds. If the image is not closed, the same statement holds only after passing to the separated quotient $C^1(P)/\overline{\operatorname{im}(d_0)}$.
> 3. By definition, $\Gamma_2([h]) = \|d_1 h\|_1 = 0 \iff d_1 h = 0 \iff h \in \ker(d_1)$. Under the quotient projection, this holds if and only if $[h] \in \ker(\kappa^1) = H^1(P)$.
> 4. Since $d_1 d_0 = 0$, we have $d_1(h + d_0 \alpha) = d_1 h$ for all $\alpha \in C^0(P)$. Applying the operator norm definition:
>    $$\Gamma_2([h]) = \|d_1(h + d_0 \alpha)\|_1 \le \|d_1\|_{J\to1} \|h + d_0 \alpha\|_J.$$
>    Taking the infimum over all $\alpha \in C^0(P)$ on the right-hand side yields the bound $\Gamma_2([h]) \le \|d_1\|_{J\to1} \Phi_1([h])$.
> 5. If $H^1(P) \ne 0$, we can choose a non-zero cohomology class $[h] \in H^1(P)$. Then $\Phi_1([h]) > 0$ but $\Gamma_2([h]) = 0$, so no positive lower bound $c > 0$ can satisfy $\Gamma_2 \ge c \Phi_1$ globally on $Q^1(P)$.
> 6. On the quotient space $Q^1(P)/H^1(P)$, the descent map $\kappa^1([h]) = d_1 h$ is injective. In finite dimensions, any injective linear map between normed spaces has a bounded below inverse on its image. Thus, the norm $\|\kappa^1([h])\|_1 = \Gamma_2([h])$ is equivalent to the quotient norm on $Q^1(P)/H^1(P)$, which measures the distance of the class to the closed subspace $H^1(P)$. $\square$

The signature separates two failure modes that tracking $\Phi_1$ alone conflates: closed irreducible obstruction ($\Phi_1 > 0, \Gamma_2 = 0$) and non-closed obstruction ($\Phi_1 > 0, \Gamma_2 > 0$).

#### Closure Ratio Invariant

Because $\Gamma_2 \le \|d_1\|_{1 \to 1} \Phi_1$, the obstruction character can be summarized by a bounded gauge-relative ratio.

For any nonzero residual quotient class $[h] \in Q^1(P)$ (where $\Phi_1 > 0$), define the *Closure Ratio*:
$$
R_{cl}([h]) := \Gamma_2([h]) / \Phi_1([h]) = \|d_1 h\|_1 / \inf_\alpha \|h + d_0 \alpha\|_1
$$

> **[PROVEN, CONDITIONAL] Corollary — Closure Ratio Bound** (of Theorem E)
> $0 \le R_{cl}([h]) \le \|d_1\|_{J\to1}$
>
> *Proof.* By definition, $R_{cl}([h]) = \Gamma_2([h]) / \Phi_1([h])$. Since $[h] \neq 0$ is a non-zero class in the finite/separated quotient $Q^1(P)$, its quotient norm is strictly positive: $\Phi_1([h]) > 0$.
> Because $\Gamma_2([h]) \ge 0$, we have $R_{cl}([h]) \ge 0$.
> From Theorem E, we have the inequality $\Gamma_2([h]) \le \|d_1\|_{J\to1} \Phi_1([h])$. Dividing both sides by the positive scalar $\Phi_1([h])$ yields the upper bound:
> $$R_{cl}([h]) \le \|d_1\|_{J\to1}.$$
> This establishes the claim. $\square$

This isolates the obstruction character:

* **$R_{cl} = 0$:** closed obstruction class ($[h] \in H^1(P)$).
* **$0 < R_{cl} \ll 1$:** dominated by quotient residual mass, with minor closure charge.
* **$R_{cl} \approx \|d_1\|$:** strongly non-closed: the residual is dominated by closure charge ($d_1$-charge).

Identify $r_{cl}$ as the normalized dimensionless diagnostic under compatible norm conventions:
$$r_{cl}([h]) := R_{cl}([h]) / \|d_1\|_{J\to1},$$
which is defined only when $\|d_1\|_{J\to1} > 0$. If $d_1 = 0$ then $\Gamma_2 = 0$ for every class and $\|d_1\|_{J\to1} = 0$, so $R_{cl} = 0$ while the normalized ratio $r_{cl}$ is degenerate ($0/0$); in that case all residuals are closed and the normalized closure-ratio diagnostic does not apply.

#### $R_{cl}$-Guarded Repair Policy

> **Framework, not foundational axiom.** The descent rules below are an engineering/framework layer built on the diagnostics, not part of the primitive axiomatics. They are useful as a repair policy; nothing in §1.0–§1.2 or the degree-1 diagnostics depends on them.

Define **$R_{cl}$-guarded repair policy** as the rule that obstruction descent must not trade global repair for uncontrolled closure rupture.

**Transition Principle**
Given a state $X := (P, \omega, [h])$ with invariants:
$\Phi := \Phi_1([h])$
$\Gamma := \Gamma_2([h])$
$R := R_{cl}([h]) = \frac{\Gamma}{\Phi}$

For $\Phi > 0$, a candidate transition $T : X \to X'$ is admissible only if it satisfies:
$\Phi' < \Phi$ \quad AND \quad $R' \le R_{\text{max}}$
where $0 \le R_{\text{max}} \le \|d_1\|_{(1\to1)}$.
So the primary transition criterion minimizes $\Phi_1$ subject to bounded $R_{cl}$.

**Stronger Rule: Monotone Closure-Ratio Descent**
Accept $T$ iff: $\Phi' < \Phi$ and $R' \le R$. This prevents repairs that reduce total obstruction while making the remaining obstruction more closure-broken.

**Lexicographic $\Phi\Gamma R$ transition ordering**
Use this hierarchy:

1. Prefer $\Phi$ descent.
2. Reject $\Phi$ descent if $R_{cl}$ exceeds bound.
3. If $\Phi$ is unchanged, prefer $\Gamma$ descent.
4. When $\Phi$ and $\Gamma$ are unchanged, Paper 000 supplies no further ordering. A separately declared tie-break observer may be imported under its own evidence and transport contract.

Formally, accept $T$ iff:
A. $\Phi' < \Phi$ and $R' \le R_{\text{max}}$
OR B. $\Phi' = \Phi$ and $\Gamma' < \Gamma$

**Adaptive Damage Budget**
Allow some closure-ratio increase only if quotient repair is large enough:
$R' \le R + \lambda \frac{\Phi - \Phi'}{\Phi}$ \quad ($\lambda \ge 0$)
Equivalent interpretation: closure-ratio damage must be paid for by quotient descent.

## Transition Types Classification

* **stable repair:** $\Phi$ decreases, $R$ decreases
* **quotient-only repair:** $\Phi$ decreases, $R$ stable
* **dangerous repair:** $\Phi$ decreases, $R$ increases
* **closure repair:** $\Phi$ stable, $\Gamma$ decreases
* **bad transition:** $\Phi$ increases

> **[PROVEN, CONDITIONAL] Theorem — $R_{cl}$ Guarded Descent**
> Let $\{X_t\}_{t \ge 0}$ be an accepted transition sequence — finite or infinite — with initial bound $R_0 \le R_{\text{max}}$ and satisfying for each step $t \ge 0$:
> $\Phi_{t+1} < \Phi_t$ and $R_{t+1} \le R_{\text{max}}$.
> Then:
>
> 1. $\Phi_t$ is strictly decreasing along the sequence.
> 2. $\Gamma_t \le R_{\text{max}} \Phi_t$ for every $t \ge 0$.
> 3. **(Infinite case only)** If the sequence is infinite and $\Phi_t \to 0$, then $\Gamma_t \to 0$.
> 4. Consequently, no infinite accepted run can drive quotient obstruction to zero while leaving closure rupture bounded below by some $\epsilon > 0$.
>
> *Proof.*
>
> 1. The acceptance rule requires $\Phi_{t+1} < \Phi_t$ for each step $t \ge 0$, so $\Phi_t$ is strictly decreasing along the sequence.
> 2. By definition of the closure ratio, $\Gamma_t = R_t \Phi_t$. With $R_0 \le R_{\text{max}}$ given initially and $R_{t+1} \le R_{\text{max}}$ guaranteed at each accepted transition, $R_t \le R_{\text{max}}$ holds for all $t \ge 0$, yielding $\Gamma_t \le R_{\text{max}} \Phi_t$ for all $t \ge 0$.
> 3. The limit statement requires infinitely many terms. If the sequence is infinite and $\Phi_t \to 0$, then $0 \le \Gamma_t \le R_{\text{max}} \Phi_t$ forces $\Gamma_t \to 0$ by the squeeze theorem. (A finite sequence has no nontrivial limit; for it, only the per-step bound in (2) applies.)
> 4. If an infinite accepted run had $\Phi_t \to 0$ but $\Gamma_t \ge \epsilon > 0$ for infinitely many $t$, it would contradict the squeeze limit in (3). Hence no such run exists. $\square$

**Why it matters:**
Without $R_{cl}$ control, a system can fake repair: $\Phi$ decreases but $\Gamma$ explodes. That means the system reduced quotient mass by converting it into closure-breaking inconsistency. With $R_{cl}$ control, repair must reduce obstruction without creating a worse type of obstruction.

**Status:** DERIVED. The closure ratio $R_{cl}$ supplies a dynamical guardrail on obstruction descent. A valid repair flow minimizes quotient obstruction $\Phi_1$ while maintaining bounded closure ratio. This prevents a transition from appearing successful solely because it lowers total residual mass while converting the remaining residual into a highly non-closed residual. Under $R_{cl}$-guarded descent, $\Gamma_2$ remains bounded by $R_{\text{max}} \Phi_1$, so any convergent repair sequence driving $\Phi_1$ to zero necessarily drives closure failure to zero as well. Thus $R_{cl}$ turns the $\Phi\Gamma$ signature from a static diagnostic into a stability law for obstruction dynamics.

---

## 1.4 — Disjoint Observer Consistency Proof (Resolving L1)

Prior versions assumed `v(k) = Sum |k_e|` as a baseline axiom. We transition to **Conditional Rigidity** by deriving the aggregation rule structurally without hiding additivity inside Refinement Consistency laws.

If a diagnostic $J$ assesses continuous defect values over disconnected sub-domains, we may impose independence constraints. Replica Extensivity alone does not uniquely determine $\ell^1$ aggregation.
Aczél-type representation theorems reduce admissible continuous associative aggregation laws, under their standard regularity and monotonicity hypotheses, to the form
$$ J_E(x)=g^{-1}\left(\sum_e g(j_e(x_e))\right). $$
Replica Extensivity plus these standard hypotheses (continuity, strict monotonicity, associativity, identity normalization, and validity over arbitrary finite disjoint unions) requires $g$ to be linear, hence additive at the scalar level.
**However, $\ell^1$ aggregation over edges follows only when combined with edge decomposability**, which excludes cross-edge coupling and lifts scalar additivity to coordinatewise summation:
$$ J_E(x)=\sum_e j_e(x_e). $$
Thus $\ell^1$ is uniquely determined **conditionally** under Replica Extensivity, decomposability, symmetry, and gauge structure.

### The Observer Triple

An observer is not solely a scalar functional. It is a triple capturing evaluation constraints:
$\mathcal{O} := (\mathcal{A}, \mathcal{M}, \mathcal{J})$
where:

* $\mathcal{A}$ = aggregation law mapping multisets of local defect magnitudes to $\mathbb{R}_{\ge 0}$.
* $\mathcal{M} = \{M_e \subset \text{End}(D_e)\}_e$ = admissible transformation monoid family restricting allowable gauge actions.
* $\mathcal{J} = \{j_e : D_e \to \mathbb{R}_{\ge 0}\}_e$ = compatible local gauge family obeying $M_e$.

The total observation is defined as $\text{Obs}_{\mathcal{O}}(\delta) := \mathcal{A}( \{j_e(\delta_e)\}_e )$.

An observer is **Replica-Extensive (RE)** if and only if $\text{Obs}_{\mathcal{O}}(\delta \sqcup \dots \sqcup \delta) = N \text{Obs}_{\mathcal{O}}(\delta)$.

> **[PROVEN, CONDITIONAL] Theorem 003-A — Conditional $\ell^1$ Aggregation from Arbitrary Disjoint-Component Additivity**
> RE selects $\ell^1$ only under explicit structural assumptions. Specifically, if the aggregation functional satisfies:
>
> 1. **Edge decomposability** (dependence only on local stalk magnitudes).
> 2. **Permutation invariance** (label independence).
> 3. **Positive homogeneity** and **convexity** (gauge structure).
> 4. **Additivity over disjoint replicas** (the RE boundary).
> 5. **Aggregator Nondegeneracy / Faithfulness**: $A_{\{e\}}(1) > 0$ (excluding the trivial zero functional $\mathcal{A} \equiv 0$).
>
> Then $\mathcal{A}(\{a_e\}) = c \sum_e a_e, c > 0$; unweighted $\sum_e a_e$ only after singleton normalization ($c = 1$). Uniform scalar $\ell^1$ is therefore obtained only under conditional RE aggregation, maximal scalar symmetry $M_e = \text{End}_b(\mathbb{R})$, scalar stalks, aggregator faithfulness, and edge normalization. Without decomposability, homogeneity, convexity, and nondegeneracy bounds, generic RE constraints permit non-linear Orlicz or $\ell^p$-like aggregators to survive.
>
> *Proof.* Let $E$ be the set of edges. Since $E$ is finite, we partition it as a disjoint union of singletons: $E = \bigsqcup_{e \in E} \{e\}$.
>
> 1. By edge decomposability and disjoint additivity, the aggregation functional $\mathcal{A}$ over $E$ can be decomposed as a sum over singletons:
>    $$\mathcal{A}(\{a_e\}_{e \in E}) = \sum_{e \in E} A_{\{e\}}(a_e).$$
> 2. By positive homogeneity on each singleton $\{e\}$, we have $A_{\{e\}}(a_e) = a_e A_{\{e\}}(1)$.
> 3. Define the edge-specific weight $c_e := A_{\{e\}}(1)$. Under aggregator faithfulness $A_{\{e\}}(1) > 0$, we have $c_e > 0$ (whereas the unfaithful zero aggregator $\mathcal{A} \equiv 0$ satisfies axioms 1–4 with $c = 0$), giving the positive weighted sum:
>    $$\mathcal{A}(\{a_e\}) = \sum_{e \in E} c_e a_e.$$
> 4. Under permutation invariance (label independence), the weight $c_e$ must be constant across all edges: $c_e = c > 0$ for all $e$. Under singleton normalization, we set $c = 1$, yielding:
>    $$\mathcal{A}(\{a_e\}) = \sum_{e \in E} a_e.$$
> This selects the unweighted $\ell^1$ sum. $\square$
> **Companion dependency.** The $\ell^1$-selection result above is developed and generalized in companion papers: Paper 002 (Theorem 4.2, $M$-compatible Banach coboundaries) and Paper 004 (Theorem 1, coordinate-wise additivity selecting $\ell^1$). Those papers are load-bearing for the general aggregation claim; §1.4 states the finite scalar case.

### Observer Class Taxonomy (The Mathematical Boundaries of RE)

Replica Extensivity encodes an **operational stance**: independent defects count independently. Classifying which observer geometries satisfy it isolates where global $\ell^1$ comes from. An observer is not just a scalar functional. It is a structured triple $\mathcal{O}=(\mathcal{A},\mathcal{M},\mathcal{J})$: an aggregation law $\mathcal{A}$, an admissible transformation monoid family $\mathcal{M}$, and a compatible local gauge family $\mathcal{J}$. The aggregation law determines whether the observer is replica-extensive; the monoid determines which local gauges survive; and the gauge family supplies the edge-level measurement. Scalar $\ell^1$ appears only for the replica-extensive, maximal-symmetry, scalar-stalk observer. Other observers are lawful but belong to different obstruction geometries.

| Observer Class | Disjoint Aggregation Math Limit ($\mathcal{A}$) | Satisfies Replica Extensivity? |
| --- | --- | --- |
| **$\mathcal{O}_{\text{RE}}$ (Additive)** | $\mathcal{A} = \text{sum}$ | **YES** |
| **$\mathcal{O}_{\text{max}}$ (Bottleneck)** | $\mathcal{A} = \max$ | **NO** |
| **$\mathcal{O}_{\text{avg}}$ (Density)** | $\mathcal{A} = \text{mean}$ | **NO** |
| **$\mathcal{O}_{\text{sat}}$ (Saturating)** | $\mathcal{A} = \text{capped sum}$ | **NO** |
| **$\mathcal{O}_{\text{corr}}$ (Correlated)** | $\mathcal{A}$ includes cross terms | **NO** |
| **Sub-Additive $\ell^p$ ($\mathcal{O}_{\text{mixed}}, p > 1$)** | Compressive scaling | **NO** |

> **[PROVEN forward; PROVEN, CONDITIONAL converse + component-independence axiom (Aczél 1966 §5.1.1)] Theorem F — Disjoint Additivity Characterization**
> Let $J$ be continuous, positively homogeneous, monotone, decomposable over independent components, and defined on all finite disjoint unions. If $J$ is additive over arbitrary disjoint unions, then Replica Extensivity holds. Conversely, under the Component-Independence Axiom, Range Richness of evaluation systems, and Aczél's general associativity theorem (1966, §5.1.1), Replica Extensivity for identical replicas implies arbitrary disjoint additivity.
>
> **Axiom (Component Independence for Disjoint Systems — S5 / PL-000-2):**  
> Let $\mathcal{S}$ be the class of finite evaluation systems. There exists a continuous, strictly increasing binary operation $\oplus: \mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ such that for any two disjoint systems $S_1, S_2 \in \mathcal{S}$:
> $$J(S_1 \sqcup S_2) = J(S_1) \oplus J(S_2).$$
> Furthermore, disjoint system union is associative: $(S_1 \sqcup S_2) \sqcup S_3 \cong S_1 \sqcup (S_2 \sqcup S_3)$, implying $(u \oplus v) \oplus w = u \oplus (v \oplus w)$ for all $u, v, w \in \mathbb{R}_{\ge 0}$.
>
> **Hypothesis (Range Richness):**  
> The set of attained evaluation values $\operatorname{Ran}(J) = \{J(S) \mid S \in \mathcal{S}\}$ is dense in $\mathbb{R}_{\ge 0}$ (guaranteed under scalar defect scaling $c \cdot S$).
>
> *Proof.*
>
> 1. ($\implies$) Assume $J$ is additive over arbitrary disjoint unions. If we replicate a system $S$ identical to itself $N$ times to form $S^{\sqcup N} = \bigsqcup_{i=1}^N S$, disjoint additivity requires:
>    $$J(S^{\sqcup N}) = \sum_{i=1}^N J(S) = N J(S).$$
>    This is exactly the condition for Replica Extensivity.
> 2. ($\impliedby$) Assume Replica Extensivity holds for identical replicas, $J(S^{\sqcup N}) = N J(S)$, and assume the Component-Independence Axiom and Range Richness.
>    * By the classical theorem of János Aczél (*Lectures on Functional Equations and Their Applications*, Academic Press, 1966, §5.1.1, "The General Associativity Equation on Real Intervals", pages 236–243, Theorems 1 and 2), any continuous, strictly monotonic, associative binary operation $\oplus$ on real intervals admits a representation:
>      $$u \oplus v = g^{-1}(g(u) + g(v))$$
>      for some continuous, strictly increasing function $g: \mathbb{R}_{\ge 0} \to \mathbb{R}$ with $g(0) = 0$, unique up to a non-zero multiplicative scaling $u \mapsto a u$.
>    * For $N$ identical replicas $S^{\sqcup N}$, repeated application of $\oplus$ yields:
>      $$J(S^{\sqcup N}) = g^{-1}(N \cdot g(J(S))).$$
>    * By Replica Extensivity, $J(S^{\sqcup N}) = N J(S)$. Setting $x = J(S)$ yields $g^{-1}(N \cdot g(x)) = N x$, which implies the Cauchy power scaling $g(N x) = N g(x)$ for all $N \in \mathbb{N}$ on the attained set $x \in \operatorname{Ran}(J)$.
>    * By Range Richness, $\operatorname{Ran}(J)$ is dense in $\mathbb{R}_{\ge 0}$. Extending by standard rational homogeneity $g(q x) = q g(x)$ for $q \in \mathbb{Q}_{>0}$ and continuity of $g$ yields $g(c x) = c g(x)$ for all real $c \ge 0$ and all $x \in \mathbb{R}_{\ge 0}$.
>    * This forces $g(x) = c_0 x$ for some positive constant $c_0 > 0$.
>    * Inverting $g$ reveals the operation $\oplus$:
>      $$u \oplus v = \frac{1}{c_0}(c_0 u + c_0 v) = u + v.$$
>    * Therefore, $J(S_1 \sqcup S_2) = J(S_1) + J(S_2)$ holds for all heterogeneous disjoint systems $S_1, S_2 \in \mathcal{S}$. $\square$
>
> *Epistemic Disposition of S5 (PL-000-2):* The converse of Theorem F was historically registered as open obligation S5. By isolating the precise external literature dependency (Aczél 1966 §5.1.1) and formulating the Component-Independence Axiom and Range Richness hypothesis explicitly, S5 is rigorously discharged as conditional on these isolated assumptions.

Replica Extensivity characterizes the observers that scale linearly under independent replication.

### Pragmatic Operational Classification

Replica Extensivity governs measurement frameworks that require accumulative burden accounting. It fits systems enforcing:

* **Total Resource/Energy Loads** (e.g., aggregate fuel accounting, distributed compute burn)
* **Discrete Error Budgeting Limits** (e.g., decoupled constraint violations, software failure logs)
* **Defect Manufacturing Isolation** (ten broken units carry 10× the burden of one defect)

Conversely, other operational and statistical regimes do not satisfy RE:

* **Critical Risk Bounds** measure worst-case bottleneck saturation, ignoring multiple minor faults ($\ell^\infty$/max-norms).
* **Signal Processing / RMS** uses energy-density profiles that attenuate sparse measurements ($\ell^2$).
* **Wave Interference Formulations** depend on coupled relative phase angles (nonlocal geometry).
* **Probabilistic Inference** measures against statistical density geometries rather than scalar magnitude sums (e.g., KL divergence / variational structures).

Non-additive geometries violate Replica Extensivity by compressing, capping, normalizing, or correlating independent configurations instead of summing them.

> **Status:** CONDITIONAL. Additive aggregation is not a universal generic structure. It is selected for observers that require independent defects to compose by disjoint addition. Under that observer choice, and under compatible local gauges, the global edge aggregation is $\ell^1$ over edges. Highly interacting, bottleneck, normalized, or statistical observer regimes are outside this conclusion.

---

## 1.5 — M-Compatible Obstruction Theory Classification

The measured magnitude is not universal; it is selected by the admissible transformation monoid $M_e \subseteq \operatorname{End}_b(V_e)$ acting on each edge stalk $V_e = F(a_e)$. A local gauge $j_e : V_e \to \mathbb{R}_{\ge 0}$ is **$M$-compatible** iff it is faithful, absolutely homogeneous, subadditive, and contractive under $M_e$:
$$j_e(Tx) \le \|T\|\, j_e(x)\quad (\forall\, T \in M_e), \qquad j_e(x) = 0 \iff x = 0 .$$
The global diagnostic is the edge sum $J_M(\delta) = \sum_e j_e(\delta_e)$. The classification is **antitone**: a larger $M_e$ admits fewer gauges; the maximal monoid $\operatorname{End}_b(V_e)$ forces $j_e = c_e\|\cdot\|$ (hence weighted $\ell^1$), while the trivial monoid $\{I\}$ admits any faithful gauge. This is a framework/classification layer, not a foundational axiom of the degree-1 calculus.

> **Canonical home: Paper 002.** The full $M$-compatible gauge classification is proven, in greater (Banach-presheaf) generality, in **Paper 002** — "M-Compatible Gauge Classification on Banach Presheaf Coboundaries with the L1 Maximal-Symmetry Endpoint" — which Paper 000 treats as canonical and does **not** re-prove. The finite-scalar statements earlier drafts carried inline here (Theorems A, B, C, D-1, D-2, D-3) are exactly the special cases tabulated below; each has its canonical proof in Paper 002, so the move loses no result.

| Symmetry monoid $M_e$ | Selected gauge / global theory | Canonical proof in Paper 002 |
| --- | --- | --- |
| larger $M$ (antitone law) | smaller gauge class ($\subseteq$) | §2.4 Corollary 1 (Order Reversal) — *was* Thm A |
| all bounded linear $\operatorname{End}_b V$ | native norm $\Rightarrow$ weighted $\ell^1$ | §2.4 Cor 2 / Thm 4.2 — *was* Thm B |
| general $M \subseteq \operatorname{End}_b V$ | $M$-contractive convex body | Thm 2.2 (gauge $\leftrightarrow$ convex-body correspondence) |
| edge-transitive | uniform $\ell^1$ | Prop 7.1 — *was* Thm C |
| graph-/poset-automorphism orbits | orbit-weighted $\ell^1$ | §5 Stage 3, §6 — *was* Thm D-1 |
| signed permutations | symmetric unconditional norms ($\ell^1,\ell^2,\ell^\infty$) | §3.2 — *was* Thm D-2 |
| diagonal contractions | coordinatewise-monotone gauges ($\ell^p$/Orlicz) | §3.3 — *was* Thm D-3 |
| $\mathrm{SO}(k)$ | Euclidean $\ell^1(E;\ell^2)$ | §3.1 (also Paper 003) |
| unitary / CPTP | Schatten / trace-norm boundary | §3.5, §3.6 (also Paper 005) |
| trivial $\{I\}$ | any faithful gauge | §3.7 |

What Paper 000 keeps is the abstract rule below: weakening the symmetry monoid does not destroy obstruction theory; it replaces scalar $\ell^1$ with the lawful gauge geometry the monoid selects.

---

## 1.6 — Dual Observability and ℓ¹–ℓ∞ Correspondence

### [STANDARD; PROVEN finite application] Theorem (Dual Observability)

Let $\delta \in C^1(P)$ be the observed inconsistency. In the finite-dimensional scalar setting, define:

$$
Φ([δ]) := inf_{f ∈ C⁰} ||δ - d₀f||₁
$$

When the infimum is attained, this may be written as a minimum.

Then:

$$
Φ([δ]) = max_{φ ∈ C¹}  { ⟨φ, δ⟩  :  ||φ||∞ ≤ 1,  d₀*φ = 0 }
$$

**[STANDARD; PROVEN finite application] Theorem (Primal-Dual Cohomological Duality).** The primal quotient obstruction $\Phi([\delta]) = \inf_{f \in C^0} \|\delta - d_0 f\|_1$ is exactly equal to the dual maximization over divergence-free cochains bounded by the $\ell^\infty$ dual norm:
$$\Phi([\delta]) = \max_{\phi \in C^1} \{\langle \phi, \delta \rangle : \|\phi\|_\infty \le 1, d_0^* \phi = 0\}.$$

*Proof.* We apply Fenchel duality to the primal minimization problem on the finite-dimensional real cochain complex.

1. The primal problem is:
   $$\inf_{f \in C^0} \|d_0 f - \delta\|_1.$$
   Define the linear operator $A: C^0 \to C^1$ by $A f = d_0 f$. Let $g: C^1 \to \mathbb{R}$ be the $\ell^1$ norm shifted by $\delta$: $g(y) = \|y - \delta\|_1$. The primal problem is $\inf_{f \in C^0} g(A f)$.

2. By Fenchel strong duality, since $g$ is convex and continuous on a finite-dimensional space, we have:
   $$\inf_{f \in C^0} g(A f) = \max_{\phi \in C^1} \{-g^*(\phi) : A^* \phi = 0\}.$$

3. The adjoint operator $A^*: C^1 \to C^0$ is the coboundary adjoint $d_0^*$, so the constraint $A^* \phi = 0$ is $d_0^* \phi = 0$.
4. The Fenchel conjugate of $g(y) = \|y - \delta\|_1$ is:
   $$g^*(\phi) = \sup_{y \in C^1} (\langle \phi, y \rangle - \|y - \delta\|_1).$$
   Substituting $u = y - \delta$, we get:
   $$g^*(\phi) = \sup_{u \in C^1} (\langle \phi, u + \delta \rangle - \|u\|_1) = \langle \phi, \delta \rangle + \sup_{u \in C^1} (\langle \phi, u \rangle - \|u\|_1).$$
   The supremum over $u$ is the conjugate of the $\ell^1$ norm, which is the indicator of the $\ell^\infty$ unit ball:
   $$(\|\cdot\|_1)^*(\phi) = \begin{cases} 0 & \|\phi\|_\infty \le 1 \\ +\infty & \text{otherwise} \end{cases}$$
   Therefore:
   $$g^*(\phi) = \begin{cases} \langle \phi, \delta \rangle & \|\phi\|_\infty \le 1 \\ +\infty & \text{otherwise} \end{cases}$$

5. Negating $g^*(\phi)$ in the dual maximization initially produces:
   $$\sup_{\phi \in C^1} \{-\langle \phi, \delta \rangle : \|\phi\|_\infty \le 1, d_0^* \phi = 0\}.$$
   The desired positive form follows by substituting $\psi = -\phi$. Since the feasible set is symmetric, this yields:
   $$\max_{\psi \in C^1} \{\langle \psi, \delta \rangle : \|\psi\|_\infty \le 1, d_0^* \psi = 0\}.$$
Strong duality holds, which establishes the result. $\square$

### Other Definitions

**Dual pairing:**

$$
⟨φ, δ⟩ := Σ_{e∈E} φ_e · δ_e
$$

**ℓ∞ constraint:**

$$
||φ||∞ := max_{e∈E} |φ_e| ≤ 1
$$

**Divergence-free condition:** The adjoint d₀* : C¹ → C⁰ is defined by:

$$
(d₀*φ)_v = Σ_{e=(u→v)} φ_e  −  Σ_{e=(v→w)} φ_e
$$

The constraint d₀*φ = 0 imposes flow conservation at every node. Elements of ker(d₀*) are divergence-free circulations.

### Interpretation

```text
primal: minimize over gauge (remove what can be fixed)
dual:   maximize observable inconsistency (detect what cannot)
```

The irreducible obstruction Φ is simultaneously:

* the minimum ℓ¹ residual after gauge removal (primal)
* the maximal bounded divergence-free response (dual)

### Concise Statement

```text
You cannot remove obstruction without detecting it.
You cannot detect obstruction without bounding the detector.

ℓ¹ defines the obstruction.
ℓ∞ defines the detector.
```

> **Status:** DERIVED (from LP strong duality on finite graphs).
>
> **Continuum boundary:** In Banach or continuum shadow regimes, replace
> $Q^1=C^1/\operatorname{im}(d_0)$ by the separated quotient
> $X/\overline{\operatorname{im}(d_0)}$. The dual expression becomes a
> supremum over $\ker(d_0^*)$ in $X^*$, not necessarily an attained maximum.
> Exact dual witnesses are therefore finite-carrier certificates unless
> compactness, reflexivity, or attainment is separately proved. Continuum
> certificates must be stated as declared $\varepsilon$-approximate witnesses.

---

Worked Example — Filled Triangle With One Non-Closing Edge Field
----------------------------------------------------------------

A concrete finite instance exercising $\Phi_1$, $\Gamma_2$, $R_{cl}$, and the dual certificate together.

Carrier: vertices $V=\{0,1,2\}$, directed edges $e_{01}, e_{12}, e_{02}$, one oriented 2-simplex $(0,1,2)$. The coboundaries are
$$(d_0 f)_{01}=f_1-f_0,\quad (d_0 f)_{12}=f_2-f_1,\quad (d_0 f)_{02}=f_2-f_0,$$
$$d_1\delta=\delta_{01}+\delta_{12}-\delta_{02},$$
and one checks $d_1 d_0=0$. Take the observed edge field $\delta=(\delta_{01},\delta_{12},\delta_{02})=(1,1,0)$.

**Closure charge.** $d_1\delta=1+1-0=2$, so $\Gamma_2=\lVert d_1\delta\rVert_1=2$.

**Quotient mass (primal bound).** With $f=(f_0,f_1,f_2)=(0,1,0)$, $d_0 f=(1,-1,0)$, hence $\delta-d_0 f=(0,2,0)$ and $\Phi_1\le 2$.

**Quotient mass (dual certificate).** Take $\varphi=(1,1,-1)$. Then $\lVert\varphi\rVert_\infty=1$ and $d_0^*\varphi=0$ (a divergence-free circulation), so $\langle\varphi,\delta\rangle=1+1+0=2$, and finite $\ell^1/\ell^\infty$ duality gives $\Phi_1\ge 2$. Combining the two bounds, $\Phi_1=2$.

**Signature.** $\Phi_1=2,\ \Gamma_2=2,\ R_{cl}=1$. Since $\lVert d_1\rVert_{1\to1}=1$ (the maximum absolute column sum of the single boundary row), this example *saturates* the bound $R_{cl}\le\lVert d_1\rVert_{1\to1}$ from Theorem E.

Compact inline replay (reproducible from the block below; no external repository certificate is claimed in this version):

```python
delta = (1, 1, 0)          # observed edge field
phi   = (1, 1, -1)         # dual witness: |phi|_inf = 1, d0* phi = 0
gamma = abs(delta[0] + delta[1] - delta[2])     # Gamma_2 = 2
dual  = sum(a*b for a, b in zip(phi, delta))    # dual lower bound for Phi_1 = 2
print(gamma, dual, gamma / 2)   # -> 2 2 1.0
```

This is the smallest instance in which a non-closing triangle yields a positive, dually-certified obstruction with the closure ratio at its maximum.

---

## 1.7 — Observer Passivity and Epistemic Quotients

An observer is a finite, deterministic, repair-compatible quotient map $\mathcal O: Q^1 \to Q^1_{\mathcal O}$. A finite observer family is $\mathfrak O = \{\mathcal O_1, \dots, \mathcal O_k\}$.

### [PROVEN, CONDITIONAL] Lemma O1 — Observer Passivity / No-Creation

Equip the observer quotient with the induced norm $\Phi_{\mathcal O}(y) = \inf_{\mathcal O(r)=y} \Phi(r)$. Then $\mathcal O$ is nonexpansive:
$$\Phi_{\mathcal O}(\mathcal O(q)) \le \Phi(q).$$
Therefore $\Phi_{\mathcal O}(\mathcal O(q)) > 0 \implies \Phi(q) > 0$. Observers can erase or identify obstruction, but they cannot create it.

*Proof.* Let $q \in Q^1$ be any cochain representing a core obstruction class.

1. The definition of the induced quotient norm on the quotient space $Q^1_{\mathcal O}$ is:
   $$\Phi_{\mathcal O}(y) = \inf \{ \Phi(r) : r \in Q^1 \text{ and } \mathcal O(r) = y \}.$$

2. Setting $y = \mathcal O(q)$, we observe that $q$ belongs to the set $\{ r \in Q^1 : \mathcal O(r) = \mathcal O(q) \}$.
3. Since the infimum of a set is less than or equal to any element in the set, we must have:
   $$\Phi_{\mathcal O}(\mathcal O(q)) \le \Phi(q).$$

4. If $\Phi_{\mathcal O}(\mathcal O(q)) > 0$, the inequality $\Phi(q) \ge \Phi_{\mathcal O}(\mathcal O(q))$ immediately forces $\Phi(q) > 0$. Thus, an observer cannot create a non-zero obstruction class from a zero obstruction class. $\square$

**Corollary (exact classes stay exact).** $\Phi(q) = 0 \implies \Phi_{\mathcal O}(\mathcal O(q)) = 0$. If a proposed observer map satisfies $\Phi_{\mathcal O}(\mathcal O(q)) > \Phi(q)$ for some $q$, it is not a passive observer quotient.

### [PROVEN, CONDITIONAL] Lemma O2 — Witness Erasure Bounds

Let $w = (x,y,c)$ be a core context witness with exposed residual $q_w = p(\rho(c)x) - p(\rho(c)y) \neq 0$. For an observer quotient $\mathcal O: Q^1 \twoheadrightarrow Q^1_{\mathcal O}$ (a surjective linear map between the declared finite-dimensional normed quotient spaces), if $\mathcal O(q_w) = 0$, then $w$ is not a context witness relative to $\mathcal O$. The observer supplies no witness capable of supporting a lift request for that anomaly.

*Proof.* Since $p(x)=p(y)$, applying $\mathcal O$ yields $p_{\mathcal O}(x) = p_{\mathcal O}(y)$. The hypothesis $\mathcal O(q_w) = 0$ gives $p_{\mathcal O}(\rho(c)x) = p_{\mathcal O}(\rho(c)y)$. So the observer sees no context-visible non-congruence. $\square$

### [PROVEN, CONDITIONAL] Proposition O3 — Observer Reconciliation / Pullback

Let $\mathcal O_A, \mathcal O_B: Q^1 \to Q^1_A, Q^1_B$ be passive observer quotients. Given observer anomaly reports $(q_A, q_B)$, define the core reconciliation fiber $P(q_A, q_B) = \mathcal O_A^{-1}(q_A) \cap \mathcal O_B^{-1}(q_B)$. The reports are **core-compatible** iff $\exists q \in P(q_A, q_B)$ with $\Phi(q) > 0$; they identify a **unique** shared core event only when this positive fiber contains exactly one admissible class. If $P = \varnothing$, there is no shared core preimage.

*Proof.*

1. ($\implies$) If the reports $(q_A, q_B)$ are core-compatible, there must exist at least one cochain $q \in Q^1$ representing a defect configuration in the core consistent with both reports.
   Since the observers are quotients, their reported observations must be the projections of the core state: $\mathcal O_A(q) = q_A$ and $\mathcal O_B(q) = q_B$.
   This implies $q \in \mathcal O_A^{-1}(q_A)$ and $q \in \mathcal O_B^{-1}(q_B)$, so $q \in P(q_A, q_B)$. Furthermore, since it is a real anomaly, it must carry positive core obstruction: $\Phi(q) > 0$.

2. ($\impliedby$) Conversely, if there exists $q \in P(q_A, q_B)$ with $\Phi(q) > 0$, then $q$ serves as a valid core anomaly configuration that projects to both $q_A$ and $q_B$, certifying that both observers are reporting different perspectives of the same core event.
3. If $P(q_A, q_B) = \varnothing$, there is no cochain $q$ that satisfies both $\mathcal O_A(q) = q_A$ and $\mathcal O_B(q) = q_B$, meaning the reports are logically incompatible and cannot have a shared core preimage. $\square$

### [PROVEN, CONDITIONAL] Theorem O4 — Observer Poset / Resolution Bound

Fix the **declared finite observer family** $\mathfrak O = \{\mathcal O_1,\dots,\mathcal O_k\}$ of §1.7 and order it by coarse-graining: $\mathcal O \preceq \mathcal P \iff \ker(\mathcal O) \subseteq \ker(\mathcal P)$. Then $\mathfrak O$, modulo identical kernels, is a finite poset, with the identity observer $\mathrm{id}_{Q^1}$ (when present) the unique finest element and the zero observer $0: Q^1 \to 0$ (when present) the unique coarsest.

> **Caveat (no finiteness over all observers).** Over a finite-dimensional $Q^1$ the set of *all* observer quotients is generally infinite: $Q^1$ has infinitely many distinct subspaces and hence infinitely many admissible kernels. Finiteness of the poset is therefore a property of the *declared finite family* $\mathfrak O$, not of $\mathsf{Obs}(Q^1)$ as a whole.

*Proof.* The family $\mathfrak O$ is finite, so $\preceq$ on its kernel-equivalence classes is a finite reflexive, transitive, antisymmetric order — a finite poset. Kernel inclusion is reflexive and transitive; quotienting by equal kernels makes it antisymmetric. The identity kernel $\{0\}$ is contained in every kernel and the full-space kernel contains every kernel, giving the unique finest/coarsest elements when those observers are included. No observer can have a kernel strictly smaller than $\{0\}$, so none exceeds the resolution of the certified core $Q^1$. $\square$

### [PROVEN, CONDITIONAL / DEFINITIONAL] Lemma O5 — No Finer Repair-Compatible Quotient Observer

Every observer is a coarse-graining of the core. No observer can distinguish states identified by the core profile map. No observer can generate obstruction from an exact core class. Therefore, no observer — recalling that an observer is a repair-compatible quotient of the core $Q^1$ (§1.7) — can possess higher certified resolution than the core $Q^1$.

If $p(x) = p(y)$, then $\forall \mathcal O$, $x \sim_{\mathcal O} y$. If the core does not certify a distinction, no observer quotient can recover it. (An agent with access to raw data not represented in $Q^1$ is not an observer in this sense and is outside the lemma's scope.)

*Proof.* Let $\mathcal O: Q^1 \to Q^1_{\mathcal O}$ be any observer quotient map.

1. By definition of a quotient, if two states $x, y$ are identified by the core profile map $p$, we have $p(x) = p(y)$, which implies the core cochain difference $\delta = p(x) - p(y) = 0$.
2. The observer quotient map $\mathcal O$ is linear, so $\mathcal O(\delta) = \mathcal O(p(x) - p(y)) = \mathcal O(p(x)) - \mathcal O(p(y)) = 0$. Hence, $\mathcal O(p(x)) = \mathcal O(p(y))$, meaning the observer must also identify the two states. Thus, the observer cannot distinguish states identified by the core.
3. If a class $[h] \in Q^1$ is exact at the core, then $\Phi([h]) = 0$. By Lemma O1, we have $\Phi_{\mathcal O}(\mathcal O([h])) \le \Phi([h]) = 0$. Since the quotient norm is non-negative, this requires $\Phi_{\mathcal O}(\mathcal O([h])) = 0$, meaning the observer cannot generate positive obstruction from an exact core class.
4. Hence, no observer can possess higher certified resolution or resolve finer anomalies than the core. $\square$

> **Status:** DERIVED. O1–O5 follow from the definition of observer as a repair-compatible quotient map and the induced quotient norm construction. No additional axioms beyond finite dimensionality are required.

### [PROVEN] Proposition O6 — Grammar Cardinality / Observer Resolution Bound

Let $\mathcal G$ be a finite report grammar and let

$$
r : Q^1 \to \mathcal G
$$

be the observer's deterministic report map. Define the grammar-visible
equivalence relation

$$
q \sim_{\mathcal G} q' \iff r(q)=r(q')
$$

and the visible quotient

$$
Q^1_{\mathcal G} := Q^1 / {\sim_{\mathcal G}}.
$$

Then:

$$
|Q^1_{\mathcal G}| \le |\operatorname{im}(r)| \le |\mathcal G|.
$$

If reports are bounded-length strings of length at most $L$ over alphabet
$\Sigma$, then:

$$
|Q^1_{\mathcal G}| \le \sum_{\ell=0}^{L}|\Sigma|^\ell.
$$

Therefore a finite grammar can expose at most finitely many obstruction
distinctions. If the declared core quotient has more distinguishable classes
than the report capacity, any grammar-valued observer must identify at least
two core classes.

*Proof.* The visible quotient classes are exactly fibers of $r$. The number of
fibers is the cardinality of $\operatorname{im}(r)$, which is bounded by the
codomain cardinality $|\mathcal G|$. For bounded-length strings over $\Sigma$,
the number of syntactically available reports is
$\sum_{\ell=0}^{L}|\Sigma|^\ell$. If the core has more classes than this bound,
the pigeonhole principle forces two distinct core classes to share one report.
$\square$

> **Status:** DERIVED. Grammar design is an observer-resolution constraint. A
> grammar may hide distinctions by quotienting them, but it cannot resolve more
> obstruction classes than its finite report capacity permits.

---

## 1.8 — Contextual Congruence and Witness-Rank

The lift trigger in the obstruction calculus is not obstruction mass alone. It is **context-visible non-congruence**.

### Definition — Contextual Congruence

Let $p: \mathrm{Ob}(\mathcal T) \to Q^1$ be the quotient profile map. Define
$$x \sim y \iff p(x) = p(y).$$
The equivalence $\sim$ is a **contextual congruence** if
$$x \sim y \implies \rho(c)x \sim \rho(c)y \quad \forall c \in \mathrm{Ob}(\mathcal C).$$

A **critical context witness** is $w = (x,y,c)$ with $x \sim y$ but $\rho(c)x \not\sim \rho(c)y$. Equivalently, $p(x) - p(y) = 0$ but $p(\rho(c)x) - p(\rho(c)y) \neq 0$. This is the lift trigger.

$$\boxed{\text{Obstruction alone does not force lift; context-visible non-congruence does.}}$$

### [PROVEN, CONDITIONAL] Theorem — Witness-Rank Invariance

For an admissible finite contextual system $S$, define the canonical witness vectorization
$$\nu(x,y,c) = p(\rho(c)x) - p(\rho(c)y) \in Q^1(S).$$
The finite set of nonzero vectors $\nu(\mathsf{Wit}(S))$ defines a vector matroid $\mathcal M_{\mathsf{Wit}}(S)$. The witness rank $\mathrm{wrank}(S) = \mathrm{rank}\, \mathcal M_{\mathsf{Wit}}(S) = \dim \mathrm{span}\, \nu(\mathsf{Wit}(S))$ is invariant under quotient-coordinate changes and under admissible system isomorphism.

*Proof.* Any coordinate change is a linear isomorphism preserving linear independence. Any admissible isomorphism $f: S \to S'$ induces a linear isomorphism $\bar f_1: Q^1(S) \to Q^1(S')$ with $\nu(f_* w) = \bar f_1(\nu(w))$, preserving span dimension. $\square$

> **Status:** DERIVED. The witness rank is the matroid rank of exposed context residuals in $Q^1$. It is presentation-independent.

### §1.8.1 — Homotopy of Contexts

Let $N(\mathcal C)$ be the nerve of the finite context category. For context paths $a,b$ with common endpoints, a declared homotopy relation $a \simeq b$ gives a required path-invariance test
$$p(\rho(a)x) = p(\rho(b)x).$$

The **homotopy obstruction** is
$$\Theta(x; a,b) = p(\rho(a)x) - p(\rho(b)x) \in Q^1.$$

If $\Theta(x; a,b) \in H^1 \setminus \{0\}$, the path defect is closed and non-exact. If $\kappa^1(\Theta(x; a,b)) \neq 0$, the path defect is open.

**[PROVEN, CONDITIONAL / DEFINITIONAL] Proposition — Homotopy Path Defect Classification.** Since $\Theta(x;a,b)\in Q^1=C^1/\operatorname{im}(d_0)$, exact representatives are already quotiented to zero. The defect is *closed non-exact* iff $\Theta\in\ker\kappa^1\setminus\{0\}=H^1\setminus\{0\}$, and *open* iff $\kappa^1(\Theta)\neq 0$.

*Proof.*

1. By definition, $\Theta(x;a,b)\in Q^1$ is a quotient class; "exactness" at the cochain level (membership in $\operatorname{im}(d_0)$) corresponds precisely to $\Theta=0$ in $Q^1$. So a nonzero $\Theta$ is already non-exact.
2. The closed sector is $\ker\kappa^1$, where $\kappa^1([h])=d_1 h$ is the descended closure map. Hence $\Theta$ is closed non-exact iff $\Theta\in\ker\kappa^1\setminus\{0\}$, which is $H^1\setminus\{0\}$ by the definition $H^1:=\ker\kappa^1$.
3. If $\kappa^1(\Theta)\neq 0$, the class has nonzero descended closure charge on 2-cells, so the path defect is open. $\square$

Homotopy fillers are finite cells added by licensed extension, not assumed automatically. This extends contextual congruence from single-context witnesses to path-composition witnesses.

> **Status:** DERIVED. The homotopy obstruction is a quotient class in $Q^1$ computed from the context action and profile map.

---

## 1.9 — Reflective Congruence Completion (Conditional)

> **CODA-OR / completion bridge material, not Paper 000 core.** This section is the paper's most fragile material and is not part of the foundational finite degree-1 spine. Its main statement is a labeled **conjecture** (Conditional Reflection), pending the open obligation Lemma S6 (§2.4). Nothing in §1.0–§1.8 depends on it; it is retained as conjectural bridge material, not as an established result.

The categorical form of completion is a conditional reflection. A raw contextual system is completed by mapping it to the closest certified congruence-complete system, when finite admissibility hypotheses make that construction exist.

### Admissibility Hypotheses

The reflection exists only on the admissible subcategory $\mathsf{Raw}^{adm}$ where:

* **(H1)** Finite witness enumeration: critical context witnesses are finitely enumerable at each stage.
* **(H2)** Finite admissible generator search class: candidate repair families belong to a finite declared class.
* **(H3)** Termination: the repair procedure is well-founded.
* **(H4)** Deterministic minimality certificates: the selected increment is minimal under a declared finite preorder and carries a replayable minimality certificate.
* **(H5)** Preservation discipline: later steps may not silently erase or identify earlier certified distinctions.

### [CONJECTURE, CONDITIONAL] Conditional Reflection

Assume H1–H5, and assume these hypotheses are stable under morphisms. Then the inclusion $I: \mathsf{Cong}^{adm} \hookrightarrow \mathsf{Raw}^{adm}$ admits a left adjoint $F^{\mathrm{ref}} \dashv I$:
$$\mathrm{Hom}_{\mathsf{Cong}^{adm}}(F^{\mathrm{ref}}(S), M) \cong \mathrm{Hom}_{\mathsf{Raw}^{adm}}(S, I(M)).$$

*Proof sketch / required obligation (pending Lemma S6).*

1. Let $S \in \mathsf{Raw}^{adm}$. We construct the congruence completion $F^{\mathrm{ref}}(S)$ via an inductive sequence of licensed lifts.
2. At step $n$, let $S_n$ be the current system (starting with $S_0 = S$). If $S_n$ contains no context witnesses violating congruence, then $S_n \in \mathsf{Cong}^{adm}$ and we set $F^{\mathrm{ref}}(S) = S_n$.
3. If $S_n$ contains a witness $w$, H1 ensures that the set of witnesses is finitely enumerable. H2 and H4 assert there exists a candidate minimal constructor increment $\Lambda_n$ resolving $w$.
4. Applying the lift contract yields a morphism $\eta_n: S_n \to S_{n+1}$. H5 ensures that this step preserves and refines all existing certified distinctions without silent erasure.
5. The sequence of systems must terminate by H3 because the well-founded repair signature strictly decreases at each step. Thus, we reach a terminal system $S_N$ in finitely many steps, which has no remaining witnesses and is therefore congruence-complete.
6. To show the universal property, let $M \in \mathsf{Cong}^{adm}$ and let $f: S \to I(M)$ be a morphism. Since $M$ has no witnesses, each minimal lift step $\eta_n: S_n \to S_{n+1}$ must factor uniquely through $f_n: S_n \to I(M)$ because the increment is initial among those resolving the witness. By induction, we obtain a unique morphism $\bar f: F^{\mathrm{ref}}(S) \to M$ such that $I(\bar f) \circ \eta = f$, where $\eta = \eta_{N-1} \circ \dots \circ \eta_0$.
   This establishes the natural bijection of hom-sets:
   $$\mathrm{Hom}_{\mathsf{Cong}^{adm}}(F^{\mathrm{ref}}(S), M) \cong \mathrm{Hom}_{\mathsf{Raw}^{adm}}(S, I(M)).$$
Thus $F^{\mathrm{ref}}$ **would be** a left adjoint to the inclusion functor $I$ — *once the initiality obligation is discharged.* Step 6 above assumes, rather than proves, that each minimal lift increment is initial among the increments resolving its witness; that assumption is exactly **Lemma S6 (PL-000-1)**, which is not established here. Until S6 is proven, this is a proof sketch, not a theorem.

### Formalization of Open Lemma S6 (PL-000-1)

To isolate the exact mathematical gap in Step 6, we state the minimal open lemma with full category-theoretic precision:

> **Definition (Minimal Constructor Increment).**  
> Let $S = (V, C, \rho, p) \in \mathsf{Raw}^{adm}$ and let $w = (x, y, c) \in \mathsf{Wit}(S)$ be a critical context witness ($p(x) = p(y)$ but $p(\rho(c)x) \ne p(\rho(c)y)$). A licensed lift increment $\eta: S \to S'$ resolving $w$ is a morphism in $\mathsf{Raw}^{adm}$ such that $p'(\rho'(c)\eta(x)) = p'(\rho'(c)\eta(y))$ or $p'(\eta(x)) \ne p'(\eta(y))$. It is *certified minimal* relative to a declared well-founded linear order $\le_{\mathrm{cert}}$ on candidate increment certificates if $\mathrm{cert}(\eta) \le_{\mathrm{cert}} \mathrm{cert}(\eta')$ for all admissible increments $\eta'$ resolving $w$.
>
> **[OPEN] Open Problem — Lemma S6: Minimal Increment Initiality (PL-000-1)**  
> Let $S \in \mathsf{Raw}^{adm}$, let $w \in \mathsf{Wit}(S)$, and let $\eta: S \to S'$ be the unique certified minimal constructor increment resolving $w$. Prove or refute that for every congruence-complete system $M \in \mathsf{Cong}^{adm}$ and every morphism $f \in \operatorname{Hom}_{\mathsf{Raw}^{adm}}(S, I(M))$, there exists a unique morphism $\bar f \in \operatorname{Hom}_{\mathsf{Cong}^{adm}}(S', M)$ making the following diagram commute:
> $$I(\bar f) \circ \eta = f.$$

### Finite Countermodel Search on Small Contextual Systems

To evaluate whether Lemma S6 holds generally or encounters non-isomorphic completion branches, an exhaustive algorithmic countermodel search was implemented in `code/search_s6_countermodel.py` and tested in `code/test_l000_replay.py`:

```text
+-----------------------------------------------------------------------------------+
|                        FINITE COUNTERMODEL SEARCH ARCHITECTURE                    |
+-----------------------------------------------------------------------------------+
|  Carrier Set:       V = {0, 1, 2} (3 vertices)                                    |
|  Profile Map:       p: V -> {0, 1} with non-trivial profile fibres                |
|  Contexts:          C = {c_A, c_B} acting as permutations / endomorphisms on V    |
|  Critical Witness:  w = (x, y, c) where p(x) = p(y), but p(c(x)) != p(c(y))      |
|                                                                                   |
|  Candidate Increments Resolving w:                                                 |
|    - Increment Lambda_1 (Base Split): splits fiber p^-1(p(x)) into distinct values|
|    - Increment Lambda_2 (Action Merge): merges c-trajectories on x and y          |
|                                                                                   |
|  Target Complete Model M:                                                         |
|    - Congruence-complete system (Wit(M) = empty)                                  |
|                                                                                   |
|  Failure Mode Tested:                                                             |
|    Exists f: S -> M such that no morphism f_bar: S' -> M satisfies f_bar . eta = f|
+-----------------------------------------------------------------------------------+
```

**Computational Results & Morphism Invariant Audit:**

1. Across 216 contextual systems on 3 vertices with 2 context permutations and binary profiles, 192 systems admit critical context witnesses.
2. Under rigorous morphism verification (`find_morphisms(S, S')`), naive candidate lift increments generated by identity vertex maps ($\eta = \mathrm{id}$) fail the morphism criteria of $\mathsf{Raw}^{adm}$: Type A (profile separation) violates congruence preservation $p(x) = p(y) \implies p'(\eta(x)) = p'(\eta(y))$, while Type B (action modification) violates action intertwining $\eta(\rho(c)v) = \rho'(c)\eta(v)$.
3. Consequently, the naive candidate increment family produces 0 valid morphisms in $\mathsf{Raw}^{adm}$ and 0 morphisms are tested in the factorization loop. This naive search is therefore strictly inconclusive: it provides neither refutation nor empirical confirmation of stability, and Lemma S6 remains an open conjecture (PL-000-1).
4. **Strict Scoping:** Conjecture K2 is strictly preserved as `[CONJECTURE, CONDITIONAL]` pending Lemma S6 and cannot be promoted to a theorem without formal proof of initiality or an explicit subcategory restriction.

### Idempotent Closure Operator

*Conditional on the reflection $F^{\mathrm{ref}}\dashv I$ above (hence on Lemma S6),* define $T = I \circ F^{\mathrm{ref}}: \mathsf{Raw}^{adm} \to \mathsf{Raw}^{adm}$. Because $I$ is fully faithful, the counit is an isomorphism, making the monad idempotent: $T \circ T \cong T$. The fixed points of $T$ are exactly the congruence-complete systems:
$$S \text{ is } T\text{-closed} \iff \text{there is no certified context witness } w = (x,y,c).$$

> **Status:** CONJECTURE, CONDITIONAL (pending Lemma S6). The reflection — and hence the idempotent monad — is established only if the initiality obligation S6 is discharged, and only under H1–H5. Outside $\mathsf{Raw}^{adm}$, the completion is not defined. S6 remains an open problem, preserving K2 as a strictly conditional conjecture.

### §1.9.1 — Well-Founded Descent (Instantiation of H3)

The termination hypothesis H3 is instantiated by a finite certified signature
$$\mu(q) = (\Phi\text{-regime}, \Gamma\text{-regime}, \kappa\text{-regime}, \eta)$$
ordered by a finite well-founded relation. Every accepted same-level transition satisfies $\mu(q') \prec \mu(q)$ strictly.

**[PROVEN, CONDITIONAL] Theorem (Finite-Budget Stopping).** Any repair procedure bounded by a finite budget $B$ halts after at most $B$ admitted steps.

**[PROVEN, CONDITIONAL] Theorem (Strict-Descent Termination).** Under finite carriers, finite admissible transitions, and finite well-founded signatures, every accepted strict-descent sequence has a finite length.

**[PROVEN, CONDITIONAL] Theorem (Terminal-Routing Exhaustiveness).** Conditional on a total, verified terminal-policy checker, every stopped run returns exactly one non-authoritative value from this closed type:

```rust
enum GtocTerminal {
    ExactRepair,
    StabilizedSurvivor,
    OpenObstruction,
    OracleNeeded,
    LiftLicenseNeeded,
    Refused,
    Invalid,
    InfrastructureFailure,
}
```

*Proof.*

1. Finite-Budget Stopping follows directly from the declared step bound constraint.
2. Strict-Descent Termination follows because each accepted transition/lift step $\eta_n: S_n \to S_{n+1}$ is guaranteed by the lift contract to strictly decrease the signature: $\mu(S_{n+1}) \prec \mu(S_n)$. A basic property of well-founded posets is that every strictly decreasing chain must be finite. Since the poset of signatures is finite, any descending chain has a finite maximal length.
3. Terminal-Routing Exhaustiveness follows from applying the total terminal-policy boundary to the stopped state. $\square$

> **Status:** DERIVED. The descent signature $\mu$ provides the explicit instantiation of H3. The terminal classification is exhaustive under the stated finiteness assumptions.

---

## 1.10 — Licensed Lift Contracts

A lift is a finite extension $F: \mathcal M_n \to \mathcal M_{n+1}$ with a forgetful comparison $U: \mathcal M_{n+1} \to \mathcal M_n$. A lift contract is $\Lambda = (w, E, m, F, U, \iota, \pi)$, where $w$ is the context witness, $E$ is the exhaustion certificate, $m$ is the minimality certificate, $F$ is the extension, $U$ is the forgetful comparison, and $\iota, \pi$ are the inclusion/projection maps.

A valid lift contract satisfies: (V1) witness validity; (V2) lift morphism validity; (V3) context compatibility; (V4) terminal tag from $\{\mathsf{Resolved}, \mathsf{Refined}, \mathsf{Refused}\}$; (V5) no silent mutation of old certified data; (V6) replayability.

### [PROVEN, CONDITIONAL / DEFINITIONAL] Lemma — Lift Contract Soundness

Let $\Lambda$ be a valid lift contract. Then exactly one of the following holds (principally establishing tag and proof-object exhaustiveness, not full lift soundness without verified semantics):

```rust
enum LiftOutcome {
    Resolved {
        residual_before: ResidualId,
        exact_after: ExactWitness,
        replay: ReplayReceipt,
    },
    Refined {
        residual_before: ResidualId,
        successor_carrier: CarrierHash,
        residual_transport: TransportWitness,
        preservation: PreservationWitness,
    },
    Refused {
        residual_before: ResidualId,
        reason: RefusalCode,
        blocked_obligation: ObligationId,
    },
}
```

1. **Resolved:** the witness is resolved in the lifted system, carrying a specific exact repair proof object.
2. **Refined:** the premise is explicitly split, or the residual witness is explicitly recorded, carrying a structural partition proof object.
3. **Refused:** the contract returns typed refusal without claiming lift authority, carrying a failure certificate proof object.

Therefore a valid lift contract cannot silently leave the original witnessed non-congruence unresolved and uncertified.

*Proof.* Let $\Lambda$ be a valid lift contract for a witness $w$ in system $S$.

1. By the definition of contract validity, the contract must return a tagged result from the set $\{\mathsf{Resolved}, \mathsf{Refined}, \mathsf{Refused}\}$, each demanding a corresponding tag-specific proof object.
2. If the tag is $\mathsf{Resolved}$, the lift morphism maps the witness to an exact or resolved relation, meaning the anomaly is resolved. The returned proof object certifies this exactness.
3. If the tag is $\mathsf{Refined}$, the system structure is updated to explicitly partition the context or register the residual witness, certifying the remaining obstruction. The returned proof object certifies the partition.
4. If the tag is $\mathsf{Refused}$, the contract explicitly refuses to assert lift authority, returning a typed refusal signature with a failure certificate.
5. Since these tags partition the possible outcomes of a valid contract execution, and none of these outcomes allow the witness to remain in the active system without being either resolved, refined, or explicitly refused, the contract cannot leave the non-congruence unresolved and uncertified. $\square$

> **Status:** DERIVED. The soundness follows from the terminal tag requirement and the replayability condition.

---

## 2.0 — Extended Cohomology of Finite Simplicial and Cell Complexes

While Part 1 established the finite obstruction calculus for degree-1 residuals on a 2-truncated carrier $(C^0, C^1, C^2)$, the combinatorial structure of inconsistency generalizes naturally to arbitrary finite simplicial complexes $K = (V, \Sigma)$ and regular cell complexes.

### [DEFINITION] Finite Simplicial Complex and Free Cochain Spaces (Claim L1)

Let $V = \{v_0, v_1, \dots, v_n\}$ be a finite set of vertices equipped with a fixed total ordering $v_0 < v_1 < \dots < v_n$. An **abstract simplicial complex** $K = (V, \Sigma)$ is a collection of non-empty subsets $\Sigma \subseteq \mathcal{P}(V)$ such that:

1. For every $v \in V$, $\{v\} \in \Sigma$.
2. If $\sigma \in \Sigma$ and $\tau \subseteq \sigma$ with $\tau \ne \emptyset$, then $\tau \in \Sigma$.

A simplex $\sigma \in \Sigma$ containing $k+1$ vertices is called a $k$-simplex, denoted $\sigma = [v_{i_0}, v_{i_1}, \dots, v_{i_k}]$ with $v_{i_0} < v_{i_1} < \dots < v_{i_k}$. The collection of all $k$-simplices is denoted $\Sigma_k$.

For any commutative ring $R$ (with $R = \mathbb{Q}$ or finite cyclic group $\mathbb{Z}_p$), the **$k$-chain space** $C_k(K; R)$ is the free $R$-module generated by $\Sigma_k$:
$$
C_k(K; R) = \bigoplus_{\sigma \in \Sigma_k} R \, \sigma.
$$
The **simplicial boundary operator** $\partial_k: C_k(K; R) \to C_{k-1}(K; R)$ is the $R$-linear map defined on basis simplices by:
$$
\partial_k [v_0, v_1, \dots, v_k] = \sum_{i=0}^k (-1)^i [v_0, \dots, \widehat{v_i}, \dots, v_k],
$$
where $\widehat{v_i}$ denotes omission of vertex $v_i$. For $k = 0$, $\partial_0 \equiv 0$.

The **$k$-cochain space** $C^k(K; R)$ is the algebraic dual module:
$$
C^k(K; R) = \operatorname{Hom}_R(C_k(K; R), R) \cong R^{|\Sigma_k|},
$$
equipped with the dual basis $\{e_\sigma^* : \sigma \in \Sigma_k\}$. The **coboundary operator** $\delta^k: C^k(K; R) \to C^{k+1}(K; R)$ is the algebraic adjoint of $\partial_{k+1}$:
$$
\langle \delta^k \psi, \tau \rangle = \langle \psi, \partial_{k+1} \tau \rangle \quad \forall \psi \in C^k(K; R), \ \tau \in C_{k+1}(K; R).
$$
Explicitly, on any oriented $(k+1)$-simplex $\tau = [v_0, v_1, \dots, v_{k+1}]$:
$$
(\delta^k \psi)([v_0, \dots, v_{k+1}]) = \sum_{i=0}^{k+1} (-1)^i \psi([v_0, \dots, \widehat{v_i}, \dots, v_{k+1}]).
$$

### [PROVEN] Theorem — Boundary and Coboundary Nilpotency (Claim L2)

For every $k \ge 1$, the boundary and coboundary operators satisfy:
$$
\partial_{k-1} \circ \partial_k = 0 \quad \text{and} \quad \delta^k \circ \delta^{k-1} = 0.
$$

*Proof.* Let $\sigma = [v_0, v_1, \dots, v_k] \in \Sigma_k$. Applying $\partial_k$ followed by $\partial_{k-1}$:
$$
\begin{aligned}
\partial_{k-1}(\partial_k \sigma) &= \partial_{k-1} \left( \sum_{i=0}^k (-1)^i [v_0, \dots, \widehat{v_i}, \dots, v_k] \right) \\
&= \sum_{i=0}^k (-1)^i \left( \sum_{j < i} (-1)^j [v_0, \dots, \widehat{v_j}, \dots, \widehat{v_i}, \dots, v_k] + \sum_{j > i} (-1)^{j-1} [v_0, \dots, \widehat{v_i}, \dots, \widehat{v_j}, \dots, v_k] \right).
\end{aligned}
$$
Every pair of indices $\{j, i\}$ with $0 \le j < i \le k$ appears exactly twice in this expansion:

* Once from omitting $v_i$ first and then $v_j$, with sign $(-1)^i (-1)^j = (-1)^{i+j}$;
* Once from omitting $v_j$ first and then $v_i$, where $v_i$ has shifted to index $i-1$, with sign $(-1)^j (-1)^{i-1} = -(-1)^{i+j}$.

The signs are opposite and sum to zero for every pair, proving $\partial_{k-1} \circ \partial_k = 0$.

For the coboundary operator, let $\psi \in C^{k-1}(K; R)$ and $\tau \in C_{k+1}(K; R)$. By adjoint duality:
$$
\langle (\delta^k \circ \delta^{k-1}) \psi, \tau \rangle = \langle \delta^{k-1} \psi, \partial_{k+1} \tau \rangle = \langle \psi, \partial_k(\partial_{k+1} \tau) \rangle = \langle \psi, 0 \rangle = 0.
$$
Since this holds for all $\tau$, $\delta^k \circ \delta^{k-1} = 0$. $\square$

### [PROVEN] Definition & Proposition — Degree-$k$ Quotient Residual Space & Descended Closure (Claim L3)

For each degree $k \ge 0$:

1. The **exact cochains (gauge-removable residuals)** are $B^k(K; R) = \operatorname{im}(\delta^{k-1}) \subseteq C^k(K; R)$ (with $B^0 \equiv 0$).
2. The **closed cochains (cocycles)** are $Z^k(K; R) = \ker(\delta^k) \subseteq C^k(K; R)$.
3. The **degree-$k$ quotient residual space** is:
   $$
   Q^k(K; R) = C^k(K; R) / \operatorname{im}(\delta^{k-1}) = C^k(K; R) / B^k(K; R).
   $$
4. The **descended closure map** is:
   $$
   \kappa^k: Q^k(K; R) \longrightarrow C^{k+1}(K; R), \qquad \kappa^k([h]) = \delta^k h.
   $$

*Proof of Well-Definedness.* Suppose $[h_1] = [h_2]$ in $Q^k(K; R)$. Then $h_1 - h_2 \in \operatorname{im}(\delta^{k-1})$, meaning there exists $\alpha \in C^{k-1}(K; R)$ such that $h_1 = h_2 + \delta^{k-1} \alpha$.
Applying $\delta^k$:
$$
\delta^k h_1 = \delta^k(h_2 + \delta^{k-1} \alpha) = \delta^k h_2 + (\delta^k \circ \delta^{k-1}) \alpha = \delta^k h_2 + 0 = \delta^k h_2.
$$
Thus $\kappa^k([h_1]) = \kappa^k([h_2])$, and $\kappa^k$ is well-defined. $\square$

### [PROVEN] Theorem — Degree-$k$ Exact Sequence (Claim L4)

For every degree $k \ge 0$, there is a canonical short exact sequence of $R$-modules:
$$
0 \longrightarrow H^k(K; R) \overset{\iota}{\longrightarrow} Q^k(K; R) \overset{\kappa^k}{\longrightarrow} \operatorname{im}(\delta^k) \longrightarrow 0,
$$
where $H^k(K; R) = Z^k(K; R) / B^k(K; R)$ is the degree-$k$ simplicial cohomology module, and $\iota: H^k(K; R) \hookrightarrow Q^k(K; R)$ is the natural inclusion $\iota(h + B^k) = [h]$.

*Proof.* We verify exactness at each term:

1. **Injectivity of $\iota$:** Let $h + B^k \in H^k(K; R)$ satisfy $\iota(h + B^k) = 0$ in $Q^k(K; R)$. By definition of $Q^k$, $[h] = 0 \iff h \in B^k(K; R)$. Thus $h + B^k = 0$ in $H^k(K; R)$, so $\ker(\iota) = 0$.
2. **Exactness at $Q^k(K; R)$ ($\operatorname{im}(\iota) = \ker(\kappa^k)$):**
   By definition of $\kappa^k$, $[h] \in \ker(\kappa^k) \iff \kappa^k([h]) = 0 \iff \delta^k h = 0 \iff h \in Z^k(K; R)$.
   Since $h \in Z^k(K; R)$, $h$ represents a cohomology class $h + B^k \in H^k(K; R)$, so $[h] = \iota(h + B^k) \in \operatorname{im}(\iota)$.
   Conversely, for any $z + B^k \in H^k(K; R)$, $\kappa^k(\iota(z + B^k)) = \kappa^k([z]) = \delta^k z = 0$ since $z \in Z^k$. Hence $\operatorname{im}(\iota) = \ker(\kappa^k)$.
3. **Surjectivity of $\kappa^k$ onto $\operatorname{im}(\delta^k)$:**
   By definition, the codomain is restricted to $\operatorname{im}(\delta^k) \subseteq C^{k+1}(K; R)$. For any $w \in \operatorname{im}(\delta^k)$, there exists $h \in C^k(K; R)$ such that $w = \delta^k h$. Then $[h] \in Q^k(K; R)$ satisfies $\kappa^k([h]) = \delta^k h = w$. Thus $\kappa^k$ is surjective onto $\operatorname{im}(\delta^k)$. $\square$

### [PROVEN, CONDITIONAL] Theorem — Generalized Theorem E: Degree-$k$ Signature Bounds (Claim L5)

Let $R = \mathbb{R}$ (or $\mathbb{Q}$ with exact rational arithmetic). Equip $C^k(K)$ and $C^{k+1}(K)$ with weighted $\ell^1$ norms:
$$
\|\psi\|_1 = \sum_{\sigma \in \Sigma_k} w_\sigma |\psi(\sigma)|, \qquad w_\sigma > 0.
$$
Define the degree-$k$ obstruction signature $(\Phi_k, \Gamma_{k+1}, R_{cl}^{(k)})$ by:
$$
\Phi_k([h]) = \inf_{\alpha \in C^{k-1}(K)} \|h - \delta^{k-1} \alpha\|_1, \qquad \Gamma_{k+1}([h]) = \|\delta^k h\|_1, \qquad R_{cl}^{(k)}([h]) = \frac{\Gamma_{k+1}([h])}{\Phi_k([h])} \quad (\text{for } \Phi_k([h]) > 0).
$$
Then:

1. $\Phi_k([h]) \ge 0$, and $\Phi_k([h]) = 0 \iff [h] = 0$ (residual is removable gauge).
2. $\Gamma_{k+1}([h]) \ge 0$, and $\Gamma_{k+1}([h]) = 0 \iff [h] \in H^k(K)$ (residual is a closed obstruction).
3. The closure charge satisfies the uniform upper bound:
   $$
   \Gamma_{k+1}([h]) \le \|\delta^k\|_{1 \to 1} \Phi_k([h]),
   $$
   where $\|\delta^k\|_{1 \to 1} = \sup_{\|\psi\|_1 = 1} \|\delta^k \psi\|_1 < \infty$ is the induced operator norm.
4. For all non-zero classes $[h] \ne 0$, the closure ratio is bounded by:
   $$
   0 \le R_{cl}^{(k)}([h]) \le \|\delta^k\|_{1 \to 1}.
   $$

*Proof.*

1. The infimum of non-negative terms is non-negative, so $\Phi_k([h]) \ge 0$. Since $C^k(K)$ is finite-dimensional, $\operatorname{im}(\delta^{k-1})$ is a closed linear subspace. Therefore $\inf_\alpha \|h - \delta^{k-1}\alpha\|_1 = 0 \iff h \in \overline{\operatorname{im}(\delta^{k-1})} = \operatorname{im}(\delta^{k-1}) \iff [h] = 0$.
2. $\Gamma_{k+1}([h]) = \|\delta^k h\|_1 \ge 0$. By norm faithfulness, $\|\delta^k h\|_1 = 0 \iff \delta^k h = 0 \iff h \in Z^k(K) \iff [h] \in \ker(\kappa^k) = H^k(K)$.
3. For any candidate potential $\alpha \in C^{k-1}(K)$, by nilpotency $\delta^k \delta^{k-1} \alpha = 0$:
   $$
   \delta^k(h - \delta^{k-1} \alpha) = \delta^k h.
   $$
   Taking the $\ell^1$ norm:
   $$
   \|\delta^k h\|_1 = \|\delta^k(h - \delta^{k-1} \alpha)\|_1 \le \|\delta^k\|_{1 \to 1} \|h - \delta^{k-1} \alpha\|_1.
   $$
   Since this inequality holds for every $\alpha \in C^{k-1}(K)$, taking the infimum over all $\alpha$ on the right-hand side yields:
   $$
   \Gamma_{k+1}([h]) = \|\delta^k h\|_1 \le \|\delta^k\|_{1 \to 1} \inf_{\alpha \in C^{k-1}} \|h - \delta^{k-1}\alpha\|_1 = \|\delta^k\|_{1 \to 1} \Phi_k([h]).
   $$
4. Dividing both sides by $\Phi_k([h]) > 0$ yields $0 \le R_{cl}^{(k)}([h]) \le \|\delta^k\|_{1 \to 1}$. $\square$

### [STANDARD / PROVEN] Theorem — Finite Torsion Coefficients $\mathbb{Z}_p$ & Bockstein Homomorphism (Claim L6)

When cochain coefficients are evaluated in a finite field $\mathbb{F}_p \cong \mathbb{Z}_p = \mathbb{Z}/p\mathbb{Z}$ for a prime $p$:

1. The Universal Coefficient Theorem for cohomology over $\mathbb{Z}_p$ yields the split exact sequence:
   $$
   0 \longrightarrow \operatorname{Ext}^1(H_{k-1}(K; \mathbb{Z}), \mathbb{Z}_p) \longrightarrow H^k(K; \mathbb{Z}_p) \longrightarrow \operatorname{Hom}(H_k(K; \mathbb{Z}), \mathbb{Z}_p) \longrightarrow 0.
   $$
2. Associated with the short exact sequence of coefficients $0 \to \mathbb{Z}_p \xrightarrow{\times p} \mathbb{Z}_{p^2} \to \mathbb{Z}_p \to 0$, there is a connecting homomorphism (the **Bockstein homomorphism**):
   $$
   \beta: H^k(K; \mathbb{Z}_p) \longrightarrow H^{k+1}(K; \mathbb{Z}_p).
   $$
   For any cocycle $c \in Z^k(K; \mathbb{Z}_p)$, let $\widetilde{c} \in C^k(K; \mathbb{Z})$ be an integral lift. Then $\delta^k \widetilde{c} \equiv 0 \pmod p$, so $\frac{1}{p}\delta^k \widetilde{c} \in C^{k+1}(K; \mathbb{Z})$ is well-defined, and:
   $$
   \beta([c]) = \left[ \frac{1}{p} \delta^k \widetilde{c} \pmod p \right] \in H^{k+1}(K; \mathbb{Z}_p).
   $$
3. **Discrete Torsion Obstruction Witness:** A concrete minimal 6-vertex triangulation of the real projective plane $\mathbb{R}P^2$ is defined by the vertex set $V = \{0, 1, 2, 3, 4, 5\}$, the 15 edges formed by pairs, and the 10 triangular 2-faces:
   $$
   \{(0,1,2), (0,2,3), (0,3,4), (0,4,5), (0,5,1), (1,2,4), (2,3,5), (3,4,1), (4,5,2), (5,1,3)\}.
   $$
   Its chain complexes satisfy $d_1 \circ d_2 = 0$ identically. Computing ranks over $\mathbb{Q}$ and the finite field $\mathbb{F}_2 \cong \mathbb{Z}_2$:
   $$
   \begin{aligned}
   H_1(\mathbb{R}P^2; \mathbb{Z}) &\cong \mathbb{Z}_2, \quad H_2(\mathbb{R}P^2; \mathbb{Z}) = 0; \\
   H^1(\mathbb{R}P^2; \mathbb{Q}) &= 0, \quad H^2(\mathbb{R}P^2; \mathbb{Q}) = 0; \\
   H^1(\mathbb{R}P^2; \mathbb{Z}_2) &\cong \mathbb{Z}_2, \quad H^2(\mathbb{R}P^2; \mathbb{Z}_2) \cong \mathbb{Z}_2.
   \end{aligned}
   $$
   Consequently, the non-zero mod-2 class $[c] \in H^1(\mathbb{R}P^2; \mathbb{Z}_2)$ has an integral lift $\widetilde{c} \in C^1(\mathbb{R}P^2; \mathbb{Z})$ whose coboundary $\delta^1 \widetilde{c} = (0,\dots,0,2) \ne 0$ is twice an integral 2-cochain; the mod-2 reduction of this half-coboundary represents the non-zero Bockstein class $\beta([c]) \ne 0 \in H^2(\mathbb{R}P^2; \mathbb{Z}_2)$. Over $\mathbb{Q}$, $\widetilde{c}$ is not a rational cocycle ($\delta^1 \widetilde{c} \ne 0$) and not a rational coboundary ($\operatorname{rank}_{\mathbb{Q}}([\delta^0 \mid \widetilde{c}]) = 6 > 5 = \operatorname{rank}_{\mathbb{Q}}(\delta^0)$), reflecting the fact that rational cohomology $H^1(\mathbb{R}P^2; \mathbb{Q}) = 0$ contains no corresponding non-zero degree-1 class. This concrete witness is mechanized and verifiable via `compute_rp2_torsion_witness()` in `code/l000_replay.py`.

*Proof.* Standard homological algebra applied to finite complexes (Mac Lane 1995 §V.3). In a finite complex, $H_{k-1}(K; \mathbb{Z}) \cong \mathbb{Z}^r \oplus \bigoplus_i \mathbb{Z}_{p_i^{e_i}}$. The functor $\operatorname{Ext}^1(-, \mathbb{Z}_p)$ extracts exactly the $p$-torsion summands. For $\mathbb{R}P^2$, $H_1 = \mathbb{Z}_2$, so $\operatorname{Ext}^1(\mathbb{Z}_2, \mathbb{Z}_2) \cong \mathbb{Z}_2$, producing $H^2(\mathbb{R}P^2; \mathbb{Z}_2) \cong \mathbb{Z}_2$ even though $H_2 = 0$. For the concrete 6-vertex complex above, boundary matrices $d_1 \in \mathbb{Z}^{6 \times 15}$ and $d_2 \in \mathbb{Z}^{15 \times 10}$ satisfy $d_1 d_2 = 0$, $\operatorname{rank}_{\mathbb{Q}}(d_1) = 5$, $\operatorname{rank}_{\mathbb{Q}}(d_2) = 10 \implies \dim H_1(\mathbb{Q}) = 15 - 5 - 10 = 0$, while $\operatorname{rank}_{\mathbb{F}_2}(d_1) = 5$, $\operatorname{rank}_{\mathbb{F}_2}(d_2) = 9 \implies \dim H_1(\mathbb{F}_2) = 15 - 5 - 9 = 1$ and $\dim H_2(\mathbb{F}_2) = 10 - 9 = 1$. The connecting Bockstein homomorphism maps the non-zero generator of $H^1(\mathbb{Z}_2)$ to the fundamental class in $H^2(\mathbb{Z}_2)$, confirming $\beta \ne 0$. $\square$

### [DEFINITION / PROVEN] Theorem — Discrete Holonomy and Combinatorial Curvature (Claim L7)

Let $G$ be a discrete group or matrix Lie group. A **discrete connection** is a 1-cochain $U \in C^1(K; G)$ assigning group elements to directed 1-simplices, subject to the inversion relation $U([v_j, v_i]) = U([v_i, v_j])^{-1}$.

1. For any oriented 2-simplex $\sigma = [v_0, v_1, v_2]$, the **combinatorial holonomy** is the cyclic product:
   $$
   H(\sigma) = U([v_0, v_1]) \, U([v_1, v_2]) \, U([v_0, v_2])^{-1} \in G.
   $$
2. For abelian gauge group $G = U(1) \cong \mathbb{R}/2\pi\mathbb{Z}$ with edge field $A \in C^1(K; \mathbb{R})$ such that $U(e) = \exp(i A(e))$:
   $$
   H(\sigma) = \exp(i (\delta^1 A)(\sigma)).
   $$
   The **combinatorial curvature 2-cochain** is $F \in C^2(K; \mathbb{R}/2\pi\mathbb{Z})$ defined by:
   $$
   F(\sigma) = (\delta^1 A)(\sigma) \pmod{2\pi}.
   $$
3. The connection is flat ($H(\sigma) = \mathbf{1}$ for all $\sigma$) if and only if $F \equiv 0$, which holds if and only if $[A] \in H^1(K; \mathbb{R}/2\pi\mathbb{Z})$. Thus, the descended closure map $\kappa^1([A]) = F$ is precisely the discrete field strength curvature.

---

## 2.1 — Discrete Mathematical Physics and Combinatorial Conservation Laws

In continuum field theory, gauge theories rely on Lie-algebra valued differential forms and smooth manifolds. On a declared finite complex $K = (V, \Sigma)$, the cohomological split $Q^1 = C^1 / \operatorname{im}(d_0)$ provides an exact, discrete foundation for mathematical physics without invoking continuum limits, differential equations, or unverified field smoothings.

### [PROVEN, CONDITIONAL] Theorem — Discrete Gauge Orbits as Quotient Moduli (Claim M1)

Let $C^0(K; \mathbb{R})$ represent the vector space of local gauge transformations $\lambda: V \to \mathbb{R}$. A gauge potential $A \in C^1(K; \mathbb{R})$ transforms under a gauge transformation $\lambda$ by:
$$
A \mapsto A' = A + d_0 \lambda, \qquad A'([u, v]) = A([u, v]) + \lambda(v) - \lambda(u).
$$

1. The **physical gauge orbit space** is the quotient of configuration space by local gauge transformations:
   $$
   \mathcal{M}_{\text{gauge}} = C^1(K; \mathbb{R}) / \operatorname{im}(d_0) \equiv Q^1(K).
   $$
2. Any gauge-invariant observable $\mathcal{F}: C^1(K; \mathbb{R}) \to \mathbb{R}$ satisfying $\mathcal{F}(A + d_0 \lambda) = \mathcal{F}(A)$ descends uniquely to a functional $\widetilde{\mathcal{F}}: Q^1(K) \to \mathbb{R}$.
3. In particular, for any 1-cycle $\gamma = \sum_e c_e e \in Z_1(K)$ with $\partial_1 \gamma = 0$, the Wilson loop observable:
   $$
   W_\gamma(A) = \exp\left( i \langle A, \gamma \rangle \right)
   $$
   is strictly gauge-invariant, because $\langle A + d_0 \lambda, \gamma \rangle = \langle A, \gamma \rangle + \langle \lambda, \partial_1 \gamma \rangle = \langle A, \gamma \rangle + 0$.
4. The closure charge $\Gamma_2([A]) = \|d_1 A\|_1$ is strictly gauge-invariant and measures the total magnetic flux mass of the gauge orbit $[A] \in Q^1(K)$.

*Proof.* Follows directly from linear algebra on the cochain spaces: gauge orbits are the affine cosets $A + \operatorname{im}(d_0)$, which form the elements of the quotient space $Q^1(K) = C^1(K)/\operatorname{im}(d_0)$. $\square$

### [DEFINITION] Discrete Divergence and Gauss Law Constraint (Claim M2)

Equip $C^0(K)$ and $C^1(K)$ with the standard Euclidean inner products $\langle f, g \rangle_0 = \sum_{v \in V} f(v) g(v)$ and $\langle A, B \rangle_1 = \sum_{e \in E} A(e) B(e)$.
The **coboundary adjoint operator** $d_0^*: C^1(K) \to C^0(K)$ is defined by the adjoint identity $\langle d_0^* E, f \rangle_0 = \langle E, d_0 f \rangle_1$ for all $E \in C^1(K)$ and $f \in C^0(K)$.
Explicitly, $d_0^*$ computes the **discrete divergence** of an edge vector field $E \in C^1(K)$ at each vertex $v \in V$:
$$
(d_0^* E)(v) = \sum_{u: (u \to v) \in E} E(u \to v) - \sum_{w: (v \to w) \in E} E(v \to w).
$$
Let $\rho \in C^0(K)$ be a declared static charge distribution. The **discrete Gauss law constraint** is the linear operator equation:
$$
d_0^* E = \rho.
$$

### [PROVEN] Theorem — Combinatorial Charge Conservation via $d_0 \mathbf{1} = 0$ (Claim M3)

Let $K$ be a finite connected simplicial complex.

1. The constant cochain $\mathbf{1} \in C^0(K)$ defined by $\mathbf{1}(v) = 1$ for all $v \in V$ lies in the kernel of $d_0$:
   $$
   d_0 \mathbf{1} = \mathbf{0} \in C^1(K).
   $$
2. On any closed finite complex, a charge distribution $\rho \in C^0(K)$ admits an electric flux solution $E \in C^1(K)$ to the discrete Gauss law $d_0^* E = \rho$ only if the **total net charge vanishes identically**:
   $$
   \sum_{v \in V} \rho(v) = 0.
   $$
3. In the primal-dual duality theorem (Theorem H1), $\Phi_1([A]) = \max_\psi \{ \langle \psi, A \rangle : \|\psi\|_\infty \le 1, \ d_0^* \psi = 0 \}$. The feasible dual witness set consists precisely of the **divergence-free electric flux configurations** (sourceless fields satisfying the homogeneous Gauss law $d_0^* \psi = 0$).

*Proof.*

1. For any directed edge $e = (u \to v)$:
   $$
   (d_0 \mathbf{1})(e) = \mathbf{1}(v) - \mathbf{1}(u) = 1 - 1 = 0.
   $$
   Thus $d_0 \mathbf{1} = \mathbf{0}$.
2. If $d_0^* E = \rho$, taking the inner product with $\mathbf{1}$:
   $$
   \sum_{v \in V} \rho(v) = \langle \mathbf{1}, \rho \rangle_0 = \langle \mathbf{1}, d_0^* E \rangle_0 = \langle d_0 \mathbf{1}, E \rangle_1 = \langle \mathbf{0}, E \rangle_1 = 0.
   $$
   This is an exact algebraic identity holding on any finite complex, without requiring continuous divergence theorems.
3. The constraint $d_0^* \psi = 0$ in the dual problem is the formal transpose condition defining $\ker(d_0^*)$, which is identical to the homogeneous discrete Gauss law. $\square$

### [PROVEN] Theorem — Discrete Bianchi Identity and Absence of Monopoles (Claim M4)

Let $K$ be a finite 3-complex containing 3-simplices $\tau = [v_0, v_1, v_2, v_3] \in \Sigma_3$. Let $A \in C^1(K)$ be an arbitrary gauge potential, and let $F = d_1 A \in C^2(K)$ be the discrete curvature 2-cochain.

1. The **discrete Bianchi identity** holds identically in $C^3(K)$:
   $$
   d_2 F = d_2 (d_1 A) \equiv 0.
   $$
2. *Combinatorial Interpretation:* The boundary of any 3-simplex $\tau$ consists of four oriented 2-faces: $\partial_3 \tau = \sigma_0 - \sigma_1 + \sigma_2 - \sigma_3$. The total signed magnetic flux exiting the boundary of any 3-cell vanishes identically:
   $$
   \sum_{i=0}^3 (-1)^i F([v_0, \dots, \widehat{v_i}, \dots, v_3]) = 0.
   $$
   Consequently, exact cochain gauge connections possess zero discrete magnetic monopoles.

*Proof.* Follows directly from the coboundary nilpotency $d_2 \circ d_1 = 0$ established in Theorem L2: $\langle d_2 F, \tau \rangle = \langle d_2(d_1 A), \tau \rangle = \langle A, \partial_2(\partial_3 \tau) \rangle = \langle A, 0 \rangle = 0$. $\square$

### [PROVEN] Theorem — Combinatorial Continuity Equation and Discrete Noether Laws (Claim M5)

Let discrete time be indexed by integers $t \in \mathbb{Z}$. Consider a time-dependent charge distribution $\rho_t \in C^0(K)$ and a current cochain $J_t \in C^1(K)$.

1. The **discrete continuity equation** is:
   $$
   \rho_{t+1}(v) - \rho_t(v) + (d_0^* J_t)(v) = 0 \quad \forall v \in V.
   $$
2. The total mass $M_t = \sum_{v \in V} \rho_t(v)$ is an exact conserved quantity across all discrete clock steps:
   $$
   M_{t+1} = M_t \quad \forall t \in \mathbb{Z},
   $$
   without taking any continuous time limit $\Delta t \to 0$.
3. *Discrete Noether Correspondence (Commuting Invariant Projection):* Let $\operatorname{Aut}(K)$ be the finite group of simplicial automorphisms $\pi: K \to K$ commuting with boundary operators: $\pi \circ \partial_k = \partial_k \circ \pi$. If an evaluation cost functional $\mathcal{J}: C^k(K) \to \mathbb{R}$ is invariant under an automorphism subgroup $H \le \operatorname{Aut}(K)$ ($\mathcal{J}(\pi^* \psi) = \mathcal{J}(\psi)$ for all $\pi \in H$), then the projection onto the $H$-invariant cochain subspace:
   $$
   P_H(\psi) = \frac{1}{|H|} \sum_{\pi \in H} \pi^* \psi
   $$
   commutes with any $H$-equivariant discrete update map $T: C^k(K) \to C^k(K)$ (satisfying $T \circ \pi^* = \pi^* \circ T$ for all $\pi \in H$):
   $$
   P_H(T(\psi)) = T(P_H(\psi)).
   $$
   Consequently, the $H$-invariant subspace $C^k(K)^H = \operatorname{im}(P_H)$ is invariant under the dynamics ($T(C^k(K)^H) \subseteq C^k(K)^H$). The projected quantity $P_H(\psi)$ is strictly conserved under updates ($P_H(T\psi) = P_H(\psi)$) when the update rule leaves the projected component stationary ($P_H \circ T = P_H$), as in normalized gauge projections or Hamiltonian flows.

*Proof.*
Summing the discrete continuity equation over all vertices:
$$
M_{t+1} - M_t = \sum_{v \in V} (\rho_{t+1}(v) - \rho_t(v)) = -\sum_{v \in V} (d_0^* J_t)(v) = -\langle \mathbf{1}, d_0^* J_t \rangle_0 = -\langle d_0 \mathbf{1}, J_t \rangle_1 = 0,
$$
since $d_0 \mathbf{1} = \mathbf{0}$. For the Noether correspondence, if an update rule $T: C^k \to C^k$ commutes with all $\pi \in H$ ($\pi^* \circ T = T \circ \pi^*$), then:
$$
P_H(T(\psi)) = \frac{1}{|H|}\sum_{\pi \in H} \pi^*(T(\psi)) = \frac{1}{|H|}\sum_{\pi \in H} T(\pi^* \psi) = T\left(\frac{1}{|H|}\sum_{\pi \in H} \pi^* \psi\right) = T(P_H(\psi)),
$$
proving that $P_H$ and $T$ commute and that $C^k(K)^H$ is a stable invariant subspace. If additionally $P_H \circ T = P_H$, then $P_H(T\psi) = P_H(\psi)$ identically. $\square$

---

## 2.2 — Finite Quantum Obstruction Calculus and Non-Commutative ℓ¹ Structure

While the scalar obstruction calculus operates over abelian coefficient groups ($\mathbb{R}, \mathbb{Q}, \mathbb{Z}_p$), quantum evaluation systems introduce non-commutative matrix algebras, projective representations, and trace-norm projections. Here we formalize the finite quantum obstruction calculus, establishing its exact non-commutative Fenchel duality and proving that quantum observer channels satisfy non-commutative observer passivity.

### [DEFINITION] Local Matrix Algebras and Bundles of Quantum Observables (Claim N1)

Let $K = (V, E)$ be a finite evaluation graph.

1. To each vertex $v \in V$, associate a finite-dimensional complex Hilbert space $\mathcal{H}_v \cong \mathbb{C}^{d_v}$ with dimension $d_v < \infty$.
2. The **local observable algebra** at $v$ is the matrix $C^*$-algebra $\mathcal{A}_v = \mathcal{B}(\mathcal{H}_v) = M_{d_v}(\mathbb{C})$.
3. The **quantum state space** at $v$ is the convex set of density matrices:
   $$
   \mathcal{S}(\mathcal{H}_v) = \{ \rho \in \mathcal{A}_v : \rho \ge 0, \ \operatorname{Tr}(\rho) = 1 \}.
   $$
4. A **directed quantum channel** on an edge $e = (u \to v)$ is a completely positive, trace-preserving (CPTP) linear map $\mathcal{E}_e: \mathcal{B}(\mathcal{H}_u) \to \mathcal{B}(\mathcal{H}_v)$, satisfying $\operatorname{Tr}(\mathcal{E}_e(X)) = \operatorname{Tr}(X)$ for all $X \in \mathcal{B}(\mathcal{H}_u)$.

### [PROVEN, CONDITIONAL] Theorem — Quantum Phase 2-Cocycles and Klein-4 Pauli Obstruction (Claim N2)

Let $G$ be a finite discrete symmetry group acting projectively on a Hilbert space $\mathcal{H}$.

1. A **projective unitary representation** of $G$ is a mapping $U: G \to \mathcal{U}(\mathcal{H})$ such that:
   $$
   U(g) U(h) = \omega(g, h) U(gh) \quad \forall g, h \in G,
   $$
   where $\omega: G \times G \to U(1)$ is a phase function.
2. Associativity of operator multiplication $(U(g) U(h)) U(k) = U(g) (U(h) U(k))$ forces $\omega$ to satisfy the **group 2-cocycle identity**:
   $$
   \omega(g, h) \, \omega(gh, k) = \omega(g, hk) \, \omega(h, k) \quad \forall g, h, k \in G.
   $$
3. A local re-phasing of basis vectors $U(g) \mapsto \lambda(g) U(g)$ with $\lambda: G \to U(1)$ transforms $\omega$ by the coboundary:
   $$
   \omega'(g, h) = \omega(g, h) \frac{\lambda(g) \lambda(h)}{\lambda(gh)} = \omega(g, h) (\delta^1 \lambda)(g, h).
   $$
4. The cohomology class $[\omega] \in H^2(G; U(1))$ is the **quantum phase obstruction**. Linear representation lifting is possible if and only if $[\omega] = 0$.
5. **Finite Witness (Klein Four-Group Pauli Obstruction):**
   Let $G = \mathbb{Z}_2 \times \mathbb{Z}_2 = \{e, x, z, xz\}$. The group cohomology is $H^2(\mathbb{Z}_2 \times \mathbb{Z}_2; U(1)) \cong \mathbb{Z}_2$.
   On $\mathcal{H} = \mathbb{C}^2$, define the projective representation via Pauli matrices:
   $$
   U(x) = \sigma_x = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \quad U(z) = \sigma_z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}, \quad U(xz) = i \sigma_x \sigma_z = \sigma_y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}, \quad U(e) = I_2.
   $$
   Since $\sigma_x \sigma_z = -\sigma_z \sigma_x = -i \sigma_y = -U(xz)$ and $\sigma_z \sigma_x = i \sigma_y = U(xz)$, the phases are $\omega(x, z) = -1$ (or $-i$ under standard projective conventions) and $\omega(z, x) = 1$ (or $i$), yielding the gauge-invariant phase ratio:
   $$
   \frac{\omega(x, z)}{\omega(z, x)} = \frac{U(x) U(z) U(xz)^{-1}}{U(z) U(x) U(xz)^{-1}} = -1.
   $$
   Under any 1-coboundary re-phasing $\lambda$, $(\delta^1 \lambda)(x, z) = (\delta^1 \lambda)(z, x)$ because $G$ is abelian ($xz = zx$). Thus the phase ratio $\frac{\omega'(x, z)}{\omega'(z, x)} = \frac{\omega(x, z)}{\omega(z, x)} = -1$ is strictly gauge-invariant, proving $[\omega] \ne 0 \in H^2(\mathbb{Z}_2 \times \mathbb{Z}_2; U(1))$. This establishes an exact, finite-dimensional non-zero quantum obstruction witness.

*Proof.* The 2-cocycle condition follows from associativity:
$$
(U(g) U(h)) U(k) = \omega(g, h) U(gh) U(k) = \omega(g, h) \omega(gh, k) U(ghk),
$$
while
$$
U(g) (U(h) U(k)) = \omega(h, k) U(g) U(hk) = \omega(h, k) \omega(g, hk) U(ghk).
$$
Equating the two yields the cocycle equation. For the Pauli representation, any linear re-phasing $U'(g) = \lambda(g) U(g)$ would require $U'(x) U'(z) = U'(xz) = U'(z) U'(x)$, but $\sigma_x \sigma_z = -\sigma_z \sigma_x \ne \sigma_z \sigma_x$. Thus no scalar re-phasing can eliminate the negative sign, certifying $[\omega] \ne 0$. $\square$

### [PROVEN, CONDITIONAL] Theorem — Schatten-1 Trace-Norm Oblique Projections & Dual Witness Certificates (Claim N3)

On the matrix algebra $M_d(\mathbb{C})$, the non-commutative analogue of the $\ell^1$ norm is the **Schatten-1 (trace) norm**:
$$
\|A\|_1 = \operatorname{Tr}|A| = \operatorname{Tr}\sqrt{A^\dagger A} = \sum_{i=1}^d \sigma_i(A),
$$
where $\sigma_i(A)$ are the singular values of $A$. The dual norm is the Schatten-$\infty$ (operator) norm:
$$
\|W\|_\infty = \sup_{\|\psi\|=1} \|W \psi\| = \sigma_1(W).
$$
Let $V \subset M_d(\mathbb{C})$ be a closed (real or complex) linear subspace of variation operators (such as the tangent space $V = T_\rho \mathcal{M}$ of a smooth submanifold of states $\mathcal{M}$ at a regular point $\rho$, or the subspace of traceless Hermitian operators), and let $L \in M_d(\mathbb{C})$ be a target or perturbed operator.

1. The **trace-norm oblique projection set** is the non-empty, convex set of minimizers:
   $$
   P_V^{\|\cdot\|_1}(L) = \arg\min_{X \in V} \|X - L\|_1.
   $$
   Because the trace norm is convex but not strictly convex, minimizers need not be unique; any selection $X^* \in P_V^{\|\cdot\|_1}(L)$ defines an optimal residual operator $Q = L - X^*$.
2. Optimality of any selected minimizer $X^*$ is certified by a **dual witness matrix** $W \in \partial \|\cdot\|_1(Q)$ satisfying:
   $$
   \|W\|_\infty \le 1, \qquad \operatorname{Re}\operatorname{Tr}(W^\dagger Q) = \|Q\|_1, \qquad \operatorname{Re}\operatorname{Tr}(W^\dagger X) = 0 \quad \forall X \in V.
   $$
   (When $V$ is a complex linear subspace, $\operatorname{Tr}(W^\dagger X) = 0$ holds for all $X \in V$.)
3. Explicitly, if $Q$ has singular value decomposition $Q = U \Sigma V^\dagger$ with $\Sigma = \operatorname{diag}(\sigma_1, \dots, \sigma_r, 0, \dots, 0)$, the subdifferential of the trace norm is:
   $$
   \partial \|Q\|_1 = \{ U V^\dagger + P_{U^\perp} M P_{V^\perp} : M \in M_d(\mathbb{C}), \ \|M\|_\infty \le 1 \}.
   $$
4. The non-commutative primal–dual Fenchel duality holds with zero duality gap:
   $$
   \Phi_1([L]) = \inf_{X \in V} \|L - X\|_1 = \max_{W \in V^\perp, \|W\|_\infty \le 1} \operatorname{Re}\operatorname{Tr}(W^\dagger L).
   $$

*Proof.* The trace norm $\|\cdot\|_1$ is continuous, convex, and coercive on the finite-dimensional Banach space $M_d(\mathbb{C})$. Since $V$ is a closed linear subspace, the infimum $\inf_{X \in V} \|L - X\|_1$ is attained on a compact non-empty subset $P_V^{\|\cdot\|_1}(L)$. By Fenchel-Rockafellar strong duality on finite-dimensional spaces equipped with the real inner product $\langle A, B \rangle_{\mathbb{R}} = \operatorname{Re}\operatorname{Tr}(A^\dagger B)$:
$$
\inf_{X \in V} \|L - X\|_1 = \max_{W \in V^\perp, \|W\|_\infty \le 1} \operatorname{Re}\operatorname{Tr}(W^\dagger L).
$$
The maximum is attained by any matrix $W$ in the subdifferential $\partial \|\cdot\|_1(Q)$ that lies in the annihilator $V^\perp = \{ W : \operatorname{Re}\operatorname{Tr}(W^\dagger X) = 0 \ \forall X \in V \}$. For any $W = U V^\dagger + P_{U^\perp} M P_{V^\perp} \in \partial \|Q\|_1$, $\operatorname{Tr}(W^\dagger Q) = \operatorname{Tr}(V U^\dagger U \Sigma V^\dagger) = \operatorname{Tr}(V \Sigma V^\dagger) = \operatorname{Tr}(\Sigma) = \|Q\|_1$, so $\operatorname{Re}\operatorname{Tr}(W^\dagger Q) = \|Q\|_1$. The orthogonality condition ensures zero duality gap, completing the certificate. $\square$

### [PROVEN] Theorem — Quantum Observer Passivity (Ruskai Trace-Distance Contractivity) (Claim N4)

Let $\mathcal{E}: \mathcal{B}(\mathcal{H}) \to \mathcal{B}(\mathcal{H}')$ be any completely positive, trace-preserving (CPTP) quantum channel.
For any two density matrices $\rho, \sigma \in \mathcal{S}(\mathcal{H})$:
$$
\|\mathcal{E}(\rho) - \mathcal{E}(\sigma)\|_1 \le \|\rho - \sigma\|_1.
$$
Consequently, CPTP channels satisfy exact **quantum observer passivity**: quantum measurement, coarse-graining, and environmental decoherence can never increase the distinguishability obstruction between quantum states.

*Proof.* Let $\Delta = \rho - \sigma$. Since $\rho$ and $\sigma$ are Hermitian, $\Delta$ is Hermitian with $\operatorname{Tr}(\Delta) = \operatorname{Tr}(\rho) - \operatorname{Tr}(\sigma) = 1 - 1 = 0$.
By the spectral theorem, decompose $\Delta = P - Q$ into its orthogonal positive and negative spectral components, where $P, Q \ge 0$ and $P Q = 0$.
Then $|\Delta| = P + Q$, so:
$$
\|\Delta\|_1 = \operatorname{Tr}(P) + \operatorname{Tr}(Q).
$$
Since $\operatorname{Tr}(\Delta) = \operatorname{Tr}(P) - \operatorname{Tr}(Q) = 0$, we have $\operatorname{Tr}(P) = \operatorname{Tr}(Q) = \frac{1}{2}\|\rho - \sigma\|_1$.
Applying the linear CPTP map $\mathcal{E}$:
$$
\mathcal{E}(\rho) - \mathcal{E}(\sigma) = \mathcal{E}(\Delta) = \mathcal{E}(P) - \mathcal{E}(Q).
$$
Because $\mathcal{E}$ is completely positive and $P, Q \ge 0$, we have $\mathcal{E}(P) \ge 0$ and $\mathcal{E}(Q) \ge 0$.
Because $\mathcal{E}$ is trace-preserving:
$$
\operatorname{Tr}(\mathcal{E}(P)) = \operatorname{Tr}(P), \qquad \operatorname{Tr}(\mathcal{E}(Q)) = \operatorname{Tr}(Q).
$$
By the triangle inequality for the trace norm:
$$
\|\mathcal{E}(\rho) - \mathcal{E}(\sigma)\|_1 = \|\mathcal{E}(P) - \mathcal{E}(Q)\|_1 \le \|\mathcal{E}(P)\|_1 + \|\mathcal{E}(Q)\|_1.
$$
Since $\mathcal{E}(P) \ge 0$ and $\mathcal{E}(Q) \ge 0$, their trace norms equal their traces:
$$
\|\mathcal{E}(P)\|_1 + \|\mathcal{E}(Q)\|_1 = \operatorname{Tr}(\mathcal{E}(P)) + \operatorname{Tr}(\mathcal{E}(Q)) = \operatorname{Tr}(P) + \operatorname{Tr}(Q) = \|\rho - \sigma\|_1.
$$
Combining these steps yields $\|\mathcal{E}(\rho) - \mathcal{E}(\sigma)\|_1 \le \|\rho - \sigma\|_1$. $\square$

---

## 2.3 — Adversarial Boundary Adjudication: Stress Tests and Scope Delimitation

To ensure that extensions of the finite obstruction calculus maintain uncompromising mathematical integrity, every proposed definition, theorem, and physical analogy in this paper was subjected to a four-tier **Adversarial Boundary Adjudication Protocol** (governed by the formal dialectical boundary contract and recorded in the formal adjudication table in Section 2.3).

```text
┌─────────────────────────────────────────────────────────────────────────┐
│                    TIER 1: Candidate Generation                         │
│  - Formulates candidate structural extensions and algebraic analogies.  │
│  - Proposes candidate generalizations across topology, gauge, and QM.   │
└────────────────────────────────────┬────────────────────────────────────┘
                                     │ Proposal Packet
                                     ▼
┌─────────────────────────────────────────────────────────────────────────┐
│                    TIER 2: Adversarial Counter-Analysis                 │
│  - Probes edge cases, boundary failures, torsion traps, and anomalies.  │
│  - Detects undeclared continuum assumptions, leaks, and missing lemmas. │
└────────────────────────────────────┬────────────────────────────────────┘
                                     │ Counter-Analysis Dossier
                                     ▼
┌─────────────────────────────────────────────────────────────────────────┐
│                    TIER 3: Scope Delimitation & Verdict                 │
│  - Applies the strict Claim Hygiene Firewall and non-claim boundaries. │
│  - Verdicts: PASS (with scope bounds) or REJECT (with obstruction cite).│
└────────────────────────────────────┬────────────────────────────────────┘
                                     │ Certified Scoping Rule
                                     ▼
┌─────────────────────────────────────────────────────────────────────────┐
│                    TIER 4: Formal Verification & Proof                  │
│  - First-principles mathematical proofs under declared hypotheses.      │
│  - Standalone Lean 4 formalization (0 sorry, permitted kernel axioms).  │
│  - Deterministic Python solver & invasive fault injection suite.        │
└─────────────────────────────────────────────────────────────────────────┘
```

### [FRAMEWORK] The Four-Tier Boundary Architecture (Claim P1)

1. **Tier 1 (Candidate Generation):** Proposes candidate structural extensions, exploring whether degree-1 diagnostics can be generalized to higher dimensions, continuum fields, operator algebras, or reflective completions.
2. **Tier 2 (Adversarial Counter-Analysis):** Systematically interrogates candidate proposals against potential failure modes: non-separated topological quotients, torsion in non-orientable complexes, boundary current leaks in non-closed graphs, Gleason theorem failures on discrete state spaces, and gaps in categorical universal properties.
3. **Tier 3 (Scope Delimitation & Verdict):** Issues definitive scoping boundaries enforcing the Claim Hygiene Rule. Strips ungrounded continuum extrapolations, quarantines speculative physics, and bounds valid claims strictly within their declared discrete or algebraic domains.
4. **Tier 4 (Formal Verification & Proof):** Constructs rigorous, step-complete proofs for approved discrete theorems, verified through mechanized Lean 4 modules and exact rational Python test suites.

---

### [ADJUDICATION MATRIX] Boundary Stress Tests and Formal Scoping Receipts

The four formal adjudication bouts that established the boundaries of Sections §2.0–§2.2 and §1.9 are summarized below:

| Bout / ID | Proposed Structural Extension (Candidate Hypothesis) | Adversarial Counter-Analysis (Topological / Algebraic Obstruction) | Formal Adjudication Verdict & Scoping Rule | Established Discrete Theorem / Status |
| :--- | :--- | :--- | :--- | :--- |
| **Bout 1 (Claim P2)** | **Higher-degree & Continuum Cohomology:** Extend $Q^k = C^k / \operatorname{im}(\delta^{k-1})$ to arbitrary topological manifolds with continuous de Rham differential forms and claim universal Poincaré duality. | **Non-separated quotients & torsion traps:** On general infinite manifolds, $\operatorname{im}(d)$ is not closed in non-reflexive topologies, yielding non-separated quotients where $\Phi_k$ is rarely attained without compactness. On discrete non-orientable spaces (e.g. 6-vertex triangulation of $\mathbb{R}P^2$), rational solvers miss integral 2-torsion ($H^2(\mathbb{R}P^2; \mathbb{Q}) = 0$ while $H^2(\mathbb{R}P^2; \mathbb{Z}) \cong \mathbb{Z}_2$), collapsing cell filling unless the Bockstein homomorphism is included. | **PASS WITH RESTRICTIONS:** Continuous de Rham manifolds and universal duality are rejected. The calculus is strictly restricted to declared **finite abstract simplicial complexes** $K = (V, \Sigma)$ over fields and finite cyclic groups $\mathbb{Z}_p$. The degree-$k$ exact sequence $0 \to H^k \to Q^k \to \operatorname{im}(\delta^k) \to 0$ is proved constructively. | **Theorems L1–L7 Approved:**• Simplicial coboundary nilpotency $\delta^{k+1} \delta^k = 0$ (L2)• Degree-$k$ exact sequence (L4)• Generalized Theorem E bounds (L5)• Universal Coefficient Theorem & $\mathbb{R}P^2$ torsion witness (L6)• Combinatorial curvature $F = \delta^1 A$ (L7). |
| **Bout 2 (Claim P3)** | **Continuum Electrodynamics & Spacetime:** Declare $d_0^*$ to be divergence and $d_1 A = F$ the magnetic field, claiming that $Q^1$ derives Maxwell's PDEs, Lorentz metrics, and continuous spacetime physics. | **Continuum category error & boundary current leaks:** Graphs possess no Lorentz metric, no continuous wave equation, and no speed of light. On open graphs with sinks, the sum $\sum_v (d_0^* E)(v)$ does not vanish, leaking boundary current. Charge conservation $\langle \mathbf{1}, d_0^* E \rangle = 0$ holds algebraically if and only if $d_0 \mathbf{1} = 0$ on a closed complex. | **REJECT OVERREACH / STRIP HYPE:** All claims of continuous PDEs, Lorentz spacetime, and physical Maxwell derivations are excised. The valid domain is restricted strictly to combinatorial discrete gauge theory where conservation laws follow algebraically from coboundary nilpotency and constant-potential nullity. | **Theorems M1–M5 Approved:**• Gauge orbit moduli $\mathcal{M}_{\text{gauge}} \equiv Q^1$ (M1)• Discrete Gauss law $d_0^* E = \rho$ (M2)• Charge conservation via $d_0 \mathbf{1} = 0$ (M3)• Discrete Bianchi identity $d_2(d_1 A) \equiv 0$ & monopole absence (M4)• Discrete mass continuity & Noether invariants (M5). |
| **Bout 3 (Claim P4)** | **Quantum State Derivation & Born Rule:** Assign vertex Hilbert spaces $\mathbb{C}^d$ and claim that minimizing quotient residual mass $\Phi_1([h])$ derives the Born rule $P(x) = |\psi(x)|^2$ and continuous Schrödinger dynamics. | **Gleason topological failure & operator non-commutativity:** Gleason's theorem fails over discrete or cyclotomic fields without continuous angle measures. Quantum observables form non-commutative matrix algebras where classical $\ell^1$ vector sums violate unitary invariance. Coarse-graining requires completely positive trace-preserving (CPTP) channels, not classical linear projections. | **REJECT OVERREACH / QUARANTINE:** Derivation of the Born rule and continuous Schrödinger equations is placed into the `NOT CLAIMED` box. The mathematical framework is scoped to non-commutative operator algebras on finite-dimensional Hilbert spaces using Schatten-1 trace norms and CPTP contractivity. | **Theorems N1–N4 Approved:**• Local matrix algebras $\mathcal{B}(\mathcal{H}_v)$ (N1)• Quantum phase 2-cocycles in $H^2(G; U(1))$ & Klein-4 Pauli obstruction on $\mathbb{C}^2$ (N2)• Schatten-1 trace-norm projections & Fenchel operator certificates $\|W\|_\infty \le 1$ (N3)• Quantum observer passivity via Ruskai CPTP trace-distance contractivity (N4). |
| **Bout 4 (S6 Audit)** | **Universal Reflection Adjunction:** Declare Conjecture K2 (Conditional Reflection) to be an unconditional proven theorem, claiming that every admissible category of evaluation systems admits a left adjoint reflector into congruence-complete models. | **Unproved increment initiality:** Step 6 of Conjecture K2 assumes that the minimal constructor increment $\eta_n: S_n \to S_{n+1}$ of a licensed lift is initial among all increments resolving witness $w$. Without proving initiality (Lemma S6 / PL-000-1), two distinct lift contracts could produce non-isomorphic minimal completions, or factorizations might fail. | **REJECT UNPROVED UPGRADE:** Conjectures are not promoted without proof. Conjecture K2 remains strictly labeled `[CONJECTURE, CONDITIONAL]` pending the formal resolution of Lemma S6. Honesty outranks apparent completeness. | **Conjecture K2 & Lemma S6 Preserved:**• Conjecture K2 maintained as `[CONJECTURE, CONDITIONAL]` (§1.9)• Lemma S6 isolated as an open research obligation (PL-000-1)• Idempotent closure monad maintained as conditional. |

---

## 2.4 — Summary: What Is Derived, What Is Extended, and What Is Injected

### DERIVED WITHIN STATED ASSUMPTIONS

Primitive Difference in the GTOC root sense is not the scalar subtraction formula. The subtraction formula is a finite scalar presentation of a declared comparison after carrier, orientation, codomain, repair class, observer gauge, and terminal boundary have been supplied.

| Structure | Source |
| ----------- | -------- |
| Scalar specialization of the declared local comparison: D(x,y)=y−x | Antisymmetry + linearity + faithfulness on ℝ |
| Positive obstruction can occur | Existence of non-exact observed edge fields; Lawvere traces supply one possible instrumentation source |
| Evaluation Preorder P | Reflexive-transitive closure of directed comparison |
| Simplicial structure from P | Chosen nerve/simplicial thickening of the preorder |
| Cochain complex C⁰ → C¹ → C² | Simplicial structure + coboundary |
| d₁ ∘ d₀ = 0 | Antisymmetry of D + simplicial identities |
| Decomposition δ = d₀f* + h₁ when attained | Quotient norm plus attainment assumptions |
| Additive geometric aggregation $J(\delta) = \sum j_e$ | Disjoint additivity / RE plus decomposability and regularity |
| Maximal-symmetry local gauge endpoint | Maximal bounded-linear functoriality constraint |
| Dual representation Φ = max ⟨φ,δ⟩ | LP strong duality on finite linear programs |
| ker(Bᵀ) = observable circulation space | Algebraic transpose-divergence constraint |
| Observer passivity / no-creation (O1) | Induced quotient norm on finite-dim spaces |
| Witness erasure bounds (O2) | Observer quotient + profile compatibility |
| Observer poset (O4), declared finite family | Kernel ordering of a *declared finite* observer family (not of all observers) |
| Grammar resolution bound (O6) | Finite report map $r:Q^1\to\mathcal G$ + pigeonhole principle |
| Witness-rank invariance | Linear independence in $Q^1$; matroid rank |
| Reflective completion (conditional) | H1–H5 + initiality of licensed lifts (Conjecture K2) |
| Idempotent closure monad | Fully faithful inclusion + adjunction (conditional on S6 / Conditional Reflection) |
| Lift contract soundness | Terminal tag + replayability |
| Homotopy obstruction $\Theta(x;a,b)$ | Context action + profile map on nerve paths |
| Well-founded descent / termination | Finite signature $\mu$ on finite well-founded order |
| Arbitrary degree-$k$ complex & $\delta^{k+1} \delta^k = 0$ | Finite abstract simplicial complex boundary sign cancellation (§2.0, Claim L2) |
| Degree-$k$ exact sequence $0 \to H^k \to Q^k \to \operatorname{im}(\delta^k) \to 0$ | Modular quotient and kernel/image duality (§2.0, Claim L4) |
| Generalized Theorem E ($R_{cl}^{(k)} \le \|\delta^k\|_{1 \to 1}$) | Bounded linear operator norm on finite quotient residuals (§2.0, Claim L5) |
| Discrete torsion mod $p$ & Bockstein $\beta$ | Universal Coefficient Theorem over $\mathbb{Z}_p$ on finite non-orientable complexes (§2.0, Claim L6) |
| Discrete holonomy & curvature $F = \delta^1 A$ | Combinatorial path product and descended closure map $\kappa^1([A]) = F$ (§2.0, Claim L7) |
| Physical gauge orbit space $\mathcal{M}_{\text{gauge}} \equiv Q^1$ | Affine cosets modulo exact coboundary shifts $d_0 \lambda$ (§2.1, Claim M1) |
| Discrete Gauss law $d_0^* E = \rho$ & Charge conservation | Adjoint divergence and algebraic boundary identity $d_0 \mathbf{1} = 0$ (§2.1, Claims M2–M3) |
| Discrete Bianchi identity $d_2 F = 0$ & Monopole absence | Coboundary nilpotency $d_2 \circ d_1 = 0$ on finite 3-complexes (§2.1, Claim M4) |
| Discrete continuity & Noether invariants | Graph divergence transpose and simplicial automorphism projections (§2.1, Claim M5) |
| Local matrix algebras & observables $\mathcal{B}(\mathcal{H}_v)$ | Finite-dimensional matrix bundles over graph vertices (§2.2, Claim N1) |
| Quantum phase cocycle $[\omega] \in H^2(G; U(1))$ | Projective associativity and Pauli anticommutation witness (§2.2, Claim N2) |
| Schatten-1 trace-norm oblique projections | Non-commutative Fenchel duality and subdifferential witness $W$ (§2.2, Claim N3) |
| Quantum observer passivity / CPTP contractivity | Jordan-Hahn spectral decomposition and trace preservation (§2.2, Claim N4) |
| Adversarial boundary adjudication architecture | Four-tier dialectic enforcing truth firewall and claim hygiene (§2.3, Claims P1–P4) |

### FORMALIZATION LEDGER — COMPILED LEAN ANCHORS AND OPEN BOUNDARY

Formalization-status firewall:
The Lean modules, now namespaces of [8.1.CodaPrimitiveAxiomatics.lean](../../fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean), support this paper's finite-core claims. They do not, by themselves, discharge PL-GTOC obligations or GTLA authority claims. A PL-GTOC or GTLA status change requires an explicit theorem-ledger mapping, hypotheses check, build receipt, axiom/sorry audit, and adversary acceptance.

The finite degree-1 core is not a future proof queue. It is EMBED-strength finite obstruction calculus with compiled Lean 4 kernel lemmas verified under `v4.34.0-rc1`:

* **`TriangleReplay.lean`:** exact triangle replay, $d_1 d_0 = 0$ fixture, dual witness certification, and $R_{cl} = 1$ saturation.
* **`KappaWellDefined.lean`:** descended closure $\kappa^1$ well-definedness on quotient cosets.
* **`ExactSequence.lean`:** kernel and range exactness by construction at the intermediate step.
* **`ClosureRatioBound.lean`:** discrete arithmetic bound on closure ratio ($a/b \le c$ given $a \le c \cdot b$).
* **`ObserverPassivity.lean`:** packaged observer passivity inequality and contrapositive non-creation premise.
* **`ObserverFamilyPoset.lean`:** observer kernel preorder and kernel-equivalence relation for finite observer families.
* **`GrammarBound.lean`:** finite cardinality pigeonhole and collision bounds for bounded-capacity observers.
* **`ConstructorIncrement.lean`:** confluent increment initiality and factorization under explicit surjectivity/congruence hypotheses, with unconstrained initiality counterexample.
* **`Core.lean`:** root aggregation module importing and compiling all 8 constituent modules with zero sorries and standard foundational axioms (`propext`, `Quot.sound`, `Classical.choice`).

The remaining open or out-of-scope material begins above that finite core:

* **S5 — Component-independence for Theorem F (PL-000-2).** Discharged conditionally under the isolated Component-Independence Axiom, Range Richness for $J$, and Aczél's general associativity theorem (1966, §5.1.1).
* **S6 — Initiality-to-reflection (PL-000-1).** Conditional Reflection remains strictly [CONJECTURE, CONDITIONAL] pending Lemma S6; algorithmic morphism search (`code/search_s6_countermodel.py`) establishes that naive increment maps $\eta$ fail to form $\operatorname{Raw}^{\mathrm{adm}}$ morphisms, confirming that minimal constructor initiality is sensitive to the category definition and remains an open conjecture (Lemma S6 / PL-000-1).
* **Derived-category or quasi-isomorphism upgrade:** out of scope.
* **Full higher-degree $Q^n/H^n$ theory:** out of scope for the finite degree-1 core of Paper 000; treated as finite extension in §2.0.
* **Gromov seminorm / bounded cohomology beyond the degree-1 witness:** out of scope.
* **Cup-product or multiplicative structure:** out of scope.
* **Authority transfer / role coordination:** out of scope; terminal routing is non-authoritative, and any bounded promotion belongs to a separate external authenticated human decision.
* **Global transport coherence:** out of scope for Paper 000.

The former S1 obligation migrated to Paper 002 with the $M$-taxonomy canonicalization. S2 and S3 are discharged inline; S4 is discharged inline and mechanized by `ObserverFamilyPoset.lean`; S7 is discharged by `TriangleReplay.lean` and the green `Lean replay PaperFOC000` recorded in the global proof ledger.

### INJECTED (explicit assumptions and bounds)

| Structure | When Injected |
| ----------- | -------------- |
| Scalar carrier (ℝ) | §1.0 — for D = y − x specifically |
| Banach stalk F(x) | §1.5 → Paper 002 (canonical) — for structured observations |
| Cartesian closure (for Lawvere) | §1.1 — required for diagonal mapping cost |
| Edge-decomposable aggregation | §1.4 — needed to obtain $\ell^1$ over edges |
| Separated quotient / closed $\operatorname{im}(d_0)$ | §1.3 — needed for $\Phi_1([h])=0 \iff [h]=0 |
| Attainment of $\inf_f$ as a minimum | finite-dimensionality or closedness/proximinality assumptions |
| Dold-Kan comparison | requires free-module functor, normalized chains, dualization, and finite truncation |
| Finite context category $\mathcal C$ | §1.8 — for contextual congruence |
| Admissibility hypotheses H1–H5 | §1.9 — for reflective completion |
| Finite abstract simplicial carrier | §2.0 — for degree-$k$ cochains and coboundaries |
| Finite field coefficients $\mathbb{Z}_p$ | §2.0 — for discrete torsion diagnostics |
| Local Hilbert spaces $\mathbb{C}^{d_v}$ | §2.2 — for finite-dimensional quantum matrix bundles |

### NOT CLAIMED

```text
* Full continuous quantum field theory or smooth differential forms from obstruction calculus
* Born rule ($P = |\psi|^2$) or continuous Schrödinger equations from Φ directly
* Lorentz invariance, continuous spacetime manifolds, or physical coupling constants
* Derivation of the Standard Model gauge group $SU(3) \times SU(2) \times U(1)$ from graph Laplacians
* Universal applicability beyond finite combinatorial carriers and finite-dimensional matrix algebras
* Direct identity between the simplicial set nerve $N(P)$ and a Dold-Kan simplicial module
* Finite grammar reports with unlimited observer resolution
* Transport pentagon / triangle coherence for representation changes
* Role non-impersonation or Kleisli authority coordination for the full Omega Tower
* Composition-level $Q^2/H^2$ gluing theory for evaluator defects
```

---

## References

The references below are limited to external background sources for the mathematical machinery used in this paper.

* Abramsky, S., & Brandenburger, A. (2011). "The sheaf-theoretic structure of non-locality and contextuality." *New Journal of Physics*, 13, 113036. <https://doi.org/10.1088/1367-2630/13/11/113036>
* Aczél, J. (1966). *Lectures on Functional Equations and Their Applications*. Academic Press.
* Bengtsson, I., & Życzkowski, K. (2017). *Geometry of Quantum States: An Introduction to Quantum Entanglement* (2nd ed.). Cambridge University Press. <https://doi.org/10.1017/9781139207010>
* Edelsbrunner, H., & Harer, J. (2010). *Computational Topology: An Introduction*. American Mathematical Society.
* Hatcher, A. (2002). *Algebraic Topology*. Cambridge University Press.
* Lawvere, F. W. (1969). "Diagonal arguments and Cartesian closed categories." In *Category Theory, Homology Theory and their Applications II*, Lecture Notes in Mathematics, vol. 92, pp. 134-145. Springer. <https://doi.org/10.1007/BFb0080769>
* Mac Lane, S. (1995). *Homology*. Classics in Mathematics. Springer. Originally published as *Die Grundlehren der mathematischen Wissenschaften*, vol. 114 (1963). <https://doi.org/10.1007/978-3-642-62029-4>
* Mac Lane, S. (1998). *Categories for the Working Mathematician* (2nd ed.). Graduate Texts in Mathematics, vol. 5. Springer. <https://doi.org/10.1007/978-1-4757-4721-8>
* Oxley, J. (2011). *Matroid Theory* (2nd ed.). Oxford University Press. <https://doi.org/10.1093/acprof:oso/9780198566946.001.0001>
* Perez, A. (2013). "The Spin-Foam Approach to Quantum Gravity." *Living Reviews in Relativity*, 16, 3. <https://doi.org/10.12942/lrr-2013-3>
* Rockafellar, R. T. (1970). *Convex Analysis*. Princeton Mathematical Series, vol. 28. Princeton University Press.
* Ruskai, M. B. (1994). "Beyond strong subadditivity? Improved bounds on the contraction of trace distance." *Reviews in Mathematical Physics*, 6(5A), 1147–1161. <https://doi.org/10.1142/S0129055X9400041X>