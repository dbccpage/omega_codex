Primitive Axiomatics of Finite Obstruction Calculus — Claim Ledger
==================================================================

**Paper Key:** `001_finite_obstruction_calculus/006_primitive_axiomatics`  
**Retired Paper Identity:** `FOC-000`  <!-- Retired 2026-08-18. Stamped from lean_identity_map.yaml, which describes the pre-rename tree, and restamped to the Paper Key above. Kept so an old citation to this code meets an explanation rather than nothing. -->

This file catalogs every substantive claim in Paper 000 with an exact claim type,
its governing hypotheses, and its proof location. It is the standalone companion to
the inline `### CLAIM-TYPE LEDGER` table in §2.4 of the paper. Where the two differ,
the paper is canonical; this file adds the per-claim hypothesis list and proof pointer.

Because the v2.2–v2.5 changelog already executed this rubric in place (Related Work,
falsifiability, worked example, NOT-CLAIMED box, inline claim tags, the S1–S7 open-lemma
list), the v2.5.1 pass was primarily **verification + ledger generation**. The v2.5.2
pass adds no new theorem: it front-loads the primitive-difference contract and revises
the finite degree-1 core upward to the public status already supported by the compiled
PaperFOC000 Lean targets.

Claim types (project standard, `paper_hygiene_standard.md` Part B):
`[PROVEN]`, `[PROVEN, CONDITIONAL + H1…Hn]`, `[STANDARD + citation]`,
`[CONJECTURE]`, `[INTERPRETIVE]`, `[OPEN]`, plus the corpus refinements
`[DEFINITION]`, `[WORKED EXAMPLE]`, `[SCOPE FENCE]`, and `[FRAMEWORK]`
(an engineering layer built on the diagnostics, not a foundational axiom).

---

A. Front-matter, abstract, and scope (front matter; Abstract; §0.0–§0.2)
------------------------------------------------------------------------

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| A1 | Main claim: obstruction is quotient residual; closure failure is its $d_1$-charge; measured magnitude is observer-selected (front matter; Abstract; §0.2) | `[PROVEN, CONDITIONAL + A0–A9]` | Aggregate of the exact sequence (§1.3), Theorem E (§1.3), and primal–dual duality (§1.6), each under its declared finite/separated hypotheses. Not a single theorem; a positioning of the degree-1 results. |
| A2 | "NOT CLAIMED" box: no universal $\ell^1$, no quantum mechanics, no Born rule, no Lorentz/physical gauge groups/coupling constants, no SO(k)/trace-norm/CPTP branches as primitive axioms, no authority from $(\Phi_1,\Gamma_2,R_{cl})$ alone, no $N(P)\!=\!\mathsf{DK}$ identity, no transport/role-coordination, no $Q^2/H^2$ composition theory, no reflective completion without H1–H5, no lift authority from mass alone (front matter; §0.2; §2.4 NOT CLAIMED) | `[SCOPE FENCE]` (non-claim) | Cross-checked against the body: no theorem in the paper asserts any fenced item. Reinforced by §0.1 gap-disposition table. |
| A3 | Related-work positioning: six nearest neighbors (classical cohomology/obstruction theory [Hatcher; Mac Lane]; convex duality / finite LP [Rockafellar]; functional-equation aggregation [Aczél]; sheaf-theoretic contextuality [Abramsky & Brandenburger]; persistent homology/TDA [Edelsbrunner & Harer]; matroid rank [Oxley]) with explicit "how this differs" (§0.0) | `[INTERPRETIVE / POSITIONING]` | Background anchors, "not claims of direct dependence unless explicitly stated" (§0.0 preamble). |
| A4 | Canonical gap disposition for Papers 000–020: seven cross-paper gaps placed in/out of scope (§0.1) | `[SCOPE / INTERPRETIVE]` | Narrow claim stated as a code block: finite carrier + cochain boundary + separated quotient + observer gauge ⇒ degree-1 residual + closure-charge diagnostics. |
| A5 | Falsifiability criterion: an application fails if it cannot specify a finite carrier, declared $d_0,d_1$ with $d_1d_0=0$, a scalar gauge / separated quotient norm, and a replayable $(\Phi_1,\Gamma_2,R_{cl})$; two implementations on the same declared carrier+gauge must return the same signature (§0.1) | `[FALSIFIABILITY CRITERION]` | Replay-determinism condition; instantiated by the §1.6 worked example, namespace `TriangleReplay` of [8.1.CodaPrimitiveAxiomatics.lean](../../fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean), and `code/test_l000_replay.py`. |
| A6 | Standing Assumptions A0–A9 (finite carrier; declared ring; 2-truncated carrier; $d_1d_0=0$; separated $Q^1$; declared gauge $J$; fixed $\ell^1$ on $C^2$; attainment only when proved; observer = repair-compatible quotient; no authority) (§0.2) | `[DEFINITION / SCOPE]` | Each assumption established where cited; consolidated near the front, introducing no new commitment. |
| A7 | Primitive Difference Contract: Observed $\delta$ is distinguished from the repair generator $d_0$; typed local comparison under declared carrier, orientation/comparison, codomain/stalk, repair class, closure witness, observer gauge, and terminalizer boundary (§0.2; §1.0) | `[DEFINITION / SCOPE FENCE]` | Blocks type drift: primitive difference is not metric magnitude, ontology, or authority without the declared observer/terminalizer structure. |
| A8 | Formal-core certification boundary: the finite degree-1 core is EMBED-strength and Lean-backed; no derived-category, ISO/EQUIV/ADJOINT, higher-cohomology, Gromov-seminorm, cup-product, transport-coherence, or authority upgrade is claimed (§0.2; §2.4) | `[CERTIFICATION SUMMARY / SCOPE FENCE]` | Based on compiled package-local Lean 4 modules ([8.1.CodaPrimitiveAxiomatics.lean](../../fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean)) and exact Python replay (`code/test_l000_replay.py`); records scope, not a new theorem. |

B. Carrier-general defect system (§1.0)
---------------------------------------

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| B1 | Carrier-General Defect System: carrier $K$, stalks $\mathcal F(v)$, comparisons $r_{b,a}$, edge defect $\delta_e$, faithful scalar gauge $j_e:D_e\to\mathbb R_{\ge0}$ (§1.0) | `[DEFINITION]` | Scalar-valued **measurement** is the standing restriction; without it $\Phi_1$ is undefined (explicit Correction note). |
| B2 | Scalar specialization: stalks $=\mathbb R$, $r_{b,a}=\mathrm{id}$ recover $D(x,y)=y-x$ with antisymmetry/linearity/faithfulness (§1.0 Proposition) | `[PROVEN, CONDITIONAL]` — model instantiation | H: scalar stalks, identity comparison maps. Proof §1.0 (properties of subtraction on $\mathbb R$). Demoted from "theorem" to Proposition in v2.3. |

C. Trace instrumentation bridge (§1.1)
--------------------------------------

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| C1 | Finite trace extraction + instrumentation map $\mathcal L_{\text{trace}}(\tau)=(P_\tau,\omega_\tau)$; cost signal is an injected boundary relation, outside the derived geometry (§1.1) | `[DEFINITION]` | — |
| C2 | Positive Residual Lemma: a finite trace with a closed loop whose costs are non-exact ($\omega_\tau\notin\operatorname{im}(d_0)$) in a faithful separated quotient forces $\Phi_1(P_\tau,\omega_\tau)>0$ (§1.1) | `[PROVEN, CONDITIONAL]` | H: faithful/separated quotient; $\omega_\tau\notin\operatorname{im}(d_0)$. The core linear-algebra fact is open-lemma **S2** (easy), already discharged inline by the lemma's proof. |
| C3 | Trace Instrumentation Bridge / "Lawvere shadow" reading (§1.1) | `[INTERPRETIVE]` | Naming analogy, **not** a derivation of metric obstruction from categorical undecidability (explicit). "(Lawvere Shadow)" removed from the heading in v2.5; the naming now lives only in this interpretive note. |

D. Evaluation preorder and simplicial bridge (§1.2)
---------------------------------------------------

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| D1 | Evaluation Preorder construction: local directed comparability $\Rightarrow$ reflexive-transitive preorder $P=(V,E)$ (§1.2 Proposition) | `[STANDARD; proved for self-containment]` | Proof §1.2 (reflexive-transitive closure of $R$). |
| D2 | Simplicial bridge / 2-truncation: $P\to N(P)\to R[N(P)]\to$ normalized chains $\to$ dual cochains $\to$ 2-truncation gives $C^0=\mathbb R^V,C^1=\mathbb R^E,C^2=\mathbb R^{S_2}$ (§1.2) | `[STANDARD + MODEL CHOICE]` | H: chosen nerve/thickening, coefficient ring, truncation. Explicit non-claim: $N(P)$ is **not** directly identified with a Dold-Kan module (the comparison applies to the degree-reversed chain complex). |

E. Cohomological split and the $\Phi\Gamma R$ signature (§1.3)
--------------------------------------------------------------

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| E1 | Coboundary $d_0$ (generates admissible exact repairs/local reference changes, distinguished from observed primitive difference $\delta$); $d_1$ on $C^1\to C^2$ (§1.3) | `[DEFINITION]` | $d_0$ is local typed comparison/repair boundary data, not a metric or authority signal by itself. |
| E2 | $d_1\circ d_0=0$ (§1.3) | `[PROVEN, CONDITIONAL]` | Automatic in the simplicial route ($\partial^2=0$ + antisymmetry of $D$); a **required certificate** for an arbitrary hand-chosen carrier (v2.5 scope clarification). |
| E3 | Quotient magnitude $\Phi_1:=\inf_f\lVert\delta-d_0f\rVert_J$; residual $h_1=\delta-d_0f^*$ when attained (§1.3) | `[DEFINITION]` | Induced by the prior choice of observer gauge $J$; $\Phi_1$ is not primitive. Attainment asserted only in finite dim / under proven closedness. |
| E4 | $Q^1=C^1/\operatorname{im}(d_0)$; descended closure map $\kappa^1([h])=d_1h$ is well-defined (§1.3) | `[PROVEN]` | Well-definedness: $h'=h+d_0\alpha\Rightarrow d_1h'=d_1h$ (uses E2). Lean: [KappaWellDefined.lean](../../fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean) (sorry-free). |
| E5 | Exact sequence $0\to H^1(P)\to Q^1(P)\xrightarrow{\kappa^1}\operatorname{im}(d_1)\to0$; extension, not canonical direct sum (§1.3) | `[PROVEN]` by construction ($H^1:=\ker\kappa^1$) | Proof §1.3. Splitting requires a chosen section (explicitly non-canonical). Lean: [ExactSequence.lean](../../fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean) (sorry-free). |
| E6 | **Theorem E** — $\Phi\Gamma$ obstruction signature bounds (6 points: non-negativity; $\Phi_1=0\!\iff\![h]=0$; $\Gamma_2=0\!\iff\![h]\in H^1$; $\Gamma_2\le\lVert d_1\rVert_{J\to1}\Phi_1$; no universal positive lower bound when $H^1\neq0$; $\Gamma_2$ norm-equivalent to dist-to-$H^1$ on $Q^1/H^1$) (§1.3) | `[PROVEN, CONDITIONAL + finite/separated quotient, faithful norm, bounded $d_1$]` | Proof §1.3 (six itemized parts). |
| E7 | Closure Ratio Bound $0\le R_{cl}([h])\le\lVert d_1\rVert_{J\to1}$ (§1.3 Corollary of Theorem E) | `[PROVEN, CONDITIONAL]` — corollary of Theorem E | Proof §1.3 (divide the Theorem-E bound by $\Phi_1>0$). Lean: [ClosureRatioBound.lean](../../fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean) supports the $\ell^1 \to \ell^1$ specialization only (sorry-free). |
| E8 | Normalized ratio $r_{cl}=R_{cl}/\lVert d_1\rVert_{J\to1}$ with explicit $d_1=0$ degeneracy guard (§1.3) | `[DEFINITION + guard]` | Defined only when $\lVert d_1\rVert_{J\to1}>0$; if $d_1=0$ all residuals are closed and $r_{cl}$ is degenerate ($0/0$). Guard added in v2.5. |
| E9 | $R_{cl}$-guarded repair policy: accepted transition sequence, lexicographic $\Phi\Gamma R$ rule, adaptive damage budget (§1.3) | `[FRAMEWORK]` (engineering layer, **not** a foundational axiom) | Banner-flagged "framework, not foundational axiom"; nothing in §1.0–§1.2 or the degree-1 diagnostics depends on it. |
| E10 | **Theorem — $R_{cl}$ Guarded Descent** ($\Phi_t$ strictly decreasing; $\Gamma_t\le R_{\max}\Phi_t$ for $t \ge 1$ or under $R_0 \le R_{\max}$; $\Phi_t\to0\Rightarrow\Gamma_t\to0$ for infinite runs; no infinite run drives $\Phi\to0$ with closure rupture bounded below) (§1.3) | `[PROVEN, CONDITIONAL]` | Proof §1.3. Per-step bound holds for finite or infinite sequences with initial condition $R_0 \le R_{\max}$; **limit clause holds for infinite sequences only** (v2.2 correction). |

F. Conditional $\ell^1$ aggregation and observer taxonomy (§1.4)
----------------------------------------------------------------

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| F1 | Aczél-type representation $J_E(x)=g^{-1}(\sum_e g(j_e(x_e)))$; RE + standard regularity forces $g$ linear (§1.4) | `[STANDARD + citation]` (Aczél 1966) | Used only to **type when** additive $\ell^1$ is justified, never to claim $\ell^1$ universally. |
| F2 | Observer triple $\mathcal O=(\mathcal A,\mathcal M,\mathcal J)$; total observation $\mathrm{Obs}_{\mathcal O}(\delta)=\mathcal A(\{j_e(\delta_e)\})$; Replica-Extensive iff $N$-replica $=N\times$ (§1.4) | `[DEFINITION]` | — |
| F3 | **Theorem 003-A** — conditional $\ell^1$ aggregation: edge-decomposability + permutation invariance + positive homogeneity/convexity + arbitrary disjoint-component additivity + nondegeneracy $A_{\{e\}}(1) > 0 \Rightarrow\mathcal A(\{a_e\}) = c \sum_e a_e, c > 0$; unweighted $\sum_e a_e$ only after singleton normalization (§1.4) | `[PROVEN, CONDITIONAL]` (finite case); Aczél step is `[STANDARD + citation]` | Proof §1.4 (singleton partition + homogeneity + permutation + nondegeneracy + normalization). Without nondegeneracy, $c=0$ is admitted; without decomposability/homogeneity/convexity, non-linear Orlicz/$\ell^p$ aggregators survive. |
| F4 | Observer Class Taxonomy table ($\mathcal O_{\text{RE}}$ additive YES; max/mean/capped/correlated/sub-additive $\ell^p$ NO) (§1.4) | `[DEFINITION / CLASSIFICATION]` | Scalar $\ell^1$ appears only for the replica-extensive, maximal-symmetry, scalar-stalk observer. |
| F5 | **Theorem F** — disjoint additivity characterization (§1.4) | forward `[PROVEN]`; converse `[PROVEN, CONDITIONAL ON Component-Independence Axiom, Range Richness & Aczél (1966, §5.1.1)]` | Proof §1.4. Forward: additivity $\Rightarrow$ RE. Converse: RE $\Rightarrow$ arbitrary disjoint additivity isolated to the Component-Independence Axiom, dense/rich range of $J$, and Aczél's general associativity theorem (1966, §5.1.1, Theorems 1 and 2, pp. 236–243). PL-000-2 discharged as conditional on these declared literature axioms. |
| F6 | Companion dependency: §1.4's $\ell^1$-selection generalized in Paper 002 (Thm 4.2) and Paper 004 (Thm 1), both load-bearing (§1.4) | `[COMPANION POINTER]` | §1.4 states the finite scalar case only. |

G. $M$-compatible classification — canonicalized to Paper 002 (§1.5)
--------------------------------------------------------------------

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| G1 | $M$-compatible gauge definition (faithful, absolutely homogeneous, subadditive, $M$-contractive); global diagnostic $J_M(\delta)=\sum_e j_e(\delta_e)$; antitone classification (larger $M\Rightarrow$ fewer gauges) (§1.5) | `[DEFINITION]` + `[FRAMEWORK]` | Framework/classification layer, **not** a foundational axiom of the degree-1 calculus. |
| G2 | Provenance table: former Theorems A, B, C, D-1, D-2, D-3 (order reversal; max-symmetry $\Rightarrow\ell^1$; edge-transitive uniform $\ell^1$; orbit-weighted $\ell^1$; signed-permutation unconditional norms; diagonal-contraction monotone gauges) (§1.5) | `[PROVEN]` in **Paper 002** (provenance pointer) | Canonical proofs: Paper 002 §2.4 Cor 1, §2.4 Cor 2 / Thm 4.2, Prop 7.1, §5–6, §3.2, §3.3. Moved (not deleted) in v2.5 — Paper 000 stops duplicating Paper 002. Supporting Lemma **S1** (diagonal-contraction scaling) migrated to Paper 002 §3.3 with the D-3 canonicalization. |

H. Dual observability and the worked example (§1.6)
---------------------------------------------------

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| H1 | **Theorem (Dual Observability) / (Primal–Dual Cohomological Duality)** — $\Phi([\delta])=\inf_f\lVert\delta-d_0f\rVert_1=\max_\psi\{\langle\psi,\delta\rangle:\lVert\psi\rVert_\infty\le1,\ d_0^*\psi=0\}$ (§1.6) | `[STANDARD]` Fenchel/LP; `[PROVEN]` finite application | Proof §1.6 by Fenchel strong duality on the finite-dimensional cochain complex. (Sign correction in Fenchel conjugate applied). Heading tag added v2.5.1. |
| H2 | Continuum boundary: replace $Q^1$ by the separated quotient $X/\overline{\operatorname{im}(d_0)}$; dual becomes a supremum over $\ker(d_0^*)\subset X^*$, not necessarily attained; continuum certificates are declared $\varepsilon$-approximate witnesses (§1.6) | `[SCOPE]` | Exact dual witnesses are finite-carrier certificates unless compactness/reflexivity/attainment is separately proved. |
| H3 | Worked Example — filled triangle, $\delta=(1,1,0)$: $\Gamma_2=2$ (closure charge), $\Phi_1=2$ (primal $f=(0,1,0)$ + dual witness $\varphi=(1,1,-1)$), $R_{cl}=1$, saturating $R_{cl}\le\lVert d_1\rVert_{1\to1}=1$; inline Python replay (Worked Example) | `[WORKED EXAMPLE]` — reproducible | Smallest non-closing triangle with a positive, dually-certified obstruction at maximal closure ratio. Mechanized by [TriangleReplay.lean](../../fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean) (sorry-free, `#print axioms`-audited) and verified by exact Python replay in [test_l000_replay.py](code/test_l000_replay.py). Supports **S7**. |

I. Observer passivity and epistemic quotients (§1.7)
----------------------------------------------------

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| I1 | Observer $=$ finite, deterministic, repair-compatible quotient map $\mathcal O:Q^1\to Q^1_{\mathcal O}$; finite family $\mathfrak O$ (§1.7) | `[DEFINITION]` | — |
| I2 | **Lemma O1** — observer passivity / no-creation: $\Phi_{\mathcal O}(\mathcal O(q))\le\Phi(q)$; observers cannot create obstruction (§1.7) | `[PROVEN, CONDITIONAL]` | Proof §1.7 (infimum of the fiber). Corollary: exact classes stay exact. Lean: [ObserverPassivity.lean](../../fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean) packages the passivity inequality and contrapositive non-creation condition (sorry-free). |
| I3 | **Lemma O2** — witness erasure bounds: $\mathcal O(q_w)=0\Rightarrow w$ is not a context witness relative to $\mathcal O$ (§1.7) | `[PROVEN, CONDITIONAL]` | Proof §1.7 (linearity of $\mathcal O$ + $p(x)=p(y)$). |
| I4 | **Proposition O3** — observer reconciliation / pullback: reports core-compatible iff $\exists q\in P(q_A,q_B)$ with $\Phi(q)>0$; **unique** shared core event only when the positive fiber is a singleton (§1.7) | `[PROVEN, CONDITIONAL]` | Proof §1.7. v2.4 correction: positive shared preimage establishes core-compatibility, not automatic uniqueness. |
| I5 | **Theorem O4** — observer poset / resolution bound: the **declared finite family** $\mathfrak O$, modulo equal kernels, is a finite poset with unique finest/coarsest when present (§1.7) | `[PROVEN, CONDITIONAL]` — declared **finite** family only | Proof §1.7. Explicit caveat: the set of **all** observer quotients over finite-dim $Q^1$ is generally infinite (v2.2 correction → open-lemma **S4**, easy). Lean: [ObserverFamilyPoset.lean](../../fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean) formalizes kernel preorder and kernel equivalence (sorry-free). |
| I6 | **Lemma O5** — no finer repair-compatible quotient observer: no observer exceeds the resolution of the core $Q^1$ (§1.7) | `[PROVEN, CONDITIONAL / DEFINITIONAL]` | Proof §1.7. Renamed "No Omniscient Observer"→present title in v2.5 and scoped to quotient observers of $Q^1$ (raw-data agents are out of scope). |
| I7 | **Proposition O6** — grammar cardinality / observer resolution bound: $\lvert Q^1_{\mathcal G}\rvert\le\lvert\operatorname{im}(r)\rvert\le\lvert\mathcal G\rvert$; bounded-length reports $\Rightarrow\le\sum_{\ell\le L}\lvert\Sigma\rvert^\ell$ (§1.7) | `[PROVEN]` by pigeonhole | Proof §1.7. Lean: [GrammarBound.lean](../../fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean) (sorry-free). |

J. Contextual congruence, witness-rank, homotopy (§1.8)
-------------------------------------------------------

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| J1 | Contextual congruence $x\sim y\iff p(x)=p(y)$; critical context witness $w=(x,y,c)$ with $x\sim y$ but $\rho(c)x\not\sim\rho(c)y$ as the lift trigger (§1.8) | `[DEFINITION]` | Boxed principle: obstruction mass alone does not force lift; context-visible non-congruence does. |
| J2 | **Theorem — Witness-Rank Invariance**: $\mathrm{wrank}(S)=\operatorname{rank}\mathcal M_{\mathsf{Wit}}(S)$ invariant under quotient-coordinate change and admissible isomorphism (§1.8) | `[PROVEN, CONDITIONAL]` on functoriality into $Q^1$ | Proof §1.8 (linear isomorphism preserves independence). Heading tag added v2.5.1. |
| J3 | Homotopy obstruction $\Theta(x;a,b)=p(\rho(a)x)-p(\rho(b)x)\in Q^1$ (§1.8.1) | `[DEFINITION]` | Fillers are licensed extensions, not assumed automatically. |
| J4 | **Proposition — Homotopy Path Defect Classification**: $\Theta$ closed non-exact $\iff\Theta\in\ker\kappa^1\setminus\{0\}=H^1\setminus\{0\}$; open $\iff\kappa^1(\Theta)\neq0$ (§1.8.1) | `[PROVEN, CONDITIONAL / DEFINITIONAL]` | Proof §1.8.1. Corrected to $Q^1$-consistent language and demoted to Proposition in v2.3; markdown artifact repaired in v2.5 → open-lemma **S3** (easy, definitional), discharged inline. |

K. Reflective completion, descent, lift contracts (§1.9–§1.10)
--------------------------------------------------------------

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| K1 | Admissibility hypotheses H1–H5 (finite witness enumeration; finite generator class; termination; deterministic minimality; preservation discipline) (§1.9) | `[DEFINITION / AXIOM]` | The reflection exists only on $\mathsf{Raw}^{adm}$. |
| K2 | **Conditional Reflection**: under H1–H5 (stable under morphisms), $I:\mathsf{Cong}^{adm}\hookrightarrow\mathsf{Raw}^{adm}$ admits a left adjoint $F^{\mathrm{ref}}\dashv I$ (§1.9) | `[CONJECTURE, CONDITIONAL]` bounded by confluent constructor subcategories | Proof sketch §1.9. Step 6 assumes increment initiality (Lemma S6 / PL-000-1). Algorithmic morphism search (`code/search_s6_countermodel.py`) shows that naive candidate increment maps $\eta$ fail the $\operatorname{Raw}^{\mathrm{adm}}$ morphism condition, so that unconditional initiality remains an open conjecture (Lemma S6 / PL-000-1). Formalized in Lean 4 [ConstructorIncrement.lean](../../fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean): `confluent_increment_initiality` and `confluent_system_hom_factorization` prove reflection holds under explicit surjectivity/congruence hypotheses, while `unconstrained_initiality_fails` proves unconstrained initiality fails. |
| K3 | Idempotent closure monad $T=I\circ F^{\mathrm{ref}}$, $T\circ T\cong T$; fixed points are congruence-complete systems (§1.9) | `[CONJECTURE, CONDITIONAL]` (on the reflection, hence on S6) | Conditional on K2; a failed budgeted run is a typed non-certification, not a disproof. |
| K4a | **Theorem (Finite-Budget Stopping)**: bounded budgets halt after at most $B$ admitted steps (§1.9.1) | `[PROVEN, CONDITIONAL]` | Proof §1.9.1. |
| K4b | **Theorem (Strict-Descent Termination)**: strict-descent on finite posets terminates (§1.9.1) | `[PROVEN, CONDITIONAL]` | Proof §1.9.1 (well-founded descent of the signature $\mu$ on a finite poset). Instantiates H3. |
| K4c | **Theorem (Terminal-Routing Exhaustiveness)**: stopped runs return exactly one value from the closed type `GtlaTerminal` (§1.9.1) | `[PROVEN, CONDITIONAL]` | Proof §1.9.1. |
| K5 | Lift contract $\Lambda=(w,E,m,F,U,\iota,\pi)$ with validity conditions V1–V6 (§1.10) | `[DEFINITION]` | — |
| K6 | **Lemma — Lift Contract Soundness**: a valid lift contract returns exactly one of {Resolved, Refined, Refused}, each carrying a tag-specific proof object; it cannot silently leave a witnessed non-congruence unresolved (§1.10) | `[PROVEN, CONDITIONAL / DEFINITIONAL]` (tag and proof-object exhaustiveness, not full lift soundness) | Proof §1.10 (terminal-tag partition + replayability + proof objects). |

L. Extended Cohomology of Finite Simplicial and Cell Complexes (§2.0)
---------------------------------------------------------------------

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| L1 | Finite abstract simplicial complex $K=(V,\Sigma)$ with ordered vertices, chain space $C_k(K;R)$, and dual cochain space $C^k(K;R)$ with coboundary $\delta^k$ (§2.0) | `[DEFINITION]` | Finite vertex set $V$, closed under non-empty subsets; free $R$-module generated by $\Sigma_k$. |
| L2 | **Theorem — Boundary and Coboundary Nilpotency**: $\partial_{k-1}\circ\partial_k=0$ and $\delta^k\circ\delta^{k-1}=0$ for all $k\ge1$ (§2.0) | `[PROVEN]` | Proof §2.0 by sign-alternating index cancellation of omitting pairs $(j,i)$ and algebraic adjoint duality. |
| L3 | Degree-$k$ quotient residual space $Q^k(K;R)=C^k(K;R)/\operatorname{im}(\delta^{k-1})$ and descended closure map $\kappa^k([h])=\delta^k h$ (§2.0) | `[PROVEN]` | Proof §2.0: well-definedness verified via $\delta^k\circ\delta^{k-1}=0$. |
| L4 | **Theorem — Degree-$k$ Exact Sequence**: $0\to H^k(K;R)\xrightarrow{\iota} Q^k(K;R)\xrightarrow{\kappa^k}\operatorname{im}(\delta^k)\to 0$ (§2.0) | `[PROVEN]` by construction | Proof §2.0: kernel-image exactness at $Q^k$ ($H^k:=\ker\kappa^k$) and canonical surjectivity onto $\operatorname{im}(\delta^k)$. |
| L5 | **Theorem — Generalized Theorem E (Degree-$k$ Signature Bounds)**: $\Phi_k=0\iff[h]=0$; $\Gamma_{k+1}=0\iff[h]\in H^k$; $\Gamma_{k+1}\le\|\delta^k\|_{1\to1}\Phi_k$; $0\le R_{cl}^{(k)}\le\|\delta^k\|_{1\to1}$ (§2.0) | `[PROVEN, CONDITIONAL]` on finite-dimensional carrier & faithful norm | Proof §2.0: linear operator norm on finite cochain spaces and infimum over $\operatorname{im}(\delta^{k-1})$. |
| L6 | **Theorem — Finite $\mathbb{Z}_p$ Torsion Coefficients & Bockstein Homomorphism**: Universal Coefficient Theorem split exact sequence, Bockstein connecting homomorphism $\beta:H^k(K;\mathbb{Z}_p)\to H^{k+1}(K;\mathbb{Z}_p)$, and non-orientable $\mathbb{R}P^2$ discrete torsion witness ($H^2(\mathbb{R}P^2;\mathbb{Z}_2)\cong\mathbb{Z}_2$) (§2.0) | `[STANDARD / PROVEN]` | Proof §2.0: standard homological algebra on finite complexes (Mac Lane 1995 §V.3). Non-zero mod-2 class generator has an integral lift whose coboundary is twice an integral 2-cochain; reduction of that half-coboundary is the non-zero Bockstein, while the lift is not a rational cocycle and rational cohomology contains no corresponding degree-1 class. Concrete 6-vertex $\mathbb{R}P^2$ triangulation witness mechanized by `compute_rp2_torsion_witness()` in `code/l000_replay.py`. |
| L7 | **Theorem — Discrete Holonomy and Combinatorial Curvature**: connection $U\in C^1(K;G)$, holonomy $H(\sigma)=\prod_{e\in\partial\sigma}U(e)$, curvature 2-cochain $F=(\delta^1 A)\pmod{2\pi}$, and flat connection characterization $F\equiv0\iff[A]\in H^1(K;\mathbb{R}/2\pi\mathbb{Z})$ (§2.0) | `[DEFINITION / PROVEN]` | Proof §2.0: cyclic face boundary product; descended closure map $\kappa^1([A])=F$ identifies closure failure with field strength curvature. |

M. Discrete Mathematical Physics and Combinatorial Conservation Laws (§2.1)
----------------------------------------------------------------------------

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| M1 | **Theorem — Discrete Gauge Orbits as Quotient Moduli**: local gauge transformations $\lambda\in C^0(K;\mathbb{R})$, configuration orbit moduli $\mathcal{M}_{\text{gauge}}=C^1(K;\mathbb{R})/\operatorname{im}(d_0)\equiv Q^1(K)$, Wilson loop invariance $W_\gamma(A+d_0\lambda)=W_\gamma(A)$, and gauge invariance of closure charge $\Gamma_2([A])$ (§2.1) | `[PROVEN, CONDITIONAL]` on finite cochain spaces | Proof §2.1: affine cosets modulo $d_0$ boundary shifts; 1-cycle pairing $\langle d_0\lambda,\gamma\rangle=\langle\lambda,\partial_1\gamma\rangle=0$. |
| M2 | Discrete divergence operator $d_0^*:C^1(K)\to C^0(K)$ and discrete Gauss law constraint $d_0^* E = \rho$ (§2.1) | `[DEFINITION]` | Inner product adjoint $\langle d_0^* E, f\rangle_0 = \langle E, d_0 f\rangle_1$. |
| M3 | **Theorem — Combinatorial Charge Conservation via $d_0\mathbf{1}=0$**: constant potential satisfies $d_0\mathbf{1}=\mathbf{0}$, forcing $\sum_{v\in V}\rho(v)=\langle\mathbf{1},d_0^* E\rangle=0$ on closed finite complexes; dual witness feasibility corresponds to sourceless electric flux fields $d_0^*\psi=0$ (§2.1) | `[PROVEN]` exact algebraic identity | Proof §2.1: $(d_0\mathbf{1})(e)=1-1=0$, yielding $\langle d_0\mathbf{1},E\rangle=0$ identically. |
| M4 | **Theorem — Discrete Bianchi Identity & Monopole Absence**: $d_2 F = d_2(d_1 A)\equiv 0$ in $C^3(K)$; net magnetic flux through the boundary of any 3-cell vanishes identically $\sum_{i=0}^3 (-1)^i F(\sigma_i)=0$ (§2.1) | `[PROVEN]` via $d_2\circ d_1=0$ | Proof §2.1: coboundary nilpotency applied to 3-complexes; establishes zero discrete magnetic monopoles in exact cochain calculus. |
| M5 | **Theorem — Combinatorial Continuity Equation and Discrete Noether Laws**: discrete continuity $\rho_{t+1}-\rho_t+d_0^* J_t=0$ conserves total mass $M_{t+1}=M_t$ across all clock steps $t\in\mathbb{Z}$ without continuum limits; simplicial automorphism group $\operatorname{Aut}(K)$ yields invariant cochain projectors commuting with $H$-equivariant discrete updates ($P_H \circ T = T \circ P_H$) (§2.1) | `[PROVEN]` | Proof §2.1: vertex summation eliminates divergence via $d_0\mathbf{1}=0$; commuting projector algebra for symmetry subgroup $H\le\operatorname{Aut}(K)$; exact vector conservation holds when $P_H \circ T = P_H$. |

N. Finite Quantum Obstruction Calculus and Non-Commutative ℓ¹ Structure (§2.2)
------------------------------------------------------------------------------

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| N1 | Local matrix algebras $\mathcal{A}_v=\mathcal{B}(\mathcal{H}_v)=M_{d_v}(\mathbb{C})$, density state spaces $\mathcal{S}(\mathcal{H}_v)$, and directed CPTP quantum channels $\mathcal{E}_e$ (§2.2) | `[DEFINITION]` | Finite-dimensional complex Hilbert spaces $d_v<\infty$; completely positive trace-preserving maps. |
| N2 | **Theorem — Quantum Phase 2-Cocycles and Klein-4 Pauli Obstruction**: projective unitary representations $U(g)U(h)=\omega(g,h)U(gh)$, 2-cocycle identity $\omega\in Z^2(G;U(1))$, phase re-gauging coboundary $\delta^1\lambda$, quantum phase obstruction $[\omega]\in H^2(G;U(1))$, and non-trivial finite witness on $\mathbb{C}^2$ via Pauli matrices ($[\omega]\ne0\in H^2(\mathbb{Z}_2\times\mathbb{Z}_2;U(1))\cong\mathbb{Z}_2$) (§2.2) | `[PROVEN, CONDITIONAL]` on finite projective representations | Proof §2.2: operator associativity forces 2-cocycle equation; Pauli anticommutation $\sigma_x\sigma_z=-\sigma_z\sigma_x$ certifies non-trivial obstruction class. |
| N3 | **Theorem — Schatten-1 Trace-Norm Oblique Projections & Dual Witness Certificates**: Schatten-1 norm $\|A\|_1=\operatorname{Tr}\lvert A\rvert$, trace-norm projection set $P_V^{\|\cdot\|_1}(L)=\arg\min_{X\in V}\|X-L\|_1$ on a closed linear subspace $V \subset M_d(\mathbb{C})$, non-strict convexity and set-valued argmin, optimal dual witness certificate $W\in\partial\|\cdot\|_1(Q)$ with $\|W\|_\infty\le1$, and non-commutative Fenchel strong duality $\Phi_1([L])=\max_{W \in V^\perp, \|W\|_\infty \le 1}\operatorname{Re}\operatorname{Tr}(W^\dagger L)$ (§2.2) | `[PROVEN, CONDITIONAL]` on finite matrix dimensions & closed linear subspaces | Proof §2.2: Fenchel-Rockafellar strong duality on $M_d(\mathbb{C})$ with real pairing $\operatorname{Re}\operatorname{Tr}$; subdifferential evaluation on singular value decomposition $Q=U\Sigma V^\dagger$. |
| N4 | **Theorem — Quantum Observer Passivity (Ruskai Trace-Distance Contractivity)**: for any CPTP channel $\mathcal{E}$ and density matrices $\rho,\sigma\in\mathcal{S}(\mathcal{H})$, $\|\mathcal{E}(\rho)-\mathcal{E}(\sigma)\|_1\le\|\rho-\sigma\|_1$; non-commutative realization of Lemma O1 (§2.2) | `[PROVEN]` | Proof §2.2: Jordan-Hahn spectral decomposition $\Delta=P-Q$ ($P,Q\ge0,PQ=0$), complete positivity, trace preservation, and triangle inequality. |

P. Adversarial Boundary Adjudication Protocol (§2.3)
----------------------------------------------------

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| P1 | Four-tier boundary architecture: candidate generation, adversarial counter-analysis, scope delimitation verdicts, formal verification (§2.3) | `[FRAMEWORK]` | Operational protocol governed by formal boundary contract and adjudicated in Section 2.3 matrix. |
| P2 | Bout 1 Adjudication Receipt: Simplicial Generalization & Torsion Traps (rejects infinite manifolds; restricts to finite simplicial complexes over fields/$\mathbb{Z}_p$; approves Theorems L1–L7) (§2.3) | `[ADJUDICATION RECEIPT]` PASS_WITH_RESTRICTIONS | Adjudication Table §2.3: counter-analysis exposes $\mathbb{R}P^2$ mod 2 torsion trap; verdicts strip continuous de Rham hype. |
| P3 | Bout 2 Adjudication Receipt: Discrete Gauge Physics vs Continuum Field Hype (excises continuous Maxwell/Lorentz claims; approves Theorems M1–M5 under combinatorial boundary identities) (§2.3) | `[ADJUDICATION RECEIPT]` REJECT_AND_STRIP_HYPE | Adjudication Table §2.3: counter-analysis exposes boundary current leakage; verdicts enforce exact combinatorial identities $d_0\mathbf{1}=0$. |
| P4 | Bout 3 & 4 Adjudication Receipt: Quantum Phase Cocycles / Trace Norm Projections & S6 Audit (quarantines Born rule; approves Theorems N1–N4; preserves S6 OPEN status) (§2.3) | `[ADJUDICATION RECEIPT]` REJECT_FATAL_OVERREACH / PASS_RESTRICTED | Adjudication Table §2.3: counter-analysis exposes Gleason topological failure; verdicts fence Born rule into NOT CLAIMED box and preserve Conjecture K2 status. |

Q. Withdrawn Claims Register
----------------------------

In accordance with Epistemic Integrity and Claim Discipline (R1), assertions or formulations withdrawn during refinement are recorded below with explicit rationale:

| # | Prior Formulation / Claim | Disposition | Rationale |
|---|---|---|---|
| W1 | Unconstrained categorical reflection $F^{\mathrm{ref}} \dashv I$ on the unconstrained category $\mathsf{Raw}^{adm}$ | `[WITHDRAWN, OPEN / UNPROVED]` | Unconstrained reflection is withdrawn; naive candidate increments fail $\operatorname{Raw}^{\mathrm{adm}}$ morphisms in `code/search_s6_countermodel.py` (search inconclusive; no empirical support claimed), and unconstrained initiality fails in abstract model `ConstructorIncrement.lean`. S6 remains an open research obligation (PL-000-1). Replaced by conditional subcategory reflection K2. |
| W2 | Trace Lawvere Shadow as a formal derivation of metric obstruction from categorical undecidability | `[WITHDRAWN as mathematical derivation]` | Retained solely as an interpretive naming analogy (Claim C3) in v2.5; metric obstruction is established independently via convex optimization. |
| W3 | Theatrical Bulgakov adjudicator dialogues as primary mathematical text in §2.3 | `[WITHDRAWN from normative body]` | Quarantined in v2.8 and superseded by formal boundary adjudication table in §2.3. |

---

Formalization and replay map
----------------------------

The claim types above are the paper's. This table says how much of each claim the Lean
and Python actually check; where the Lean is weaker than the claim type, the claim
outside the Lean rests on the prose proof. All Lean declarations are in
[8.1.CodaPrimitiveAxiomatics.lean](../../fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean), namespace `Aleph.Models.CodaAxiomatics`.
It compiles with Lean 4.35.0 and its `#print axioms` output names only `propext`,
`Quot.sound` and `Classical.choice`. Python tests are in
[test_l000_replay.py](code/test_l000_replay.py).

| Claim | What is checked | Lean declaration(s) | Python test |
|---|---|---|---|
| A1 | covers the kernel/range step only | `kernel_range_exact_by_construction` | `test_primal_evaluation_and_suboptimality` |
| A5 | worked-triangle certificate | `triangle_replay_certificate` | `test_duality_gap_zero_and_signature` |
| A8 | the list below | `triangle_replay_certificate`, `kappa_well_defined`, `kernel_range_exact_by_construction`, `closure_ratio_bound`, `observer_passivity`, `observer_kernel_preorder`, `pigeonhole_resolution_limit`, `confluent_increment_initiality` | `test_duality_gap_zero_and_signature` |
| E2 | `MECHANIZED` for the worked triangle only | `triangle_d1_d0_eq_zero` | `test_d1_d0_nilpotency_arbitrary_potentials` |
| E4 | `MECHANIZED` | `kappa_well_defined` | `test_duality_holds_for_scaled_defects` |
| E5 | `CONDITIONAL LEMMA`: kernel/range exactness by construction, not the full cochain sequence | `kernel_range_exact_by_construction` | `test_primal_evaluation_and_suboptimality` |
| E7 | `ILLUSTRATIVE MODEL`: natural-number division bound, not the operator-norm statement | `closure_ratio_bound` | `test_duality_gap_zero_and_signature` |
| H1 | `MECHANIZED` for the worked triangle only; the general duality is prose/standard | `triangle_replay_certificate` | `test_duality_gap_zero_and_signature` |
| H3 | `MECHANIZED` (finite worked example) | `triangle_rcl_eq_one` | `test_dual_witness_validity` |
| I2 | `CONDITIONAL LEMMA`: takes the contraction premise as a hypothesis | `observer_passivity` | `test_cptp_channel_evolution_and_observer_passivity` |
| I5 | `CONDITIONAL LEMMA`: kernel preorder and equivalence only | `observer_kernel_preorder` | — |
| I7 | `MECHANIZED` | `pigeonhole_resolution_limit` | — |
| K2 (S6) | `CONDITIONAL LEMMA` on the restricted subcategory; the countermodel search is inconclusive; S6 stays OPEN | `confluent_increment_initiality` | `test_countermodel_search_execution` |

Claims with no row have no Lean or Python check: they are prose, standard, definition or
scope statements as typed above.

---

Boundary fences
---------------

These restate and extend row A2.

- No spacetime relativity, Lorentz symmetry, Riemannian curvature, Einstein equations or
  Yang-Mills theory is derived. $\Gamma_2$ is a *closure charge*, not a curvature. The
  holonomy cochain of row L7 is a combinatorial object on a finite complex.
- Quantum state spaces and the Born rule are not derived from $\Phi_1$. Rows N1–N4 take
  finite-dimensional matrix algebras and channels as given.
- $N(P)$ is not identified with a Dold-Kan module without the choices listed in row D2.
- A signature or terminal routing confers no authority.
- Obstruction mass alone never forces a lift; a context witness is required (row J1).
- The reflection $F^{\mathrm{ref}} \dashv I$ and its monad are conjectural while S6 is open.
  They must not be cited as proved.

---

Summary of open / upgrade obligations (cross-ref to global proof ledger)
------------------------------------------------------------------------

The genuinely open items — those that would close a gap or upgrade a conditional claim —
are registered in the dated global ledger
`omega_engine/research/proof_ledger_20260609.md` under the new **Paper 000 (proper)** section.
The compiled finite-core anchors are recorded separately below as formalized support, not future work.

| S-label | Obligation | Strengthens | Status | Global ledger ID |
|---|---|---|---|---|
| S6 | Initiality-to-reflection (the key obligation) | Conditional Reflection (§1.9): `[CONJECTURE, CONDITIONAL]` | OPEN [CONJECTURE, CONDITIONAL]; naive candidate increment search is inconclusive (0 valid morphisms generated in naive family; 0 tested); minimal open lemma stated with full precision; K2 strictly preserved as `[CONJECTURE, CONDITIONAL]` | **PL-000-1** (canonical home; cross-ref PL-002-3, PL-003-B) |
| S5 | Component-independence for Theorem F | Converse of Theorem F (§1.4) | DISCHARGED CONDITIONALLY — Component-Independence Axiom formalized with Aczél (1966, §5.1.1) citation isolation | **PL-000-2** |
| S7 | Reproducibility certificate for the worked triangle | Links the §1.6 worked example to a checked artifact | DISCHARGED — namespace `TriangleReplay` of [8.1.CodaPrimitiveAxiomatics.lean](../../fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean) and `code/test_l000_replay.py` | **PL-000-3** (discharged) |
| S1 | Diagonal-contraction scaling | former Theorem D-3 (now Paper 002 §3.3) | MIGRATED to Paper 002 with the D-3 canonicalization | (Paper 002 territory; see §1.5 / G2) |
| S2 | Positive finite-trace residual | §1.1 trace lemma (C2) | Discharged inline; optional Lean hardening only | (not open) |
| S3 | Quotient homotopy classification | §1.8.1 homotopy proposition (J4) | Discharged inline (v2.3); definitional | (not open) |
| S4 | Finite observer-family poset | Theorem O4 (I5) | Discharged inline (v2.3); mechanized by Lean namespace `ObserverFamilyPoset` of [8.1.CodaPrimitiveAxiomatics.lean](../../fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean) | (not open) |

**Definition-as-theorem audit result:** the nine remaining bare `Theorem` headings were
examined — Theorem 003-A conditional $\ell^1$ aggregation (§1.4), Theorem F disjoint additivity
(§1.4), Dual Observability / Primal–Dual Duality (§1.6), $R_{cl}$ Guarded Descent (§1.3),
Witness-Rank Invariance (§1.8), Finite-Budget Stopping (§1.9.1), Strict-Descent Termination (§1.9.1),
Terminal-Routing Exhaustiveness (§1.9.1). **PASS:** each is a genuine
universally-quantified statement with a present proof, not a definition relabeled. This pass
added heading-level type tags to them for consistency with the §2.4 ledger (v2.5.1). Prior
passes had already demoted the genuine over-claims (Carrier-General Defect → Proposition;
Trace "Lawvere Shadow" split into a `[PROVEN, CONDITIONAL]` Lemma + an `[INTERPRETIVE]` note;
Closure Ratio → Corollary; O5 → Lemma; Lift Contract Soundness → Lemma; Conditional Reflection
→ `[CONJECTURE, CONDITIONAL]`). **No definition is presented as a theorem in Paper 000.**
