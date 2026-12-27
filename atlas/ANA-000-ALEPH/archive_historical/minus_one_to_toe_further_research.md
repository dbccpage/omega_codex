# MinusOne to TOE: Consolidated Mathematical Analysis

> **Historical Archive Notice (`AuthorityEffect: None`):** Archived pre-consolidation analysis (`dbccpage/omega_codex 62ffb7738c6aba56a12df6ef33000fb9eb080625`). Canonical Lean 4 modules now reside in `fm/lean/Aleph/Core/` (`atlas/ANA-000-ALEPH/{lean4,code}/` retired 2026-12-27).

> **Local Toolchain Addendum (2026-12-19).** After this consolidation was drafted without Lean access, the embedded Lean 4 sources were extracted and built locally under Lean `4.33.0` (`import Init` only) as `atlas/ANA-000-ALEPH/lean4/AlephCore/0.0.MinusAlephCore.lean` (historical path, retired 2026-12-27; canonical target: `fm/lean/Aleph/0.0.0.0.0.MinusOne.lean` / `fm/lean/Aleph/Core/HistoricalMinusOne.lean`, `15/15` `#print axioms` checks reporting `does not depend on any axioms`) and `atlas/ANA-000-ALEPH/lean4/AlephCore/4.0.ConstructiveSynthesis.lean` (historical path, retired 2026-12-27; canonical target: `fm/lean/Aleph/Core/4.0.ConstructiveSynthesis.lean`, `35/35` `#print axioms` checks reporting `does not depend on any axioms`) via `lake build` (`exit 0`, `19` jobs, zero errors/warnings on both modules). All non-Lean claims, static proofs, Python checks, and source-level status tags below retain the consolidation's original legend.

**Evidence & Verification Legend.** No Lean 4 compilation was executed in this consolidation or in the four underlying investigations. Accordingly, every claim about Lean compilation, zero-axiom status (`Init`-only without `propext`, `funext`, `Classical.choice`, `Quot.sound`, or `omega`), and `#print axioms` audits is tagged **ASSUMED** (reported from source headers/static reading, not Lean-kernel verified). Status tags are strictly separated:

* **PROVED** — standard mathematical proof given here or static proof verified from the supplied mathematical arguments (not Lean-kernel verified).
* **CHECKED** — verified by explicit finite Python computation in this consolidation.
* **CONDITIONAL** — proved strictly under an explicitly stated contract, side condition, or subclass restriction.
* **ASSUMED** — unverified premise (Lean compilation/axiom audits, or stipulated physical frames/constants).
* **CONJECTURE** — plausible generalization supported by instances but unproved.
* **OPEN** — unresolved mathematical question.
* **REFUTED** — falsified by an explicit proof or minimal countermodel.

---

## 1. Executive Mathematical Synthesis

The supplied development (`MinusOneToTOE.lean`) is **not** a linear foundational tower derived from a single primitive, nor does it compress to a universal two-rule (`Lift`/`Forget`) calculus. Separating the four analytical levels reveals why no single investigation captures a unified system:

1. **Structural signature**: The file combines an ambient host metalanguage (dependent type theory with inductive families, `Prop`, `Eq`, `Nat`, `Int`, `Fin`) with a small object-level signature for confrontations (`PartialIncidence` or `Confrontation`), factoring/lifting equations, and reusable binary $\mathbb{Z}/2$-involution schemas.
2. **Generative process**: Rather than a linear derivation chain, the codebase is a **branching DAG with independent islands** anchored around two hubs (`One.KernelO/Factors` and `MinusOne.Confrontation`) plus one genuine algebraic chain (`Tally → Diff → Ratio`).
3. **Obstruction algebra**: Map-factoring and map-lifting demands split cleanly into two independent, dual failure modes—**kernel collision** and **missing image**—linked under retractions (`lf_loss`). However, these two forms are **incomplete**: coherence clashes, arity/pairing failures, non-existence of universal solutions, and constructive witness-extraction prices fall outside them.
4. **Universal properties**: Many structural admissions are **reflections** (universal arrows into a solved subcategory $\mathcal{S}$), and fixed-carrier closures/quotients split into least ($\mu$) vs. greatest ($\nu$) fixed points. Neither characterization is universal: some demands admit no universal solution, some admit incomparable minimal solutions, and some universal reflections necessarily destroy distinctions.

**Architectural verdict on the candidate pipeline** (`PRESENTATION → DEMAND → OBSTRUCTION → ADMISSION CONTRACT → LIFT/FORGET → RECONSTRUCTION → NORMAL FORM`):

* **Restricted Theorem (PROVED/CONDITIONAL)** on two bounded domains: (i) finite factoring systems under fixed finite demand sets (universal `Joint` refinement $\to$ coimage/Nerode normal form), and (ii) cancellative reflective algebraic extensions (`Tally → Diff → Ratio`) plus the free bicyclic retraction monoid $\mathcal{B} = \langle L, F \mid FL = 1 \rangle$.
* **Descriptive Schema (USEFUL)** across confrontation theory, cohomological gluing, and logical-price accounting, where pairing/coupling, coherence/reduction contracts, logical-price bi-implications, and authority fences are irreducible additions.
* **Refuted as a Universal Generative Calculus (REFUTED)** by path-dependent image loss (`ir1_does_not_determine_ir2`), persistent Lawvere diagonals (`confrontation_lawvere_missing_image`), unary non-pairability (`lf_noPair`), non-conservative reflections, and undecidability of general `Future` equivalence.

The proposed four-model alignment (DeepSeek = signature, Nemotron = transition architecture, Intellect = obstruction algebra, Perplexity = universal properties) holds only as a **coarse map of emphasis**, not as four compatible modules of one proven architecture.

### Compact Provenance Table

| Source | Primary Contributions Retained | Principal Claims Repaired or Refuted |
|---|---|---|
| **DeepSeek V4** | Object-language vs. host-metalanguage (`Init`) distinction; mechanical dependency-SCC extraction of a relative signature; polarized port-gluing confrontation summary (`Tok`, `Role`, `Pol`, `Glue`, `LocusEq`, `Read S`); explicit cost-model caveat on minimality. | Overclaim that all layers after `MinusOne` are definitional expansions over the confrontation core (**REFUTED**, R1: zero axioms certifies conservative extension over `Init`, not over `MinusOne`). |
| **Nemotron Super VL 3.5** | Identification of the non-linear branching DAG and cross-dependencies; recurrent 6-phase admission narrative; explicit separation of derived math from `Obligation`/`Decision` fences. | False incomparability of nested signatures $\Lambda \subsetneq \Omega$ (**REFUTED**, R2); conflation of bicyclic word NF `(m,n)` with integer difference $\mathbb{Z}$ (**REFUTED**, R3); overclaim that one cycle generates all layers (**REFUTED**, R1/R4). |
| **Intellect-4** | Independence of kernel collision vs. missing image; DWAR schema; retraction duality (`lf_loss`); persistent Lawvere obstructions; logical prices (`WLEM`/`DNE`); pairing/context irreducibility (`lf_noPair`, 3-channel coupling); free word NF vs. architectural NF; IR-1 vs. IR-2 separation (`ir1_does_not_determine_ir2`); residual reconstruction (`halfN`). | Claim of a single obstruction mechanism for all admissions (**REFUTED**, R4); unformalized incomparability of $\Sigma_1, \Sigma_2$ (**OPEN**, R2). |
| **Perplexity** | Reflection characterization (Law R); $\mu/\nu$ fixed-point split; $\mathbb{Z}/2$-torsor schema recognition and refutation of `Role`/`Polarity` merge (with exact bipartite boundary); cancellativity condition for fractions; genuine $H^1 \cong \mathbb{Z}/3$ 5-vertex wedge repair and obstruction relocation; Tsirelson–Landau refutation of the TOE CHSH sample as quantum; vacuity of `ends_blocks_hilbert_hosts`. | Conflation of order-theoretic $\mu/\nu$ duality with categorical reflection/coreflection duality (**REFUTED**, R6); implicit omission of irreflexivity in the 729-count on 3 loci (**REPAIRED/CHECKED**, §2 & §7). |

---

## 2. Minimal Defensible Structural Signature

### 2.1 Host Metalanguage vs. Object Signature

Lean declaration dependency does not establish semantic derivability (R1). An `Init`-only file with zero external axioms proves only conservative extension over **Lean's host metalanguage**: dependent types with universes (`Type u`), functions, composition, `Prop`, equality (`Eq`), inductive families, `Nat`, `Int`, and `Fin`. Any minimality claim must fix both this host boundary and a representation cost model.

### 2.2 Relative Minimal Signatures (Repaired R2)

Ablation proves necessity **only relative to a specified signature, demand class, and permitted eliminations**—never absolute irreducibility. Nemotron's $\Lambda = \{\text{Mark, Demand, Witness, Lift, Forget}\}$ and $\Omega = \Lambda \cup \{\text{Glue, Orient, Polarity}\}$ satisfy $\Lambda \subsetneq \Omega$; they are **nested layer-specific subsets**, not incomparable minimal signatures.

Two genuinely distinct **presentation-level vs. semantic-level** minimal cores survive for the confrontation hub, plus a separate minimal core for the factoring/algebraic spine:

1. **Confrontation Presentation Core (Dependency-Minimal in File)**:
   * Carrier `Tok`, pointed two-element `Role = {adm, dem}`, pointed two-element `Polarity = {hit, miss}` with fixed-point-free involution `flip`, `Port = Tok × Role`, `verdict : Tok → Polarity`, gluing relation `Glue : Port → Port → Prop` with equivalence closure `LocusEq`, plus the pre-token Yoneda reading `Read S = (X : Type) → (S → X) → X` over `Empty` vs. `Mark` (`Unit`).
   * Jointly minimal *for this presentation* by the four ablations (`ablation_no_tok`, `ablation_single_role`, `ablation_no_polarity`, `ablation_no_glue`), plus `Coherent` (`clashingSystem`) and `no_dup` (`redundant_token_invisible`) for canonical uniqueness.
2. **Confrontation Semantic Core (`PartialIncidence`, Presentation-Eliminated)**:
   * Eliminates `Tok` and `Glue` completely via `confrontation_representation_unique`: a locus set $V$ equipped with two disjoint binary relations $\mathrm{Hit}, \mathrm{Miss} \subseteq V \times V$.
   * Loses only token multiplicity and wiring paths (both observationally invisible under `HasHit`/`HasMiss`/`Coherent`).
3. **Factoring & Algebraic Spine Core**:
   * Carrier maps $\pi: X \to R$, demands $\mathrm{need}: X \to Q$, equations $d \circ \pi = \mathrm{need}$ (factoring) and $a(x) = b$ (lifting), products/pairing (`Joint`), equivalence/congruence relations (`Future`, `LocusEq`), and host arithmetic (`Nat`/`Int`) for `Tally → Diff → Ratio`, `Z3`, `LGGR`, and `TOE`.
   * `Mark` is **not** an unmotivated primitive once reflection is admitted: `Mark = Option Empty` is the free pointed set solving the demand "a natural reader exists" (`premark_possible`), shifting the primitive assumption from the point to the *demand*.

### 2.3 Involution Compression: Schema Sharing vs. Semantic Independence (R7)

Five structures in the file instantiate the same binary algebraic schema (`Role`, `Polarity.flip`, `boolEnds`, `negV`/`oddLoop`, Lawvere's `t`). Six distinct algebraic notions must remain separated:

| Notion | Definition | File Instances |
|---|---|---|
| **One involution** | $(S, \sigma)$ with $\sigma^2 = \mathrm{id}_S$ (fixed points allowed) | Trivial map on `Unit`; reflections |
| **Fixed-point-free (fpf) involution** | $\sigma^2 = \mathrm{id}_S$ and $\forall x,\, \sigma(x) \neq x$ | Exact Lawvere diagonal hypothesis (`Polarity.flip_fpf`, `Ends.free`) |
| **Two-element $\mathbb{Z}/2$-torsor** | 2-element set with free transitive $\mathbb{Z}/2$-action (no basepoint) | Unpointed `boolEnds` / abstract fpf 2-set |
| **Pointed 2-set (`Bool`)** | $\mathbb{Z}/2$-torsor + distinguished basepoint | `d2` (`false`/`true`), `Role` (`adm`/`dem`), `Polarity` (`hit`/`miss`) |
| **Commuting involutions ($V_4 = \mathbb{Z}/2 \times \mathbb{Z}/2$)** | Two independent commuting involutions on relations | Converse $(a,d) \mapsto (d,a)$ and complement $(\mathrm{Hit} \leftrightarrow \mathrm{Miss})$ on `PartialIncidence` |
| **Independent $\mathbb{Z}/2$-grading** | Separate binary sign/parity channel | `oddLoop : Bool` / `negV` in `TOE` (not derived from `Role` or `Polarity`) |

**Compression verdict:** **Schema sharing is PROVED; semantic collapse is REFUTED.** Merging `Role` (domain orientation) into `Polarity` (codomain verdict) via the skew law $\mathrm{Hit}(a,d) \iff \mathrm{Miss}(d,a)$ restricts to fixed points of $\text{converse} \circ \text{complement}$. On 3 loci, skew admits only **27** of **729** irreflexive partial incidences (and 27 of **19,683** arbitrary partial incidences, since skew + disjointness forces irreflexivity) (**CHECKED**), eliminating both `singleWitness` and `g3`. `Role` is eliminable **if and only if** the incidence is bipartite/non-chaining (no locus is both source and target: exactly **37** incidences on 3 loci, both irreflexive and unrestricted (**CHECKED**), covering `bitConfrontation` but not `g3`).

---

## 3. Obstruction Algebra

### 3.1 The Dual First-Order Obstruction Core

For equation-solving demands on maps, two failure modes are **provably independent in both directions**:

1. **Kernel collision (`KernelO`)**: For a factoring demand $\exists d,\, d \circ \pi = \mathrm{need}$, a witness pair $(a, b)$ with $\pi(a) = \pi(b) \wedge \mathrm{need}(a) \neq \mathrm{need}(b)$. `O_blocks_factors` proves $\text{KernelO} \implies \neg\mathrm{Factors}$.
2. **Missing image (`MissingImage`)**: For a lifting/representability demand $\exists x,\, a(x) = b$ (or $\exists a,\, E(a, -) = g$), a witness $b \notin \mathrm{im}(a)$ (or functional vanishing on $\mathrm{im}(a)$ but not at $b$, e.g., holonomy on $\ker d_1 \setminus \mathrm{im}\,d_0$).

**Theorem 3.1 (Factoring Dichotomy, PROVED in metatheory).** $\mathrm{Factors}(\pi, \mathrm{need})$ holds iff (i) $\pi$ is fiber-constant for `need` (no kernel collision) **and** (ii) the induced map on $\mathrm{im}(\pi)$ extends to the whole codomain $R$ (no extension/codomain gap). Both failure modes occur independently (`empty_source_no_O_and_no_factors` gives a pure gap without collision; `missing_image_without_projection_obstruction` and `projection_obstruction_without_missing_image` separate them in confrontations).

**Theorem 3.2 (Retraction Conjugacy, `lf_loss`, PROVED).** Whenever $F \circ L = \mathrm{id}_X$, any missing image $y \notin \mathrm{im}(L)$ yields a kernel collision for $F$: $F(L(F(y))) = F(y)$ while $L(F(y)) \neq y$.

**Theorem 3.3 (Restricted Confrontation–Kernel Bridge, PROVED/CONDITIONAL).** `bitConfrontation_obstruction_iff_kernelO` identifies `PrimitiveProjectionObstruction` with `KernelO` **strictly for `Bool`-valued maps** $\pi, q : X \to \mathrm{Bool}$ (a bipartite subclass). It is an adapter, not a derivation of `One` from `MinusOne`.

### 3.2 Incompleteness of Collision + Gap: Six Distinct Failure Modes (R4)

Kernel collision and missing image do **not** form a complete obstruction algebra. Six structurally distinct failure modes occur in the mathematics:

| Failure Mode | Mathematical Form | File / Minimal Witness | Reducible to Collision / Gap? |
|---|---|---|---|
| **1. Factorization failure** | $\neg \exists d,\, d \circ \pi = \mathrm{need}$ | `O_blocks_factors`, `certificate_gap`, `productLoss`, `counting_obstruction_at_stage` | Yes, classically with inhabited codomain; constructively needs extension + witness principle. |
| **2. Representability / Lifting failure** | $\neg \exists x,\, a(x) = b$ or $\omega \in \ker d_1 \setminus \mathrm{im}\,d_0$ | `tally_subtraction_obstruction`, `diff_division_obstruction`, `confrontation_lawvere_missing_image`, $H^1 \cong \mathbb{Z}/3$ wedge | Yes (missing image / structured cohomological gap). |
| **3. Coherence / Consistency failure** | Violation of Horn/equational invariant (over-determination) | `clashingSystem` (`HasHit ∧ HasMiss` spoofing raw collision without `Coherent`); non-cancellativity breaking cross-sum transitivity | **No** — over-determination inside a presentation, not a map collision or missing image. |
| **4. Arity / Composition / Homomorphism failure** | No operation of required arity or structure-preserving morphism | `lf_noPair` (unary terms cannot pair); `s2_no_hom_to_d2`; `g3_not_rolePreserving`; single-channel shear commuting (`toe_controls`) | **No** — structural signature/morphism obstruction. |
| **5. Universal-property failure** | No reflector, or incomparable minimal solutions | Lawvere representability (no solution); XOR columns $\{x \oplus y\}$ vs. $\{x,y\}$ (incomparable minimal reports) | **No** — second-order failure over the category/poset of solutions. |
| **6. Constructive witness-extraction failure** | Metatheoretic logical price | `cotrans_schema_iff_wlem` ($\Leftrightarrow \mathrm{WLEM}$); stability ($\Leftrightarrow \mathrm{DNE}$); located ($\Rightarrow \mathrm{WLEM}$); converse $\neg\mathrm{Factors} \Rightarrow \mathrm{KernelO}$ | **No** — intuitionistic vs. classical logic separation. |

---

## 4. Structural Admission and Elimination Calculus

### 4.1 Refutation of the Two-Rule Hypothesis (R8)

* **Unary Two-Rule Hypothesis (`Lift`/`Forget` endomorphisms + seed): REFUTED.** `lf_noPair` (`unary_term_drops_one_arg`) proves unary Lift/Forget compositions cannot build binary pairing.
* **Untyped/Broad Two-Rule Hypothesis: VACUOUS or REFUTED.** Defining `Lift` so broadly that it absorbs binary product formation, multi-channel coupling, negative coherence predicates, and logical axioms empties the hypothesis of falsifiable content. Under any sharp typed definition (e.g., `Lift` = single-demand reflection unit; `Forget` = demand-preserving quotient/normalizer), four transition classes are irreducible:

| Transition Class | Mathematical Action | Exemplars | Cannot Reduce To |
|---|---|---|---|
| **1. Adjoin / Reflect (Gap-Lift)** | Universal arrow $\eta: P \to R(P)$ solving an existential/equational gap | `Empty → Mark`, `Tally → Diff`, `Diff → Ratio`, `Cl`, `Option`, covering space | Quotient/Forget (adds new elements or closure derivations; note `erasure_completion` is a **Lift/closure**, not a Forget). |
| **2. Join / Pair / Couple (Product-Lift)** | Binary/monoidal combination of reports or subsystems | `Joint π q`, `SelfPairing`, `CoupledSection`, multi-channel `Defect` coupling | Unary Lift (`lf_noPair`, single-channel shear ablation). |
| **3. Quotient / Normalize (Forget)** | Erase structure preserving declared demand $D$, optionally retaining a residual inverse | `Future` congruence, `Diff.normalize` (with residual `halfN`), `Ratio.same`, `no_dup` reduction, rehousing `ConfrontationIso`, `LocusEq` path-forgetting | Lift (reduces distinctions; may destroy undeclared demands like image, scale, or exactness). |
| **4. Constrain / Price / Fence (Contract)** | Restrict admissible presentations, record exact logical prices, or block uncertified semantic leaps | `Coherent`, `ExclusiveHit`/`Miss`, `no_dup`, `WLEM`/`DNE` prices, data-bearing `Obligation`, `certified ≠ permitted` | Lift or Forget (neither freely enriches a carrier nor quotients a presentation; defines legality of the transition). |

### 4.2 Obstruction Creation and Relocation

Admissions do not merely delete obstructions; they frequently **create** or **relocate** them:

* **Gap removal $\to$ Collision creation**: Localizing $\mathbb{Z}/6$ at $2$ solves $2x = 1$ universally via $\eta: \mathbb{Z}/6 \to (\mathbb{Z}/6)[1/2] \cong \mathbb{Z}/3$, forcing $\eta(3) = 0$ (since $2 \cdot 3 = 0$).
* **Global gap $\to$ Local non-closedness or Monodromy**: On the 5-vertex filled+hollow triangle ($H^1 \cong \mathbb{Z}/3$, §7), filling the hollow 2-cell converts closed-but-nonexact $\omega$ into a non-closed cochain; passing to a covering space makes $\omega$ exact while recording the obstruction as monodromy.
* **Diagonal regeneration**: Enlarging $A \hookrightarrow A'$ to cover a missing function $g: A \to Y$ (with fpf involution on $Y$) regenerates a fresh missing diagonal on $A'$.

---

## 5. Universal Properties of Admissions

### 5.1 Reflection (Law R) and Solution Taxonomy (R5)

**Law R (CONDITIONAL/PROVED).** Let $\mathcal{C}$ be a category of presentations and $\mathcal{S} \subseteq \mathcal{C}$ the full subcategory satisfying demand $D$. Whenever $\mathcal{S}$ is **reflective** in $\mathcal{C}$ (for example, equational/Horn classes in locally presentable categories), the canonical admission is the reflector unit $\eta_P : P \to R(P)$: every morphism $P \to Q$ ($Q \in \mathcal{S}$) factors uniquely through $\eta_P$. This unifies `Empty → Mark` (`Option`), `Tally → Diff` (group completion), `Diff → Ratio` (localization), `LocusEq` (equivalence closure), `Cl` (least rule closure), and `Joint` (join in the partition lattice on a fixed $X$).

Six solution concepts must be strictly distinguished:

1. **Universal solution**: Initial object in the comma category $P \downarrow \mathcal{S}$ (unique up to unique isomorphism).
2. **Least solution**: Universal solution in a preorder/poset (`LocusEq`, `Cl`, `Joint` in report-refinement order).
3. **Minimal solution**: No strictly smaller solution between $P$ and $P^*$; need not be least or universal.
4. **Minimum-cost solution**: Minimizes an extrinsic complexity functional (cost-model dependent, e.g., DeepSeek's minimal signature).
5. **Incomparable minimal solutions**: Distinct minimal solutions with no comparison morphism between them (XOR sub-columns $\{x \oplus y\}$ vs. $\{x, y\}$ on $\mathrm{Bool}^2$ for demand $x \oplus y$).
6. **No solution**: $P \downarrow \mathcal{S} = \emptyset$ (Lawvere representability, `s2 → d2`, $\mathbb{N} \hookrightarrow \mathrm{Bool}$).

### 5.2 Conservativity, Cancellativity, and Retractability

**Theorem 5.1 (Cancellativity Equivalence, PROVED for all commutative monoids).** Let $(M, +, 0)$ be a commutative monoid, $\sim$ the witness-free cross-sum relation $(a,b) \sim (c,d) \iff a+d = b+c$ on $M \times M$, and $\eta: M \to G(M)$ the universal group-completion arrow. The following are equivalent:
1. $M$ is cancellative ($\forall x,y,z,\; x+z = y+z \implies x = y$).
2. $\sim$ is transitive (hence an equivalence relation, matching `Diff.same` without an existential witness $k$).
3. $\eta: M \to G(M)$ is injective (conservative admission).

*Proof.* $(1 \Rightarrow 2,3)$ is standard (adding $a+d=b+c$ and $c+f=d+e$ and cancelling $c+d$ yields $a+f=b+e$; $\eta(x)=\eta(y) \iff \exists k,\, x+k=y+k \implies x=y$). $(2 \Rightarrow 1)$: If $x+z = y+z$, then $(x,0) \sim (y+z,z)$ (as $x+z = 0+y+z$) and $(y+z,z) \sim (y,0)$ (as $(y+z)+0 = z+y$); transitivity gives $(x,0) \sim (y,0)$, so $x = y$. $(3 \Rightarrow 1)$: $x+z=y+z \implies \eta(x)=\eta(y) \implies x=y$. $\square$

**Consequence for Retractions (PROVED).** A universal lift $\eta: P \to R(P)$ admits a left inverse $F$ ($F \circ \eta = \mathrm{id}_P$) **only if** $\eta$ is injective (conservative). Moreover, conservativity is **not sufficient** for an *algebraic* retraction: $\mathbb{N} \hookrightarrow \mathbb{Z}$ is conservative and split as a map of *sets* ($z \mapsto \max(z,0)$), but admits **no** monoid retraction $\mathbb{Z} \to \mathbb{N}$ (any monoid homomorphism sends $1$ and $-1$ to $0$).

### 5.3 Fixed-Point Architecture: Order Duality $\neq$ Categorical Duality (R6)

Perplexity's $\mu/\nu$ identification (`Lift` = least fixed point $\mu$; `Forget` = greatest fixed point $\nu$) requires a strict lattice contract: a **fixed ambient carrier**, a **complete lattice** $(L, \le)$ (or $\omega$/$\omega^{\mathrm{op}}$-cpo for constructive iteration), and a **monotone** (or $\omega$-continuous/cocontinuous) endofunction $\Phi: L \to L$.

**Refutation of general "Lift = $\mu$ / Forget = $\nu$ = Coreflection" (REFUTED):**
1. **Order duality vs. categorical duality**: Reversing $\le$ inside a fixed relation lattice swaps inductive closure (`LocusEq`, `Cl`) and coinductive congruence (`Future`). It is **not** categorical reflection vs. coreflection. Passing to the quotient $X \to X/\mathrm{Future}$ is the image factorization of the final-coalgebra morphism $X \to Q^{A^*}$ (a reflection into extensional/observable systems), not a coreflection $K(X) \to X$.
2. **`LocusEq` is both $\mu$ and a `Forget`**: `LocusEq` is the *least* equivalence relation containing `Glue` ($\mu$), yet it *forgets* port identity and wiring paths.
3. **Carrier-changing lifts and normalizers lie outside fixed-carrier lattices**: `Tally → Diff` and `Diff → Ratio` are carrier-enlarging left adjoints, not lattice $\mu$-fixed points; `Diff.normalize` is an idempotent representative selector ($L \circ F$), neither $\mu$, $\nu$, nor a coreflection.

---

## 6. Normal Forms and Reconstruction

### 6.1 Bicyclic Monoid vs. Integer Difference (Repaired R3)

Let $\mathcal{B} = \langle L, F \mid FL = 1 \rangle$ be the free retraction monoid (function-composition order: $F \circ L = \mathrm{id}$).

* **Exact Normal Form of $\mathcal{B}$ (PROVED, `lf_allModels`)**: Every word reduces uniquely to $L^m F^n$ ($m, n \in \mathbb{N}$) with multiplication $(L^m F^n)(L^p F^q) = L^{m+p-\min(n,p)} F^{n+q-\min(n,p)}$. $\mathcal{B}$ is **non-commutative** ($FL = 1 \neq LF$) and contains nontrivial idempotents $e_k = L^k F^k$ ($e_k^2 = e_k$, **CHECKED**). Two words agree across *all* retraction models iff $(m, n) = (m', n')$ as ordered pairs.
* **Five Distinct Objects (never to be conflated)**:
  1. **Bicyclic monoid $\mathcal{B}$**: Pairs $(m, n) \in \mathbb{N}^2$ with pair equality.
  2. **Group completion $G(\mathcal{B}) \cong \mathbb{Z}$**: Quotient by $LF = 1$ via $\phi(L^m F^n) = m - n$, identifying $(m, n) \sim (m', n') \iff m + n' = m' + n$.
  3. **Retraction models**: $(Y, l, f)$ with $f \circ l = \mathrm{id}_Y$; $l \circ f$ is an idempotent projecting onto $\mathrm{im}(l)$, strictly $\neq \mathrm{id}_Y$ whenever $l$ is non-surjective.
  4. **Invertible models**: $(Y, l, f)$ with **both** $f \circ l = \mathrm{id}_Y$ and $l \circ f = \mathrm{id}_Y$; these factor through $\mathbb{Z}$.
  5. **Demand-relative semantic equivalence**: Given $q: Y \to Q$, $u \equiv_q v \iff q \circ \mathrm{eval}(u) = q \circ \mathrm{eval}(v)$; depends on the specific $q$-coimage and can collapse intermediate idempotents without global invertibility.

**Exact passage contract from $\mathcal{B}$ to $\mathbb{Z}$ (PROVED):** Adjoining the dual law $LF = 1$ (equivalently restricting to invertible/surjective-$L$/injective-$F$ models, or taking the maximal group quotient of $\mathcal{B}$) passes from bicyclic normal forms $L^m F^n$ to integer differences $m - n$. Nemotron's identification of `lf_allModels` with `Diff.normalize_eq_iff` is **REFUTED**: `Diff` is the Grothendieck group of the *commutative* monoid $(\mathbb{N}, +, 0)$, not the bicyclic monoid $\mathcal{B}$.

### 6.2 Architectural Normal Forms, IR-1 vs. IR-2, and Residual Reconstruction

Free word normalization (`lf_allModels`) is **not** an architectural normal form.

* **Confrontation Reconstruction (`confrontation_representation_unique`, CONDITIONAL)**: Canonical presentation is unique up to `ConfrontationIso` **if and only if** the reduction contract `no_dup` is enforced; without `no_dup`, duplicated tokens are observationally invisible (`redundant_token_invisible`) yet break isomorphism.
* **Factoring Normal Form (Finite Demand-Relative Theorem, PROVED/CONDITIONAL)**: For finite $X$ and a finite set of factoring demands $\{q_i\}$, iterated `Joint` terminates in at most one step per demand, and its coimage (or Nerode quotient $X/\mathrm{Future}$ for finite-state dynamics) is the unique universal minimal sufficient report up to isomorphism.
* **IR-1 vs. IR-2 Separation (`ir1_does_not_determine_ir2`, PROVED)**: `d0N` and `d0Ntwice = twiceN³ ∘ d0N` have identical IR-1 factoring power ($\forall Q,\mathrm{need},\; \mathrm{Factors}(\mathrm{d0N}, \mathrm{need}) \leftrightarrow \mathrm{Factors}(\mathrm{d0Ntwice}, \mathrm{need})$), enabled by the **residual inverse** `halfN` satisfying `halfN ∘ twiceN = normalize`, yet strictly different IR-2 images (`cycleWitnessG` is absent from $\mathrm{im}(\mathrm{d0Ntwice})$ via `diff_division_obstruction`).
* **Impossibility of a Universal Normal Form (REFUTED)**: Blocked by (i) persistent Lawvere diagonals (non-termination under universal representability), (ii) undecidability of general `Future` equivalence (halting reduction), (iii) path-dependent IR-2 image loss (`ir1_does_not_determine_ir2`), and (iv) unbounded arithmetic rung obstructions beyond halving.

---

## 7. Countermodels, Cohomological Repair, and Physical Limits

### 7.1 Minimal Decisive Countermodels

| Countermodel | What It Refutes | Status |
|---|---|---|
| `EmptyCarrier` (`no_empty_reader`, `empty_source_no_O_and_no_factors`) | Eliminability of `Mark`; "$\neg\mathrm{Factors} \implies \mathrm{KernelO}$" (pure gap without collision) | PROVED (file) |
| `clashingSystem` (`incoherent_self_clash_spoofs_raw_collision`) | Raw projection obstruction without `Coherent`/exclusivity contracts | PROVED (file) |
| `redundant_token_invisible` | Unconditional uniqueness of confrontation presentations without `no_dup` | PROVED (file) |
| `singleWitness` and `g3` (3-locus incidences: 27 skew / 37 bipartite out of 729 irreflexive or 19,683 total) | Merging `Role` into `Polarity`; symmetric apartness (`s2_no_hom_to_d2`) | PROVED / CHECKED |
| `confrontation_lawvere_missing_image` | Universal obstruction removal; termination of representability lifts | PROVED (file) |
| `lf_noPair` (`unary_term_drops_one_arg`) | Unary `Lift`/`Forget` two-rule completeness | PROVED (file) |
| Bicyclic $(1,1)^2 = (1,1) \neq (0,0)$ in $(\mathbb{N}, S, \mathrm{pred})$ | Identification of free `Lift`/`Forget` NF with integer difference $\mathbb{Z}$ | PROVED / CHECKED |
| Localization $\mathbb{Z}/6 \to (\mathbb{Z}/6)[1/2] \cong \mathbb{Z}/3$ | Conservativity of all universal reflections; witness-free cross-relations on non-cancellative monoids | PROVED |
| XOR report columns $\{x \oplus y\}$ vs. $\{x,y\}$ on $\mathrm{Bool}^2$ | Uniqueness of inclusion-minimal sufficient report subsets | PROVED / CHECKED |
| `d0N` vs. `d0Ntwice` (`ir1_does_not_determine_ir2`) | Confluence of admission paths under image demands; "IR-1 determines IR-2" | PROVED (file) |
| `equal_support_separates_exact_and_nonexact` (`(1,2,0)` vs. `(1,1,0)` over $\mathbb{Z}/3$) | Adequacy of incidence support to detect additive exactness | PROVED (file) |
| `LU_not_injective` (`delta` 1 vs. 2) | Scale preservation under `ZeroRel` forget | PROVED (file) |
| Filled triangle over $\mathbb{Z}/3$ ($|\mathrm{exact}| = |\mathrm{closed}| = 9$) | Existence of a genuine closed-but-nonexact $H^1$ class in the file's `Z3` complex | CHECKED |
| **5-vertex filled+hollow triangle** $(0,1,2) \cup \partial(2,3,4)$ over $\mathbb{Z}/3$ ($|\mathrm{exact}| = 81$, $|\mathrm{closed}| = 243$, $H^1 \cong \mathbb{Z}/3$) | Minimal genuine closed-but-nonexact repair ($\omega = 1$ on edge $(2,3)$, $0$ elsewhere); coefficient sensitivity shown by $\mathbb{R}P^2$ ($H^1(\mathbb{Z}/2) = \mathbb{Z}/2$, $H^1(\mathbb{Z}/3) = 0$) | PROVED / CHECKED |
| Halting reduction for `Future` | Decidability of observational equivalence on general step functions | PROVED |

### 7.2 Physical Boundaries (R9)

Four categories must remain strictly separated; **no physical law is derived in the file**:

| Construct | Layer Type | Audit Finding & Exact Boundary | Status |
|---|---|---|---|
| `relativistic_path_reunion` (`¬fits 10 6`) | Finite `Int` control | Arithmetic holonomy of 3-4-5 intervals is elementary; flat Minkowski metric and $c=1$ proper-time reading are **independent assumptions**. | Arithmetic PROVED; Physics **ASSUMED** |
| `chshCorr` table `(20, 20, 20, -10)` at scale 25 | Finite `Int` control | Scaled correlators $(0.8, 0.8, 0.8, -0.4)$ give $S = 2.8$ against unproved constant bound `50` ($S \le 2$). Under zero-marginal correlator reading, $3\arcsin(0.8) + \arcsin(0.4) \approx 3.1934 > \pi$ violates the Tsirelson–Landau criterion; LP decomposition yields minimum PR weight $0.4$ ($0.4\,\mathrm{PR} + 0.6\,\mathrm{local}$). **Lives in the no-signalling polytope strictly outside the quantum set**. | Arithmetic/LP/Landau **CHECKED**; Quantum reading **REFUTED** |
| `toe_controls` commutator `(-80, 0)` | Finite `Int × Int` control | Equals $-\mathrm{elapsed} \times \mathrm{excess}$ from orthogonal horizontal/vertical integer shears; parallel shears commute to `(0,0)`. `oddLoop` is a stipulated input bit. | Arithmetic PROVED; Physics **ASSUMED** |
| `X/Z` on `V2` ($XZ = -ZX$) | Finite `Int × Int` control | Realizes $D_4 \subset \mathrm{GL}_2(\mathbb{Z})$ (a $\mathbb{Z}/2$ central extension); does not derive Hilbert space or quantum mechanics. | Arithmetic PROVED; Physics **ASSUMED** |
| `ends_blocks_hilbert_hosts` | Combinatorial fence | Blocks injections $\mathbb{N} \hookrightarrow X$ for $|X|=2$ by pigeonhole. **Vacuous against finite quantum representations**, since a qubit is $\mathrm{Fin}\,2$-indexed, not $\mathbb{N}$-indexed. | Math PROVED; Anti-quantum claim **REFUTED** |
| `lggr_three_patch_all_green_global_red` | Stipulated toy model | Hand-coded local tally $0$ vs. global $I=6$; `CoupledSection` forces $I=0$ only under an explicit shared-fiber coupling admission. | Arithmetic PROVED; Defect model **ASSUMED** |
| Probability & tensor composition | Absent | No measure theory, no Bell inequality proof, no non-Cartesian quantum tensor product in the file (`diag_pt_nat` weakens Cartesian naturality only on points, per Fox's theorem). | Derivation **REFUTED** |
| `certificate_gap`, `open_fiber_supplies_no_authority`, `Obligation` | Firewall theorem | Verification bit does not factor authorization bit (`O_blocks_factors`); every physical `Target` requires an explicit data-bearing `Obligation` with no default instance. | Firewall **PROVED**; Physical bridges **ASSUMED** |

---

## 8. Mathematical Dependency DAG

Discarding narrative namespaces (`? → MinusOne → One → ... → TOE`), the actual mathematical dependency structure is a **hub-and-spoke DAG with independent islands and one depth-3 algebraic chain**:

```text
Host Metalanguage: Init (CIC, Type u, Prop, Eq, inductives, Nat, Int, Fin)
  │
  ├──► SubMinusOne (Read S / Yoneda, Empty vs Mark) [standalone]
  │        └──► (used ONLY in MinusOne ablation proofs, not definitions)
  │
  ├──► MinusOne (Confrontation: Tok, Role, Polarity, Glue, LocusEq, Coherent) [HUB 1]
  │        ├──► bitConfrontation adapter (Bool-valued π, q only) ──► One
  │        └──► PrimitiveDifference.singleWitnessPtd (bypasses One & Aleph)
  │
  ├──► One (KernelO, Factors, FiberConstant, Joint) [HUB 2 — MAIN SPINE]
  │        ├──► Aleph.Capacity & ProductLoss (pigeonhole + O_blocks_factors)
  │        ├──► LiftForgetAndCohomology.ir1_does_not_determine_ir2 (uses Factors)
  │        └──► TOE.certificate_gap & Loss audits (uses Factors)
  │
  ├──► Aleph.Dynamics & Erasure (Future, Cl, PartialSection) [ISLAND]
  │
  ├──► PrimitiveDifference.Apartness (Idx3, WLEM/DNE prices, LU_not_injective) [ISLAND + singleWitness link]
  │
  ├──► LiftForget Words (Op, norm, lf_allModels, lf_loss, lf_noPair) [ISLAND: bicyclic monoid]
  │
  ├──► Arithmetic Chain (GENUINE DEPTH-3 TOWER):
  │        Tally ──(x+1=0)──► Diff ──(2x=1)──► Ratio
  │                             │
  │                             ├──► TOE.Loss.phase & Defect arithmetic
  │                             └──► ir1_does_not_determine_ir2 (twiceN / halfN)
  │
  ├──► Cohomology & LGGR (Z3 filled triangle; hand-coded 3-patch defect & CoupledSection) [ISLAND + Factors link]
  │
  └──► TOE Finite Controls (fits, CHSH table, shears, X/Z, Ends) [ISLANDS]
           └──► grand_synthesis_audit (pure conjunction fan-in; derives nothing new)
```

---

## 9. Claim Ledger

| # | Principal Claim | Status | Verification Basis / Boundary |
|---|---|---|---|
| 1 | `MinusOneToTOE.lean` compiles axiom-free over `Init` (`#print axioms` census) | **ASSUMED** | Reported in source; no Lean 4 compilation performed in consolidation. *(See 2026-12-19 Local Toolchain Addendum above for subsequent local Lean `4.33.0` build.)* |
| 2 | Namespace structure is a linear tower derived from Primitive Difference | **REFUTED** | Actual structure is a hub-and-spoke DAG with independent islands (§8). |
| 3 | Zero axioms over `Init` implies derivation from `MinusOne.Confrontation` | **REFUTED** | Confuses host-metalanguage conservatism with object-level derivability (R1). |
| 4 | `Tok` and `Glue` are eliminable via `PartialIncidence` up to iso under `no_dup` | **CONDITIONAL** | `confrontation_representation_unique`; fails without `no_dup` (`redundant_token_invisible`). |
| 5 | Nemotron's $\Omega$ and $\Lambda$ are incomparable minimal signatures | **REFUTED** | Strictly nested ($\Lambda \subsetneq \Omega$); layer-relative necessity only (R2). |
| 6 | Incomparable minimal sufficient reports exist for fixed demands | **PROVED / CHECKED** | $\{x \oplus y\}$ vs. $\{x, y\}$ on $\mathrm{Bool}^2$ for demand $x \oplus y$. |
| 7 | `Role` and `Polarity` can be merged into one $\mathbb{Z}/2$-torsor | **REFUTED** | Skew merge retains only 27/729 irreflexive (27/19,683 total) 3-locus incidences (**CHECKED**); `Role` eliminable iff bipartite (37 cases, **CHECKED**). |
| 8 | Kernel collision and missing image are independent obstruction forms | **PROVED** | Separated in both directions (`empty_source`, confrontation countermodels, `ir1_does_not_determine_ir2`). |
| 9 | Under retraction ($F \circ L = \mathrm{id}$), missing image in $L \implies$ kernel collision in $F$ | **PROVED** | `lf_loss` (retraction conjugacy). |
| 10 | Collision + missing image is a complete obstruction algebra | **REFUTED** | Excludes coherence clashes, arity/pairing (`lf_noPair`), universal-property failures, and constructive witness prices (R4). |
| 11 | Unary `Lift`/`Forget` (+ seed) generates the architecture | **REFUTED** | `lf_noPair`; typed version requires pairing, contracts, prices, and fences (R8). |
| 12 | Free `Lift`/`Forget` NF under $FL = \mathrm{id}$ equals integer difference $\mathbb{Z}$ | **REFUTED** | Free algebra is the non-commutative bicyclic monoid $\mathcal{B}$ ($LF \neq 1$); $\mathbb{Z}$ requires $LF = 1$ (R3). |
| 13 | Reflective subcategories unify `Mark`, `Diff`, `Ratio`, `LocusEq`, `Cl`, `Joint` | **CONDITIONAL** | Valid when solved class $\mathcal{S}$ is reflective (Law R); fails for Lawvere representability and XOR sub-columns (R5). |
| 14 | Cross-sum transitivity $\iff$ cancellativity $\iff$ conservative group completion | **PROVED** | Theorem 5.1 holds for all commutative monoids; $\mathbb{Z}/6 \to (\mathbb{Z}/6)[1/2]$ shows non-conservative reflection. |
| 15 | `Lift = \mu` and `Forget = \nu` matches categorical reflection/coreflection duality | **REFUTED** | Conflates fixed-carrier order duality with categorical adjoint duality (R6). |
| 16 | Universal architectural normal form exists | **REFUTED** | Blocked by Lawvere persistence, `Future` undecidability, `ir1_does_not_determine_ir2`, and open arithmetic rungs. |
| 17 | Restricted normal form exists for finite factoring systems & bicyclic words | **CONDITIONAL** | Finite `Joint` + coimage/Nerode quotient; $\mathcal{B}$ word NF $L^m F^n$ (§6). |
| 18 | Universal apartness cotransitivity $\iff \mathrm{WLEM}$; stability $\iff \mathrm{DNE}$ | **PROVED** | Exact logical prices in `PrimitiveDifference` (static reading). |
| 19 | Converse $\neg\mathrm{Factors}(\pi, \mathrm{need}) \implies \exists a,b,\; \mathrm{KernelO}$ is constructive | **CONJECTURE (FALSE)** / **OPEN** | Exact constructive price (expected Markov/`WLPO`/`LEM` depending on domain/decidability) unproved. |
| 20 | File's $\mathbb{Z}/3$ complex exhibits closed-but-nonexact $H^1$ | **REFUTED / CHECKED** | Filled triangle has $|\mathrm{exact}| = |\mathrm{closed}| = 9$ ($H^1 = 0$); 5-vertex wedge repair gives $81$ vs. $243$, $H^1 \cong \mathbb{Z}/3$ (**CHECKED**). |
| 21 | File's CHSH table `(20, 20, 20, -10)` is a finite quantum representation | **REFUTED / CHECKED** | $3\arcsin(0.8) + \arcsin(0.4) \approx 3.1934 > \pi$ violates Tsirelson–Landau; minimum PR weight $0.4$ (super-quantum no-signalling box). |
| 22 | `ends_blocks_hilbert_hosts` blocks finite quantum representations | **REFUTED** | Pigeonhole on $\mathbb{N} \hookrightarrow X$ is vacuous against $\mathrm{Fin}\,2$-indexed qubits. |
| 23 | Physical laws are derived before `Obligation` bridges | **REFUTED** | `certificate_gap` and `open_fiber_supplies_no_authority` enforce the firewall; physical models are independent assumptions (R9). |

---

## Appendix: Finite Computational Checks (Python)

### Check 1 — Tsirelson–Landau, 3-Loci Counts, Bicyclic Monoid, and $\mathbb{Z}/3$ Complexes

```python
import math
import numpy as np

# 1. Check Tsirelson-Landau / Masanes condition for (0.8, 0.8, 0.8, -0.4)
c = [0.8, 0.8, 0.8, -0.4]
s = sum(math.asin(x) for x in c[:3]) - math.asin(c[3])
print("CHSH S =", c[0] + c[1] + c[2] - c[3])
print("Sum of arcsines =", s, "vs pi =", math.pi, "exceeds pi?", s > math.pi)

# 2. Check Perplexity's 3-loci partial incidences (irreflexive: 6 ordered pairs)
# Each of 6 ordered pairs (i,j) with i!=j can be 0 (neither), 1 (hit), 2 (miss)
import itertools
pairs = [(i,j) for i in range(3) for j in range(3) if i != j]
total = 0
skew = 0
bipartite_like = 0 # no locus is both source and target
for vals in itertools.product([0,1,2], repeat=6):
    total += 1
    d = dict(zip(pairs, vals))
    # skew: hit(a,b) <-> miss(b,a)
    is_skew = all((d[(a,b)] == 1) == (d[(b,a)] == 2) for (a,b) in pairs)
    if is_skew:
        skew += 1
    # bipartite / no chaining: no locus is both source of an edge and target of an edge
    sources = {a for (a,b), v in d.items() if v != 0}
    targets = {b for (a,b), v in d.items() if v != 0}
    if sources.isdisjoint(targets):
        bipartite_like += 1

print(f"Irreflexive 3-loci: total={total}, skew={skew}, no-chaining={bipartite_like}")

# Also check with reflexive pairs (9 pairs)
pairs9 = [(i,j) for i in range(3) for j in range(3)]
no_chain9 = 0
for vals in itertools.product([0,1,2], repeat=9):
    d = dict(zip(pairs9, vals))
    sources = {a for (a,b), v in d.items() if v != 0}
    targets = {b for (a,b), v in d.items() if v != 0}
    if sources.isdisjoint(targets):
        no_chain9 += 1
print(f"All 9 pairs 3-loci: total={3**9}, no-chaining={no_chain9}")

# 3. Check bicyclic monoid vs Z
# B = {(m,n) : m,n >= 0}, (m,n)*(p,q) = (m + p - min(n,p), n + q - min(n,p))
def bmul(a, b):
    m, n = a
    p, q = b
    k = min(n, p)
    return (m + p - k, n + q - k)

# Check (1,1)*(1,1) = (1,1) (idempotent! LF is idempotent, not identity!)
print("Bicyclic (1,1)*(1,1) =", bmul((1,1), (1,1)))
print("Bicyclic (1,0)*(0,1) =", bmul((1,0), (0,1)), "vs (0,1)*(1,0) =", bmul((0,1), (1,0)))
# Check non-commutativity: (1,0)*(0,1) = (1,1) != (0,0) = (0,1)*(1,0)

# 4. Check filled triangle (0,1,2) + hollow triangle (2,3,4) over Z3
# Vertices 0,1,2,3,4; Edges: (0,1),(1,2),(0,2),(2,3),(3,4),(2,4); Face: (0,1,2)
# d0(f)(u,v) = f(v) - f(u) mod 3
# d1(w)(0,1,2) = w(0,1) + w(1,2) - w(0,2) mod 3
edges = [(0,1),(1,2),(0,2),(2,3),(3,4),(2,4)]
exact_set = set()
for f in itertools.product(range(3), repeat=5):
    w = tuple((f[v] - f[u]) % 3 for u, v in edges)
    exact_set.add(w)
closed_set = set()
for w in itertools.product(range(3), repeat=6):
    if (w[0] + w[1] - w[2]) % 3 == 0:
        closed_set.add(w)
print(f"Z3 wedge: |exact|={len(exact_set)}, |closed|={len(closed_set)}, ratio={len(closed_set)//len(exact_set)}, exact<=closed? {exact_set <= closed_set}")

# 5. Check filled triangle alone over Z3 (3 vertices, 3 edges, 1 face)
edges3 = [(0,1),(1,2),(0,2)]
exact3 = {tuple((f[v]-f[u])%3 for u,v in edges3) for f in itertools.product(range(3), repeat=3)}
closed3 = {w for w in itertools.product(range(3), repeat=3) if (w[0]+w[1]-w[2])%3 == 0}
print(f"Z3 filled triangle: |exact|={len(exact3)}, |closed|={len(closed3)}, equal? {exact3 == closed3}")
```

```text
CHSH S = 2.8000000000000003
Sum of arcsines = 3.1934025000723247 vs pi = 3.141592653589793 exceeds pi? True
Irreflexive 3-loci: total=729, skew=27, no-chaining=37
All 9 pairs 3-loci: total=19683, no-chaining=37
Bicyclic (1,1)*(1,1) = (1, 1)
Bicyclic (1,0)*(0,1) = (1, 1) vs (0,1)*(1,0) = (0, 0)
Z3 wedge: |exact|=81, |closed|=243, ratio=3, exact<=closed? True
Z3 filled triangle: |exact|=9, |closed|=9, equal? True
```

### Check 2 — Minimum PR-Box Weight LP for `(0.8, 0.8, 0.8, -0.4)`

```python
from scipy.optimize import linprog
import numpy as np
import itertools

# Local deterministic CHSH correlators (a0*b0, a0*b1, a1*b0, a1*b1) for a0,a1,b0,b1 in {-1,1}
local_verts = []
for a0, a1, b0, b1 in itertools.product([-1, 1], repeat=4):
    v = (a0*b0, a0*b1, a1*b0, a1*b1)
    if v not in local_verts:
        local_verts.append(v)

# PR boxes in correlator space: 8 vertices with 3 ones and 1 minus one (or 3 minus ones and 1 one)
pr_verts = []
for signs in itertools.product([-1, 1], repeat=4):
    if np.prod(signs) == -1:
        pr_verts.append(signs)

print("Unique local correlator vertices:", len(local_verts), "PR vertices:", len(pr_verts))

# Minimize sum of PR weights subject to sum_i w_i v_i = target, sum w_i = 1, w_i >= 0
target = np.array([0.8, 0.8, 0.8, -0.4])
all_verts = np.array(local_verts + pr_verts, dtype=float).T # shape (4, 16)
n_loc = len(local_verts)
n_pr = len(pr_verts)
c = np.array([0.0]*n_loc + [1.0]*n_pr)
A_eq = np.vstack([all_verts, np.ones((1, n_loc + n_pr))])
b_eq = np.append(target, 1.0)
res = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=(0, 1))
print("Min PR weight:", res.fun, "success:", res.success)
# Notice also: for any local vert, S <= 2; for PR vert, S <= 4.
# So S = 2.8 <= 2*(1-p) + 4*p = 2 + 2p => p >= 0.4!
# And 0.4*(1,1,1,-1) + 0.6*(2/3, 2/3, 2/3, 0) -- check if (2/3,2/3,2/3,0) is local:
# 1/3*(1,1,1,1) + 1/3*(1,1,1,-1)? No, (1,1,1,-1) is PR!
# Let's print the actual decomposition found:
for idx, val in enumerate(res.x):
    if val > 1e-6:
        kind = "LOCAL" if idx < n_loc else "PR"
        v = local_verts[idx] if idx < n_loc else pr_verts[idx - n_loc]
        print(f"  {kind} {v}: {val:.4f}")
```

```text
Unique local correlator vertices: 8 PR vertices: 8
Min PR weight: 0.40000000000000013 success: True
  LOCAL (1, 1, 1, 1): 0.3000
  LOCAL (1, -1, 1, -1): 0.1000
  LOCAL (1, 1, -1, -1): 0.1000
  LOCAL (-1, 1, 1, -1): 0.1000
  PR (1, 1, 1, -1): 0.4000
```

---

# Raw Model Investigations (Source Archive)

## DEEPSEEKV4

## Short answer

There are two different “calculi” one might mean, and they should be kept separate.

1. **Ambient proof calculus**: Lean 4’s core dependent type theory with inductive families — the fragment of `Init` used here (CIC with universes and inductives, without `propext`, `funext`, `Classical.choice`, `Quot.sound`, or `omega`). The file is a conservative extension of that.
2. **Content-specific generative calculus**: the smallest mathematical signature that generates the whole tower is the **calculus of polarized, port-gluing confrontations**, seeded by the **Yoneda/continuation reading** and the **empty-vs-mark distinction**.

In content terms, that calculus can be written as a two-sorted relational calculus with:

- a carrier sort `Tok`;
- a two-element role sort `Role = {adm, dem}`;
- a two-element polarity sort `Pol = {hit, miss}` with involution `flip`;
- `Port = Tok × Role`;
- a verdict map `verdict : Tok → Pol`;
- a gluing relation `Glue : Port → Port → Prop`, with `LocusEq` its equivalence closure;
- the pre-token reading principle  
  `Read S = (X : Type) → (S → X) → X`  
  with naturality (`premark_representation`), plus `Empty` vs `Unit` as the zero/one distinction.

Equivalently: a **signed directed multigraph with two-role half-edges and an equivalence relation on half-edges**, together with the Yoneda/continuation principle for readings before tokens are named.

Everything after `MinusOne` — `AlephCore.Kernel`, `Aleph` dynamics/pigeonhole/erasure, `PrimitiveDifference` pointed relations and apartness, `Lift/Forget` word normal forms, arithmetic ladder, cohomology/LGGR, TOE fences — is a definitional expansion and theorem layer over that signature. No new axioms are introduced; the header’s `#print axioms` census is the certificate.

## Why this is the minimal generative core

The file itself contains the minimality evidence:

- `MinusOne.Confrontation` is the first structure where `Tok`, `Role`, `Polarity`, and `Glue` are jointly present.
- The four ablation theorems in §1.2,
  - `ablation_no_tok`,
  - `ablation_single_role`,
  - `ablation_no_polarity`,
  - `ablation_no_glue`,
  
  are machine-checked joint-minimality certificates: drop any one of the four ingredients and a required property fails.
- `LocusEq` is the only closure operator needed to turn `Glue` into loci; `locusEq_invariant` is the generic invariant theorem over it.
- `SubMinusOne.Read`/`Natural`/`premark_representation` is the only pre-token generative principle: it is the continuation-monad/Yoneda statement that a natural reading of a slot shape `S` is already a choice of slot in `S`.
- `Empty` vs `Unit` (`EmptyCarrier` vs `Mark`) is the base distinction from which `Tok`/`Role`/`Polarity` are built.

So the content calculus is not a philosophical import like “Lawvere theory” or “apartness calculus”; it is the dependency-minimal signature actually used by the file.

## Can it be discovered mechanically rather than imposed?

**Yes, up to definitional equivalence and a chosen cost model.**

A mechanical extraction can:

1. Parse the Lean environment and build the declaration dependency graph (which declaration’s type or value mentions which).
2. Find the source strongly connected components of that graph.
3. Separate:
   - inductive/structure declarations (generators),
   - `def`/`abbrev` declarations (conservative expansions),
   - theorems (derived).
4. Quotient by definitional aliases and read off the resulting signature: sorts, constructors, operations, and relations.

Lean’s environment API, `#check`, and `#print axioms` make this automatable. The file’s namespace/section architecture mirrors the dependency DAG, and the zero-axiom claim removes the main source of hidden generators. The `grand_synthesis_audit` described in the header is essentially a certificate that the extraction has no unaccounted axioms.

There is one honest caveat: “smallest” is not absolute without a cost model. One can always encode `Role` and `Polarity` into `Bool` or collapse them into a single sort; the file deliberately keeps them distinct because the ablation theorems require them as distinct generators. So mechanical extraction yields a **canonical dependency-minimal core relative to the file’s own signature**, not a unique semantic minimum. What is *not* imposed is the philosophical interpretation; what *is* chosen is the granularity of the expansion relation (definitional conservative extension).

In that precise sense, the smallest generative calculus is the **polarized port-gluing confrontation calculus with Yoneda/continuation reading**, and it is discoverable mechanically as the source SCC of the file’s declaration dependency graph.

---

## NEMOTRON SUPER VL 3.5

# Generative Normal Form of `MinusOneToTOE`

## Executive Summary

**Status: CONJECTURE (strongly supported by the supplied file)**

The file `MinusOneToTOE.lean` does **not** implement a linear tower `? → MinusOne → One → Aleph → ... → TOE`. The actual mathematical DAG is **branching with cross-dependencies**, and every major layer is generated by one recurrent admission cycle:

```
PRESENTATION → DEMAND → WITNESS → OBSTRUCTION → ADMISSION → RECONSTRUCTION
                                                   ↑                  ↓
                                                   └──── FORGET ─────────┘
```

The file's advertised "MinusOne" is best understood as **the first nontrivial obstruction**: the one-point `Mark` cannot support an asymmetric distinction (`mark_no_asymmetric_witness`, `mark_no_irrefl_witness`). Obstruction requires at least a confrontation (two ports, two roles, polarized verdicts, and gluing into shared loci).

The smallest defensible generative language is **not Lean**, not category theory, and not universal algebra. It is an **Obstruction-Driven Admission Calculus** with eight primitives, of which five are irreducible across the whole file and three are layer-specific.

---

## 1. The Discovered Generative Structure

### 1.1 The admission cycle (PROVED recurrent pattern)

The following six phases recur identically across every namespace boundary in the file:

| Phase | Mathematical meaning | File witness |
|-------|----------------------|--------------|
| **PRESENTATION** | Structure already available (carrier + reports) | `Read S`, `Confrontation`, `π : X → R` |
| **DEMAND** | A test that should factor through the report | `need : X → Q`, `q : X → Bool`, `Resolves need S` |
| **WITNESS** | A pair that defeats factorization | `(a, b)` with `π a = π b ∧ need a ≠ need b` |
| **OBSTRUCTION** | No mediating structure exists | `KernelO π need a b`, `¬ Factors π need` |
| **ADMISSION** (Lift) | Add structure to resolve the witness | `bitConfrontation`, `Diff`, `Ratio`, `Obligation` |
| **RECONSTRUCTION** (Forget) | Erase structure not needed by the demand | `Diff.normalize`, `Ratio.same`, `L^m ∘ F^n` |

**Key bridge theorem (PROVED in the file):** `One.bitConfrontation_obstruction_iff_kernelO`
```
PrimitiveProjectionObstruction (bitConfrontation π q) BitRep qp
   ↔ ∃ a b : X, KernelO π q a b
```
This establishes that the entire `MinusOne → One` boundary is exactly the observation that a **polarized confrontation with exclusive verdicts** is the same mathematical object as a **kernel obstruction** (equal report, unequal demand).

### 1.2 What the tower actually is

**Status: PROVED (by dependency analysis of the file)**

The advertised tower is **false as a linear sequence**. The actual DAG:

```
                        ? (SubMinusOne: Read / Empty vs Mark)
                              │
                              ▼
                    MinusOne (Confrontation: Tok, Role, Polarity, Glue)
                              │
                              ▼
                              One (KernelO: π, need)
                        ╱         │         ╲
                       ▼          ▼          ▼
                    Aleph     PrimDiff   (cross-link: singleWitnessPtd
                  (Capacity,   (d2 initial,   depends on MinusOne directly,
                   Erasure)    WLEM/DNE)      not via Aleph)
                       │          │
                       ▼          ▼
              Lift/Forget (free NF: L^m ∘ F^n)
                       │
                       ▼
              Arithmetic (Tally → Diff → Ratio)
                       │
                       ▼
              Cohomology (Z3 d0/d1, exactness ≠ support)
                       │
                       ▼
                    TOE (finite physical controls)
```

Cross-dependencies:
- `PrimitiveDifference.singleWitnessPtd` depends on `MinusOne.singleWitness` **directly**, bypassing `One` and `Aleph`.
- `LiftForgetAndCohomology.Diff` is defined independently of `PrimitiveDifference.d2`, though they are conceptually the same Grothendieck construction.
- `TOE` depends on `Diff` (for the `phase` loss class) but its core computations (`fits`, `chshCorr`, commutator, X/Z) are standalone finite arithmetic.

**Conclusion:** The namespace hierarchy is narrative, not mathematical. The real structure is a DAG with `MinusOne` and `One` as hubs.

---

## 2. Primitive Alphabet and Eliminability

**Status: ASSUMED (two incomparable minimal signatures identified)**

I investigated elimination of every proposed primitive. Two minimal signatures exist; neither eliminates the other.

### Signature Ω (confrontation layer)

```
{ Mark, Glue, Orient, Polarity, Demand, Witness, Lift, Forget }
```

### Signature Λ (arithmetic / cohomological layer)

```
{ Mark, Demand, Witness, Lift, Forget }
```

### Eliminability analysis

| Primitive | Eliminable? | Smallest countermodel if not | Status |
|-----------|-------------|------------------------------|--------|
| **Mark** | **No** | `EmptyCarrier`: `no_empty_reader` shows no natural reader exists; `empty_source_no_O_and_no_factors` shows no obstruction and no factoring on empty source | PROVED |
| **Demand** | **No** | `MissingImage E d` without `ProjectionObstruction`: `missing_image_without_projection_obstruction` shows a diagonal can be missing while no projection obstruction exists; demand is what makes obstruction observable | PROVED |
| **Witness** | **No** (constructively) | Classical logic can prove `¬∃d, d∘π=need` without exhibiting `(a,b)`; the file requires explicit pairs in every obstruction theorem | PROVED |
| **Lift** | **No** | `tally_subtraction_obstruction`: no `x : Tally` solves `x + 1 = 0` internally; the lift to `Diff` is externally required | PROVED |
| **Forget** | **No** | `Diff.normalize`: equality `Diff.same d e` is defined by forgetting the common `(min(pos,neg), min(pos,neg))` part; without forgetting, `(1,1)` and `(0,0)` are distinct though they represent the same integer | PROVED |
| **Glue** | **No** (Ω only); **Yes** (Λ) | `ablation_no_glue`: without gluing, `LocusEq p q ↔ p = q`, so no two distinct tokens can share a demanded port `q`; `PrimitiveProjectionObstruction` becomes impossible | PROVED for Ω |
| **Orient** | **No** (Ω only); **Yes** (Λ) | `ablation_single_role`: a one-role carrier (`Mark`) admits neither irreflexive separation (`¬∃a b, r a b`) nor asymmetry (`¬∃a b, r a b ∧ ¬ r b a`) | PROVED for Ω |
| **Polarity** | **No** (Ω only); **Yes** (Λ) | `ablation_no_polarity`: with a single trivial verdict `Unit`, every `g : A → Unit` is represented by `E a x = ()`; no Lawvere diagonal, no hit/miss split | PROVED for Ω |
| **Context** | **Yes** | Derived as the carrier/type on which `Demand` is defined | PROVED |
| **Composition** | **Yes** | Derived as sequential composition of `Lift` and `Forget` transitions | PROVED |
| **Residual** | **Yes** | Derived as the normal-form remainder: in `NF = (m,n)`, the residual when `m=0` is the "debt" `n` | PROVED |

### The two signatures are incomparable

**Status: PROVED**

- Ω cannot be reduced to Λ because the `MinusOne` layer uses `Glue`, `Orient`, and `Polarity` in an essential, non-derivable way (the three ablation theorems above).
- Λ cannot be reduced to Ω because Ω's primitives are not all needed for the arithmetic ladder; in particular `Glue`, `Orient`, `Polarity` play no role in `Tally → Diff → Ratio` or `Z3` cohomology.

**Therefore there is no unique least signature.** This satisfies the assignment's requirement to preserve multiple minimal signatures.

---

## 3. Formation and Transformation Rules (GenerativeIR)

**Status: CONJECTURE (formation rules); PROVED (normal form for free Lift/Forget)**

### Syntax

```
ι ::= mark                                  -- initial distinguished slot
P ::= ι                                    -- presentation
      | lift(P, w : Witness)              -- admit structure for witness w
      | forget(P, D : Demand)             -- erase structure preserving demand
      | glue(P, E : Equiv)                -- identify ports into loci (Ω only)

w ::= (a, b, reportEq : π a = π b, demandNeq : need a ≠ need b)
D ::= need : X → Y

NF ::= (m : Nat, n : Nat)                  -- Lift/Forget normal form
```

### Rules

**(Mark)** `⊢ mark : P` — admit the initial inhabited slot.

**(Lift)** If `w : Witness(P, D)` and `Obstruction(P, D) := ¬∃ d : π ⇒ need`, then `⊢ lift(P, w) : P'`.

**(Forget)** If erasing structure `S` from `P` preserves the truth of `D` on all witnesses, then `⊢ forget(P, D) : P''`.

**(Glue-Ω)** If `p, q` are ports whose endpoints should share a locus, admit `LocusEq p q` (reflexive-symmetric-transitive closure).

**(Normalize)** Repeated `lift ; forget` reduces to `NF = (m, n)` with equivalence:

$$
(m, n) \simeq (m', n') \iff m + n' = m' + n
$$

This is exactly the Grothendieck construction of integers from pairs of naturals. The file's `Diff.normalize_eq_iff` proves this equivalence constructively.

---

## 4. Normal-Form Candidates

### Candidate 1: Free Lift/Forget word normal form (PROVED)

**File:** `LiftForgetAndCohomology.lf_allModels`
```
norm u = norm v ↔ ∀ (Y : Type) (l f : Y → Y), (∀ x, f (l x) = x) → ∀ x, eval l f u x = eval l f v x
```

**Meaning:** Two words in `{Lift, Forget}` are behaviorally identical in *every* retraction model iff they have the same `(m, n)` count.

**Termination:** PROVED — `norm` is structural recursion on the word list.
**Confluence:** PROVED — `lf_allModels` gives a Church-Rosser-style completeness result.
**Uniqueness:** PROVED — `NF` is unique up to the `(m,n)` equivalence.

### Candidate 2: Canonical confrontation presentation (PROVED)

**File:** `MinusOne.confrontation_representation_unique`
Any two `ReducedPresentation`s of the same `PartialIncidence` are canonically isomorphic via `ConfrontationIso`.

**Limitation:** Requires `no_dup` (non-redundancy). Without it, `redundant_token_invisible` shows duplicated tokens are invisible to `HasHit`/`HasMiss`/`Coherent` but change token count. So uniqueness is **not** unconditional; it requires the admission contract of non-duplication.

### Candidate 3: Ratio normal form (PROVED)

**File:** `LiftForgetAndCohomology.Ratio.same`
```
p.num * q.den = q.num * p.den
```

**Meaning:** Cross-multiplication forgets the representative `(num, den)` and keeps only the equivalence class.

### Why no universal normal form exists (REFUTED)

**Status: REFUTED (universal); CONJECTURE (restricted)**

A single universal normal form cannot exist because:
1. Ω requires `Glue`/`Orient`/`Polarity`; Λ does not.
2. Confrontation presentations require `no_dup` for uniqueness; arithmetic presentations do not.
3. The `ir1_does_not_determine_ir2` theorem shows two maps (`d0N` and `d0Ntwice`) can have identical IR-1 factoring power for *all* demands while differing in image content. So demand alone does not determine normal form.

**Largest defensible restricted class (CONJECTURE):** The class of **demand-factoring presentations with bounded, finite witnesses and no coherence constraints** admits a normal form `L^m ; F^n`. This covers the arithmetic ladder and the free Lift/Forget algebra, but not the constrained `Coherent` confrontation layer.

---

## 5. Generative Reconstruction Table

**Status: PROVED (reconstruction arguments are derivations from the file's own theorems)**

| Original declaration | Structural assumptions | GenerativeIR expression | Admissions | Demands | Reconstruction argument | Preserved | Lost | Status |
|---|---|---|---|---|---|---|---|---|
| `premark_possible` | `Read S`, `Natural r` | `mark` + slot selection | `Mark` (from `Empty`) | Existence of a reader | `r X a = a (r S id)` — Yoneda forces a slot | Slot identity | Uniformity over `X` | PROVED |
| `primitive_obstruction_forces_distinct_loci` | `Coherent`, `ExclusiveHit/Miss` | `lift(P, w)` where `w = (a₁,a₂)` | `ExclusiveHit`, `ExclusiveMiss` | `Rep` collision at `q` | Exclusive verdicts + profile collision force `¬ LocusEq a₁ a₂` | Locus distinctness | Token identity | PROVED |
| `bitConfrontation_obstruction_iff_kernelO` | `Tok = X × Bool`, `BitGlue` | `lift(MinusOne, w) ≅ KernelO(π, q)` | `bitConfrontation` encoding | `π a = π b ∧ q a ≠ q b` | Exact biconditional, zero axioms | Obstruction ↔ kernel | Syntactic presentation | PROVED |
| `counting_obstruction_at_stage` | `glyphCount = n`, domain `Fin (n+1)` | `lift(Stage, collision)` | `addStructure` (more glyphs) | `HasCapacity` (injective code) | `fin_pigeonhole` forces `i ≠ j`, `f i = f j` → `KernelO` | Collision witness | Decoder existence | PROVED |
| `d2_initial` | `singleWitness` (one hit token) | `lift(Mark, singleWitnessPtd) = d2` | Pointed relation `(Bool, D2, false, true)` | Initiality in `PtdRel` | Single token's adm/dem ports induce `false → true` | Orientation | Role-label detail | PROVED |
| `cotrans_schema_iff_wlem` | Universal `DiffObs` | `Cotrans(obsApart) ⇔ WLEM` | None (logical price) | Universal apartness | `viewObs` on `Idx3` encodes `P`, `¬P`, `True` | Logical strength of apartness | Constructive validity of `Cotrans` without `WLEM` | PROVED |
| `diff_division_obstruction` | `Diff = (pos, neg)` | `lift(Tally, +1=0) = Diff`; obstruction `2x=1` remains | Signed counts | Solve `x+1=0` | `add ⟨0,1⟩ one = zero` removes tally obstruction; `twiceN x = one` impossible by parity | Subtraction | Division by 2 | PROVED |
| `ratio_division_obstruction_removed` | `Ratio = (num : Int, den : ℕ⁺)` | `lift(Diff, 2x=1) = Ratio` | Cross-multiplication equality | Solve `2 * (1/2) = 1` | `scaleInt 2 half = ofInt 1` by `rfl` | Halving | Integer denominators only | PROVED |
| `equal_support_separates_exact_and_nonexact` | `Z3`, `d0`, `d1` | `forget(support) ≠ forget(exactness)` | Coboundary structure `d0` | Detect nonexactness | `omegaExact=(1,2,0)` and `omegaNonExact=(1,1,0)` have identical nonzero support `{i0,i1}`; only the first is exact | Incidence support is insufficient | Exactness requires cycle condition | PROVED |
| `ir1_does_not_determine_ir2` | `CycleC0 → CycleC1` | `lift(d0N) ≈ lift(d0Ntwice)` but images differ | `d0Ntwice = twice ∘ d0N` | Universal demand factoring | Both factor every demand identically (`halfN ∘ twiceN = normalize`), but `d0Ntwice` misses `cycleWitnessG` in its image | Factorization power | Surjectivity / image content | PROVED |
| `relativistic_path_reunion` | `Int` arithmetic | `lift(path reunion)` | Proper-time distinction | `fits 10 6` fails | Paths `(5,0)+(5,0)` (proper time 10) and `(5,4)+(5,-4)` (proper time 6) reunite spatially; no shared clock interval | Spatial reunion | Temporal identity | PROVED |
| `certificate_gap` | `Decision.certified`, `Decision.permitted` | `forget(authority) ≠ remember(certification)` | `Obligation` bridge (no default) | `certified ↛ permitted` | `⟨true,false⟩` and `⟨true,true⟩` have same certified bit, different permitted bit | Verification ≠ authorization | Certificate implies permission | PROVED |

### Where new mathematics enters

**Status: IDENTIFIED**

1. **`Empty → Mark`**: New mathematics enters as **inhabitedness**. The empty type has no reader; `Mark` is the first admission.
2. **`Mark → Oriented confrontation`**: New mathematics enters as **directionality** (adm ≠ dem) and **polarity** (hit ≠ miss). Without these, no `Lawvere` diagonal and no `Exclusive` verdict.
3. **`Confrontation → Recovered loci`**: New mathematics enters as **gluing** (`LocusEq` closure). Ports are distinct; loci are identified.
4. **`Recovered loci → Projection obstruction`**: New mathematics enters as **demand** (`need`). Without demand, loci are just identified ports; with demand, two loci can collide on report but diverge on need.
5. **`Projection obstruction → Refinement`**: New mathematics enters as **lift** (`bitConfrontation`, `Diff`, `Ratio`). The obstruction is resolved by adding structure.
6. **`Refinement → Stable observational structure`**: New mathematics enters as **forget / normalize** (`Diff.normalize`, `Ratio.same`, `L^m ∘ F^n`). Structure not needed by demand is erased.
7. **`Tally → Signed difference`**: New mathematics enters as **negative counts** (the `neg` field of `Diff`).
8. **`Signed difference → Ratio`**: New mathematics enters as **cross-multiplication equivalence**, not just additive cancellation.
9. **`Incidence → Additive exactness`**: New mathematics enters as the **cycle condition** `d1 ∘ d0 = 0` plus exactness (`ω = d0 f`), which is strictly stronger than nonzero support.
10. **`Local adequacy → Global obstruction`**: New mathematics enters as `patchGlobalI = 6` vs `patchLocalTally = 0` — local green does not imply global red; a global invariant emerges.
11. **`Finite algebraic control → Physical representation`**: New mathematics enters as **typed `Obligation`** with no default instance, and the **firewall** `certified ≠ permitted`.

---

## 6. Two-Rule Hypothesis: LIFT and FORGET

**Status: MIXED (PROVED for arithmetic; OPEN for constrained confrontation; REFUTED as universal)**

### 1. Every structural admission as Lift? → PROVED

Every significant structural admission in the file is an admission of structure required to resolve a witnessed obstruction:
- `Mark` from `Empty` (reader obstruction)
- `Confrontation` structure (roles, polarity, glue) from `?`
- `bitConfrontation` encoding (kernel obstruction)
- `Diff` from `Tally` (subtraction obstruction)
- `Ratio` from `Diff` (division obstruction)
- `Obligation` in TOE (representation obligation)

### 2. Every normalization as Forget? → PROVED

- `Diff.normalize` forgets the common `(min,min)` part.
- `Ratio.same` forgets representatives, keeping cross-multiplied equality.
- `L^m ∘ F^n` forgets cancelled `Lift/Forget` pairs.
- `erasure_completion` forgets rules while preserving safety (`Safe (Cl F A) N`).

### 3. Additional irreducible rules? → CONJECTURE

**Coherence** (verdict constraint: glued adm + glued dem → same verdict) may be irreducible as a pure `Lift`. It is a **constraint** on admissions, not merely structure added. Encoding it as `Lift` of a proof obligation is possible but unnatural. Status: OPEN.

### 4. Joint normal form? → PROVED (free) / OPEN (constrained)

Free Lift/Forget: `lf_allModels` proves `L^m ∘ F^n` is a complete joint normal form.
Constrained confrontation (with `Coherent`): no joint normal form theorem exists in the file. Status: OPEN.

### 5. Stable fixed point under fixed demands? → PROVED

`Diff.normalize_idem`: normalizing twice equals normalizing once. The arithmetic ladder reaches a stable presentation.

### 6. Different admission paths → equivalent or inequivalent? → PROVED inequivalent

`incoherent_self_clash_spoofs_raw_collision`: an incoherent system (one clashing locus) spoofs a coherent obstruction. `Coherent` vs non-`Coherent` presentations are inequivalent.

### 7. Path dependence as new obstruction? → CONJECTURE

`ir1_does_not_determine_ir2` shows `d0N` and `d0Ntwice` have identical factoring power but different images. Different admission paths (single lift vs double lift) produce inequivalent mathematics even under identical demands. Status: CONJECTURE that this is a new, irreducible obstruction class.

---

## 7. Smallest Decisive Countermodels

**Status: All PROVED in the supplied file**

1. **Empty carrier** (`SubMinusOne.no_empty_reader`): `Read Empty` has no natural element. Minimal model where no reading exists.
2. **Single-role carrier** (`SubMinusOne.mark_no_asymmetric_witness`): On `Unit`, no relation is both irreflexive and inhabited; no asymmetry possible. Minimal model where orientation fails.
3. **Single verdict** (`SubMinusOne.ablation_no_polarity`): On `Unit`-valued `E`, every `g : A → Unit` is represented. Minimal model where Lawvere diagonalization fails.
4. **Unlinked confrontation** (`MinusOne.ablation_no_glue`): `LocusEq p q ↔ p = q`; no `PrimitiveProjectionObstruction` can exist. Minimal model where gluing is absent.
5. **Clashing spoof** (`MinusOne.incoherent_self_clash_spoofs_raw_collision`): `false = hit`, `true = miss`, glued at both ports; a single locus spoofs raw collision without `ExclusiveHit`/`ExclusiveMiss`. Minimal model where coherence is essential.
6. **Equal support, different exactness** (`LiftForgetAndCohomology.equal_support_separates_exact_and_nonexact`): `omegaExact=(1,2,0)` and `omegaNonExact=(1,1,0)` over `Z3` have identical nonzero support `{i0, i1}`; only the first is exact. Minimal model where support ≠ exactness.
7. **Unary term cannot pair** (`LiftForgetAndCohomology.lf_noPair`): No unary `Lift/Forget` term can injectively encode two arguments. Minimal model where unary operations are insufficient for pairing.
8. **No hom `s2 → d2`** (`PrimitiveDifference.s2_no_hom_to_d2`): The symmetric 2-point relation cannot map to the oriented initial relation. Minimal model where symmetry blocks initiality.
9. **Ends vs Nat-indexed** (`TOE.ends_not_nat_indexed`): A two-end floor blocks any injection `Nat → X`. Minimal model where continuum/Hilbert-space leaps are prevented.
10. **Certificate ≠ Permission** (`TOE.certificate_gap`): `⟨true,false⟩` and `⟨true,true⟩` share the certified bit but differ on permitted. Minimal model of the authority firewall.

---

## 8. Remaining Irreducible Admissions

**Status: IDENTIFIED**

| Admission | Layer | Why irreducible | Status |
|-----------|-------|-----------------|--------|
| **Mark** | `?` | Empty has no reader; `mark_unique` gives exactly one point up to equality | PROVED |
| **Coherence constraint** | `MinusOne` | `incoherent_self_clash_spoofs_raw_collision` shows obstruction is spoofed without it; not derivable from Lift alone | OPEN (likely irreducible as pure Lift) |
| **Non-duplication (`no_dup`)** | `MinusOne` | `redundant_token_invisible` shows duplicates are behaviorally invisible but change cardinality | PROVED (required for uniqueness) |
| **Physical `Target` / `Obligation`** | `TOE` | No default instance; `certificate_gap` and `open_fiber_supplies_no_authority` block derivation of authority | ASSUMED (independent) |
| **Decision `certified ≠ permitted`** | `TOE` | `O_blocks_factors` on `Decision`; verification bit does not determine authority bit | ASSUMED (firewall) |

---

## 9. Implications for Aleph IR and the Omega Engine

**Status: CONJECTURE**

The file suggests that **Aleph IR** should not be organized as a namespace tower but as an **admission graph**:

- **Nodes:** Presentations `P`
- **Edges:** `Lift[w]` and `Forget[D]` transitions labeled by witnesses and demands
- **Obstruction detector:** A procedure that, given `(π, need)`, searches for `(a, b)` with `π a = π b ∧ need a ≠ need b`
- **Normalizer:** `Forget` to canonical `(m, n)` form
- **Firewall:** `certified ≠ permitted` — a verified computation does not mint an authorization

The **Omega Engine** should implement:
1. **Witness search** (find obstructions)
2. **Admission scheduling** (decide what to lift based on demand)
3. **Normalization** (forget to normal form)
4. **Admission-contract checking** (verify `no_dup`, `Coherent`, etc.)

The two-rule hypothesis (`LIFT` / `FORGET`) is **sufficient for the arithmetic and free-algebra layers**, but **insufficient for the constrained confrontation layer** without an additional constraint mechanism. This is the precise boundary where Aleph IR needs more than two rules.

---

## 10. Boundary Between Derived Mathematics and Physical Assumptions

**Status: PROVED (mathematics); ASSUMED (physics)**

### Derived mathematics (all zero-axiom constructive, PROVED in the file)

Everything through `grand_synthesis_audit` is derived from `Init` only:
- Yoneda/reader representation
- Confrontation representation and uniqueness
- Kernel obstruction ↔ confrontation obstruction
- Constructive finite pigeonhole
- Pointed initiality of `d2`
- Apartness prices (`WLEM` / `DNE`)
- Free Lift/Forget normal form
- `Tally → Diff → Ratio` arithmetic ladder
- Z3 cohomology, exactness ≠ support
- `IR-1 ≠ IR-2`
- LGGR 3-patch local/global
- Coupled soundness

### Physical assumptions (NOT derived; Status: ASSUMED or C)

| Construct | File status | Physical interpretation |
|-----------|-------------|------------------------|
| `fits`, relativistic paths | Finite `Int` computation | **C** — independent assumption (no spacetime derived) |
| `chshCorr`, score 70 > 50 | Explicit table | **C** — no quantum theory derived |
| Commutator `(-80, 0)` | Finite `Int × Int` operation | **C** — no noncommutative geometry derived |
| X/Z gates `XZ = -ZX` | Explicit functions on `V2` | **C** — no Hilbert space derived |
| `Loss` classes | Explicit obstructions per class | **C** — no error-correction theory derived |
| `Ends` (2 points) vs `NatIndexed` | Combinatorial barrier | **B** — blocks Hilbert leap but doesn't replace it |
| `Obligation` / `Decision` | Data-bearing, no default | **C** — certificate ≠ authority is an assumption, not a theorem |

**Three possibilities classification:**
- **A (forced by earlier demands):** None of the Section 6 physical constructs are forced. `ends_blocks_hilbert_hosts` proves the opposite: the two-end floor *blocks* rather than *forces* Hilbert-space models.
- **B (one admissible realization):** `Obligation` could be interpreted many ways; no default is given.
- **C (independent physical assumption):** All TOE targets (`gr`, `qm`, `gravityDynamics`, `continuum`, `cosmology`, `consciousness`) require independent `Obligation` bridges. None are derived.

**The firewall is absolute:** `certificate_gap` proves that a certified verification bit does not determine a permitted authority bit. `open_fiber_supplies_no_authority` proves that no universal `OpenFiber → Authority` implication exists. Physical reality is not laundere­d through verification.

---

## 11. Three-Round Internal Audit Summary

### Round 1 — Discovery

Strongest candidate: the **Obstruction-Driven Admission Calculus** with the six-phase cycle. Compressed the file's 2,568 lines into:
- 8 primitives (two incomparable minimal signatures)
- 5 formation/transformation rules
- 1 normal form `(m, n)` with Grothendieck equivalence
- 1 recurrence pattern spanning all namespaces

### Round 2 — Destruction

Attacks and results:
- **Hidden primitives:** `Coherence` is a constraint, not pure Lift → OPEN
- **Circular definitions:** None found; all definitions are well-founded
- **False universality:** Universal normal form REFUTED (two incompatible signatures; `ir1_does_not_determine_ir2`)
- **Unjustified equivalences:** `diff_division_obstruction` shows `Diff` does not solve `2x=1`; `Ratio` is a genuine additional lift, not a notational variant
- **Missing reconstruction maps:** `ConfrontationIso` provides constructive maps both ways
- **Syntax vs semantics:** `Read S` is syntax (Church encoding); `atSlot` is the semantic slot; `premark_representation` bridges them
- **Models vs physical laws:** `ends_blocks_hilbert_hosts` and `certificate_gap` explicitly block physical derivation

### Round 3 — Reconstruction

Surviving core:
- The six-phase admission cycle (PROVED recurrent)
- `Mark` as primitive (PROVED irreducible)
- `Lift` / `Forget` as sufficient for arithmetic, insufficient for constrained confrontation (OPEN)
- No universal normal form (REFUTED); restricted normal form for demand-factoring presentations (CONJECTURE)
- Physical boundary at `Obligation` / `Decision` (ASSUMED)

Reduced form: **GenerativeIR** with signature `{Mark, Demand, Witness, Lift, Forget}` plus layer-specific extensions `{Glue, Orient, Polarity}` for confrontation.

---

## Final Status Summary

| Claim | Status |
|-------|--------|
| The file implements a linear tower | REFUTED |
| A single recurrent admission cycle generates all layers | PROVED |
| `Mark` is irreducible | PROVED |
| `Lift`/`Forget` suffice for all arithmetic constructions | PROVED |
| `Lift`/`Forget` suffice for constrained confrontation | OPEN |
| Universal normal form exists | REFUTED |
| Restricted normal form for demand-factoring presentations | CONJECTURE |
| `Glue`/`Orient`/`Polarity` are irreducible for Ω | PROVED |
| `Glue`/`Orient`/`Polarity` are eliminable for Λ | PROVED |
| Physical reality is derived from the mathematics | REFUTED |
| `certified ≠ permitted` firewall holds | PROVED |

**The mathematics admits a substantially smaller generative normal form: an Obstruction-Driven Admission Calculus with five cross-layer primitives (`Mark`, `Demand`, `Witness`, `Lift`, `Forget`) plus three layer-specific primitives (`Glue`, `Orient`, `Polarity`) for confrontation. No unique least signature exists. No universal normal form exists. Physical assumptions enter only at the `Obligation`/`Decision` firewall and are not derived.**

---

## INTELLECT-4

# The Normal Form of the Mathematics Itself

**Research document — adversarial generative analysis of `MinusOneToTOE.lean` (≈2,568 lines, `Init`-only, claimed zero axioms)**

**Evidence status.** The file's compilation claims (zero `axiom`, zero `propext`, zero `funext`, zero `Classical.choice`, zero `Quot.sound`, full `#print axioms` census) are **ASSUMED**, not independently verified; per the assignment I have not compiled anything. Every theorem below marked PROVED is a static reading of a proof in the supplied file; every "countermodel" cited is a construction *in the file* or a minimal finite variant of one, exhibited at the object level. Nothing below claims machine-checked novelty; new theorems are marked CONJECTURE where not read off the file.

---

## 0. Method note: five compressions, performed separately

| Compression | Verdict |
|---|---|
| 1. Syntactic | **PROVED (partial)**: duplicated proof blocks exist verbatim (`iso_preserves_hasHit` / `iso_preserves_hasMiss` differ only by `hit`/`miss`; the four `bit_has{Hit,Miss}_{rep,dem}` lemmas are one lemma under polarity and bit parameters; `LocusEq.symm` induction mirrors `locusEq_invariant`). But syntactic compression saturates fast; it is **not** the mathematical content. |
| 2. Structural | **PROVED (as DAG, §1)**: the advertised tower is a branching DAG with a shared spine, not a tower. |
| 3. Semantic | **PROVED (partial)**: `singleWitnessPtd_initial` and `d2_initial` are two presentations of one initial object (bridge `Role ↔ Bool`); `Unlinked`-gluing semantics collapse to port equality (`unlinked_locusEq_iff`); canonical gluing collapses to endpoint equality (`canonical_locusEq_iff`). |
| 4. Generative | **PROVED (the central result, §2–§4)**: a single schema DWAR generates the admissions; two rules (Lift/Forget) plus seed inscriptions generate the architecture, **with three irreducible exceptions** (§6). |
| 5. Admission | **PROVED (the decisive compression)**: §5. All apparently independent admissions arise from **one obstruction mechanism** — the witnessed failure of a demand, in exactly two dual forms. |

---

## 1. The actual mathematical DAG (namespace hierarchy discarded)

The advertised spine `? → MinusOne → One → Aleph → PrimDiff → Lift/Forget → Cohomology/LGGR → TOE` is **not** a tower. Discarding namespaces and following only definitional/theorem-internal dependencies:

```text
Init (host metalanguage: Type, Prop, Eq, inductive, fun)
│
├── SubMinusOne (Yoneda reading; Empty vs Mark)          [seed layer]
│        └─ feeds MinusOne ablations (ablation_no_tok uses SubMinusOne.no_empty_reader)
│
├── MinusOne (Confrontation: Roles, Polarity, Port, Glue, LocusEq)
│        ├─ feeds One (bitConfrontation over Port; bridge iff KernelO)
│        ├─ feeds PrimitiveDifference (singleWitnessPtd over singleWitness)
│        └─ feeds LiftForgetAndCohomology (HasHit/HasMiss used in noPair? via singleWitness)
│
├── One (KernelO / Factors / FiberConstant / Joint)      [SPINE]
│        ├─ feeds Aleph (counting_obstruction uses KernelO, Factors)
│        ├─ feeds LiftForgetAndCohomology (Factors in ir1_does_not_determine_ir2)
│        └─ feeds TOE (Factors in certificate_gap, Loss audit)
│
├── Aleph (Rules polarity removeObstruction/addStructure) [schema-fan]
│        └─ PrimitiveDifference (independent apartness prices; only MinusOne-linked)
│
├── LiftForgetAndCohomology (words; Diff/Ratio ladder; Z3; LGGR)  [schema-fan, self-contained arithmetic core]
│        └─ feeds TOE (Diff via Loss.phase; Defect arithmetic)
│
└── TOE (physics fences; fan-in to grand_synthesis_audit)  [aggregate, not a summit]
```

**Findings.**

- **PROVED**: `One.KernelO/Factors` is the spine: `Aleph.counting_obstruction_at_stage`, `One.scope_not_decodable`, `TOE.certificate_gap`, all five `Loss` classes except `phase`/`erasedRecord`, `productLoss`, `self_receipt_blocks_authorization` are **instances of the same obstruction lemma `O_blocks_factors`** applied to exhibited witnesses.
- **PROVED**: several branches are mutually independent constructions (Z3 cohomology toy vs. LGGR patches vs. apartness prices share only the Diff/host arithmetic; TOE firewall theorems share only `Factors`). Do **not** manufacture dependencies: e.g. `TOE.ends_blocks_hilbert_hosts` depends on cardinality only, not on confrontation theory.
- **PROVED**: the fan-in `grand_synthesis_audit` is a conjunction, not a derivation; it proves nothing new (it re-lists). The tower's narrative ordering (repair rounds F01/F02/F03) is **narrative**, not dependency: F01's `clashingSystem` countermodel is independent of F02's ablations.

**What structure was available / demand / failed / witness / admission / expressible / forgotten / impossible** — this ledger is answered uniformly in §2; the per-namespace ledger is the reconstruction table in §7.

---

## 2. The discovered generative structure: the DWAR schema

Every namespace instantiates, with local dress, the following pattern — candidate confirmed, **with three limit theorems marking where it breaks** (§6):

```text
PRESENTATION    (structure S; report π : X → R; demand q : X → Q; contract C on S)
DEMAND          Factors π q | FiberConstant π q | representability | merge | uniqueness | safety
WITNESS         KernelO pair (a b : π a = π b ∧ q a ≠ q b)   [projection side]
             or missing image (g not covered by rows / not in image)  [image side]
OBSTRUCTION     O_blocks_factors: witness ⇒ ¬Factors        [PROVED, file]
ADMISSION       LIFT: admit structure whose contract excludes the witness class
             or extends the image / refines the fiber
RECONSTRUCTION  canonical form + uniqueness up to iso under reduction (no_dup)
FORGET          eliminate structure preserving declared demand; residual inverse may survive
```

The **obstruction mechanism** (admission compression, §0.5) is single: **a demand fails iff there is a witness of equal report with unequal demand, or a demanded value missing from the image.** Every admission in the file is a lift responding to one of these two witness forms:

| Admission | Witness it excludes / demand it covers | File's price (ablation/countermodel) |
|---|---|---|
| `Mark` (Unit) over `Empty` | reading demand: `no_empty_reader` (slot-selection image empty) | `mark_ne_empty`, `mark_unique` |
| `Role` adm/dem over single role | asymmetry/irreflexive cut inexpressible on subsingleton: `mark_no_irrefl_witness`, `mark_no_asymmetric_witness` | `ablation_single_role` |
| `Polarity` hit/miss + `flip` free | split demand + Lawvere diagonal flip: no fixed-point-free `t` on `Unit` (`ablation_no_polarity`) | `Polarity.flip_fpf` |
| `Tok` carrier | witness formation: empty carrier no confrontation | `ablation_no_tok` |
| `Glue` + priced closure `LocusEq` | locus sharing: unlinked kills every `PrimitiveProjectionObstruction` | `ablation_no_glue` |
| `ExclusiveHit/Miss`, `Coherent` (K1) | spoof clash: single clashing locus `⟨false,.adm⟩⟨false,.dem⟩` spoofs collision+split | `clashingSystem`, `incoherent_self_clash_spoofs_raw_collision` (F01) |
| `Joint π q` (product report) | equal-report-unequal-demand universally: `joint_adequate`, minimal by `joint_least` | — (the universal resolver; price = product admission) |
| glyph capacity `n → n+1` | collision witness from pigeonhole: `counting_obstruction_at_stage` | `fin_pigeonhole` forces lift |
| multiplicative split (product readout) | additive merge witness `x=(1,0,0)`, `y=(0,1,1)`: `productLoss` | `O_blocks_factors` |
| `Ratio` fraction admission | division missing image `2x=1` unsolvable in `Diff` (`diff_division_obstruction`) | `ratio_division_obstruction_removed` |
| coupling (shared fiber coboundary) | global red despite local green: `lggr_three_patch_all_green_global_red` | `coupled_two_edge_nontrivial_kernels_sound` |
| data-bearing `Obligation` fence | authority laundering from certificates | `certificate_gap`, `open_fiber_supplies_no_authority` |

**PROVED (joint minimality as schema price)**: the four seed admissions `Tok, Role, Polarity, Glue` are jointly minimal — dropping any one kills a capability (`ablation_no_tok`, `ablation_single_role`, `ablation_no_polarity`, `ablation_no_glue`). This is F02 resolved generically: **admission contracts are priced by ablation countermodels; a lift is defensible iff its ablation kills exactly the witness class it claims to exclude.**

---

## 3. `GenerativeIR` — primitive alphabet and admission contracts

Provisional intermediate representation. Object language primitives (each with elimination attempt; failures recorded):

| Primitive | Role in file | Elimination attempt | Smallest countermodel | Status |
|---|---|---|---|---|
| MARK (subsingleton inhabitant vs. empty carrier) | `Mark`/`EmptyCarrier` | drop; use bare `True` | `mark_no_two_cases`: no two-case carrier; `empty_no_witness`: no witnesses | **irreducible** |
| SLOT/READ (Yoneda reader) | `Read S`, `Natural` | replace by element `S` directly | `no_anonymous_choice`: swap-invariance impossible without fixed slot; housing-free reading needed before tokens | **irreducible** (Yoneda is the correspondence: natural readers ≅ slots; `premark_representation` is the Yoneda reconstruction map) |
| DUAL ROLES (adm/dem, static, oriented) | `Role` | single role + order | order presupposes before/after (file forbids); `ablation_single_role` kills asymmetry | **irreducible pair** |
| DUAL POLARITY + fixed-point-free involution `flip` | `Polarity`, `flip_fpf` | single verdict | `ablation_no_polarity`: no split, no Lawvere diagonal | **irreducible binary + free flip** |
| TOKEN carrier | `Tok` | identify tokens with loci | `ablation_no_tok`; `redundant_token_invisible` (token count observationally invisible) | **irreducible for witness formation; forgettable for content** (F03 rehousing) |
| GLUE + priced closure (refl/fwd/bwd/trans) | `Glue`, `LocusEq` | use `Glue` itself without closure | `locusEq_invariant` fails without trans closure; wiring path must be forgettable preserving invariants | **closure irreducible; path forgettable** |
| VERDICT coherence contract K1 | `Coherent` | drop | `clashingSystem` spoofs | **irreducible** (F01) |
| WITNESS pair (equal report, unequal demand) | `KernelO` | drop | `O_blocks_factors` is the spine lemma; without witnesses no obstruction, hence no admissions | **irreducible** |
| JOINT product admission | `Joint` | none needed | `joint_least` minimality | **irreducible universal resolver** |
| BIT bridge encoding | `bitConfrontation` | none | `bitConfrontation_obstruction_iff_kernelO` exact biconditional | **translation device** |
| SELF-PAIRING diagonal + flip | `SelfPairing`, `diagSpec` | none | `confrontation_lawvere_missing_image` | **limit marker** |
| FUTURE equivalence | `Future` (Myhill–Nerode) | quotient type | `mergeFeasible`; no `Quot.sound` allowed — equivalence as Prop | **irreducible without quotient** |
| REFUSAL (`none` absorbing) | `partialStep` | omit refusal | `refusal_blocks_merge` kills merging | **irreducible** |
| CAPACITY counting | glyphs/`Fin` | — | host-metalanguage arithmetic, **explicit status: metalanguage** | keep fenced |
| RESIDUAL inverse | `halfN` | drop | `diff_twiceN_inj` needs inverse on normal forms for reconstruction | **irreducible for reconstruction** |
| CONTEXT/channel coupling | `CoupledSection`, `seqOp`/`ctxOp` | single channel | `toe_controls`: ablation kills commutator; noncommutativity needs ≥2 coupled channels | **irreducible pair** |

**Formation rules** (object language): seeds `MARK`, `SLOT`, `ROLE₂`, `POL₂ + flip`, `TOKEN`, `GLUE+closure`, `VERDICT` form a `Confrontation`; reports/probes and demands are maps out of ports/loci; contracts are the four epistemic tiers (`Unlinked`, `RolePreserving`, `IrreflHit`, `Coherent`) plus exclusivity.

**Transformation rules**: LIFT (admit structure per §2 ledger) and FORGET (eliminate structure preserving declared demand, with residual inverse retained only when reconstruction demands it). Two additional rule types are **not** reducible to Lift/Forget (§6): schema-price admissions (universality costs a logical principle) and pairing/context admissions (`lf_noPair`, channel coupling).

---

## 4. The recurrent operation: one operation or several? (§4 of assignment)

Investigation of the 22 listed operations. Verdict per operation, with translation into DWAR and its limit:

1. **Natural reading / slot selection** = SLOT seed; translation: reader ↦ slot via Yoneda; preservation: `premark_possible`; limit: no invariant reader without fixed slot (`no_anonymous_choice`).
2. **Polarized confrontation** = seed assembly; the four ablations are its admission contracts.
3. **Port gluing / locus recovery** = GLUE + closure; recovery = `LocusEq` endpoint invariant (`locusEq_invariant`); preservation: `LocusEq.symm`, congr lemmas; limit: wiring path forgotten, invariants survive — **Forget instance**.
4. **Exclusive hit / exclusive miss** = verdict-contract admission excluding clash witnesses; preservation `coherent_hit_is_exclusive`; limit countermodel `clashingSystem` (REFUTED: without contract, spoof).
5. **Projection obstruction** = DWAR projection side verbatim; `ProfileCollision` = equal report w.r.t. probe family; preservation: `primitive_obstruction_forces_distinct_loci` (obstruction forces separation — the recurrent **separation corollary**: every kernel witness forces its two loci apart).
6. **Fiber refinement** = JOINT admission; `joint_adequate`/`joint_least` = adequacy + initiality of the joint among refinements.
7. **Missing image** = DWAR image side; dual to 5; independence both directions PROVED by `missing_image_without_projection_obstruction` and `projection_obstruction_without_missing_image` (four countermodels) — **the two sides are irreducibly different operations**; the bridge `bridge_decidable_rep_iff` reconciles them only under a decidability-style spec (`repBool`), and `constant_report_induces_projection_obstruction` shows trivial report space collapses image-side into projection-side. REFUTED: any unification without explicit bridge spec.
8. **Lawvere diagonalization** = self-pairing + flip; positive form `magmoidal_lawvere_fixed_point` (weak row surjectivity admission ⇒ fixed point: reconstruction); negative form `confrontation_lawvere_missing_image` (flipped diagonal unrepresentable even under `Coherent` + self-pairing: **persistent obstruction — limit theorem L1**).
9. **Capacity obstruction** = pigeonhole witness forcing lift; `counting_obstruction_at_stage` blocks decoders at n glyphs for n+1 demands.
10. **Future observational equivalence** = Myhill–Nerode; `mergeFeasible`: merge demand feasible ↔ stable equivalence admitted; `Future` itself is the largest witness (`future_largest`).
11. **Pointed initiality** = unique reconstruction map; `d2_initial`, `singleWitnessPtd_initial` (two presentations, one object — semantic compression); `s2_no_hom_to_d2`: symmetry witness blocks hom to oriented object — **orientation admission priced by symmetry countermodel**.
12. **Apartness** = schema-price family; cotransitivity universal ↔ `WLEM`, stability ↔ `DNE`, located → `WLEM` (**exact prices, PROVED**); countermodels `selfdiff_consistent` (W ⇏ A), `cotrans_auto_on_two`, `triEdge_not_cotrans`.
13. **Lift and Forget** = the two rules; word NF under retraction (`lf_sound`, `lf_allModels`); **duality theorem `lf_loss`**: Lift missing image ⇔ Forget kernel collision under retraction — the two operations' failure modes are dual; `lf_noPair`: unary Lift/Forget cannot pair (countermodel `unary_term_drops_one_arg`) — **pairing is an irreducible additional rule**.
14. **Signed-difference normalization** = Forget preserving `Diff.same` demand: `Diff.normalize_eq_iff` ↔ cross-equality; residual `halfN` inverts `twiceN` on normal forms (`Diff.halfN_twiceN_of_norm`) — reconstruction.
15. **Arithmetic extension** = ladder: obstruction witnessed (`tally_subtraction_obstruction`; `diff_division_obstruction`) → lift (`Diff`, `Ratio`) → obstruction removed (`Diff.subtraction_obstruction_removed`, `ratio_division_obstruction_removed`) → next rung obstruction OPEN. **Correspondence (established math)**: `Diff` with `same`/`norm` is exactly ℤ as Grothendieck cancellation pairs; `Ratio` cross-multiplication is ℚ as field of fractions. What remains unresolved: whether the ladder's rung-obstructions (√2, division by 3, …) are generated by the same DWAR demand scheme — CONJECTURE.
16. **Boundary / coboundary** = `d0Z3`/`d1Z3`; `c3_d1_d0_zero`, `exact_implies_closedZ3` (exact ⇒ closed: coboundary image ⊆ boundary kernel).
17. **Exactness / nonexactness** = `IsExactZ3`; equal-support falsifier `equal_support_separates_exact_and_nonexact`: support (incidence) forget loses exactness — **Forget loses distinction; countermodel (1,2,0) vs (1,1,0) same support, different exactness**.
18. **Local green / global red** = `patchLocalTally α = 0` ∀α but `patchGlobalI = 6`: local adequacy ⇒ global obstruction; coupled admission (`CoupledSection`) reverses under all-green (`coupled_two_edge_nontrivial_kernels_sound`: J₁=J₂=0 ⇒ I=0 ∧ atX=0) while per-edge nontrivial kernels persist — **coupling is the lift that reconciles local adequacy with global vanish; without it global red persists (countermodel: separate patches)**.
19. **Noncommuting operations** = two-channel coupling; `toe_controls` ablations: elapsed=0 or excess=0 kills commutator, oddLoop=false flips sign — noncommutativity priced by channel pair + sign channel; **irreducible three-channel admission**.
20. **Representation obstruction** = `certificate_gap`: certified equal / permitted unequal ⇒ no decoder certified→permitted; `open_fiber_supplies_no_authority`: trivial countermodel `True False` refutes fiber⇒authority — firewall is DWAR projection-side with physical fence.

**Answer to §4**: the operations are **not** one operation. They are **two dual witness forms** (kernel pair; missing image) under **one schema DWAR**, plus **three irreducible rule types** (§6: pairing, schema-prices, sign/phase channel). A unification claiming more is REFUTED by the four independence countermodels of §4.7 and `lf_noPair`.

---

## 5. The two-rule hypothesis: Lift / Forget (assignment §6, seven questions)

1. **Every structural admission as Lift?** PROVED for the §2 ledger (each admission = structure resolving witnessed obstruction; ablations price it). Exceptions: schema-price admissions (universal cotransitivity costs WLEM) are equivalences, not structure lifts — classified separately.
2. **Every normalization as Forget?** PROVED for: `Diff.norm` cancellation (preserves `Diff.same`), word NF `L^m ∘ F^n` (preserves all retraction-model behavior, `lf_allModels`), rehousing iso (F03: housing forgotten preserving HasHit/HasMiss/Coherent), redundant-token elimination (`no_dup` preserving observational content — `redundant_token_invisible` shows what is preserved), LU forget delta→ZeroRel (preserves ZeroRel demand, **loses scale**: `LU_not_injective` countermodel 1 vs 2). Exceptions: erasure *completion* (`erasure_completion`) is a least-safe-closure **admission**, not an elimination — REFUTED as Forget; classify as Lift (admit closure).
3. **Additional irreducible rules?** PROVED three: (a) **pairing/context** (`lf_noPair`; channel coupling `toe_controls`); (b) **schema prices** (WLEM/DNE exact prices are neither lifts nor forgets); (c) **sign/phase channel** (oddLoop flip: `(-80,0)` vs `(80,0)` under ablation — a third channel irreducible to elapsed/excess pair).
4. **Joint normal form of Lift/Forget?** Syntactic joint NF exists: word normal form `L^m ∘ F^n` under retraction — but per assignment this is **not** the architecture normal form. Architecture-level joint NF candidate: alternating obstruction-driven lifts and demand-preserving forgets reaching a reduced canonical presentation (`ReducedPresentation` uniqueness, `confrontation_representation_unique`) — CONJECTURE that this alternation is confluent; countermodel path-dependence below.
5. **Stable presentation under fixed demands?** PROVED locally: the F01–F03 repair rounds reached stability (audit closed); arithmetic ladder stable at `Ratio` under demands {subtraction, halving}. OPEN globally: stability is demand-relative.
6. **Path dependence ⇒ equivalent/inequivalent mathematics?** PROVED inequivalence: `ir1_does_not_determine_ir2` — doubling forget (`d0Ntwice = twiceN³ ∘ d0N`) preserves **all** factoring demands (IR-1: ∀Q need, `Factors d0N need ↔ Factors d0Ntwice need`) yet loses image membership (IR-2: `cycleWitnessG` missed; missing image proved via `diff_division_obstruction`). Two admission paths, inequivalent mathematics under image demand. Also `redundant_token_invisible`: duplication path observationally equivalent but token-count-inequivalent — **path dependence itself produces new obstructions whenever the declared demand sees the path** (token count, image membership).
7. **Repeated Lift/Forget normal form under fixed demands** = question 5; restricted theorem in §8.

---

## 6. Destruction round: attacks survived and killed

Attacks (adversarial), with outcome:

- **Hidden primitives**: Lean host (`Type u`, functions, `Prop`, `Eq`, inductive recursors) silently supplies global identity, universes, indexing. Verdict: **upheld as metalanguage only**; object language GenerativeIR must not import them silently (§3 fence). The file's own F03 admits `Tok : Type u` lives in host; rehousing invariance is the fence proving content-independence — PROVED by `ConfrontationIso` theorems.
- **Circular definitions**: `PrimitiveProjectionObstruction` pre-repair allowed single clashing locus to spoof (F01) — the file's repair (Exclusive verdicts) breaks the circle; `primitive_obstruction_forces_distinct_loci` closes it. Any GenerativeIR admission contract must include the exclusivity clause — PROVED necessary by `incoherent_self_clash_spoofs_raw_collision`.
- **False universality**: "everything is KernelO" REFUTED by missing-image independence countermodels (§4.7) and by `equal_support_separates_exact_and_nonexact` (support forget irreducible). "Everything is Lift/Forget" REFUTED by `lf_noPair` and prices.
- **Unjustified equivalences**: `singleWitnessPtd` ≅ `d2` justified by two initiality proofs + HomEq uniqueness (zero funext) — CHECKED as legitimate; `Unlinked`-glue ≡ port-equality justified by `unlinked_locusEq_iff` — legitimate; but `Clash ≡ HasHit ∧ HasMiss` as "incoherent" requires `Coherent` (legitimate, `coherent_no_clash`); without coherence clash is coherently possible — countermodel preserved.
- **Incomparable minimal presentations**: `d0N` vs `d0Ntwice` incomparable under IR-2 — preserved as two minimal signatures (§8).
- **Missing reconstruction maps**: `confrontation_representation_unique` supplies iso; without `no_dup` uniqueness fails (`redundant_token_invisible`) — reduction is **necessary** for uniqueness: reconstruction demands reduction.
- **Syntax vs semantics**: word NF `(m,n)` syntactic vs all-models completeness `lf_allModels` — the bridge is PROVED; do not confuse free NF with architecture NF (assignment's warning upheld).
- **Models vs physical laws**: TOE fences upheld; §9 boundary.

---

## 7. Generative reconstruction of representative results

Selected from every major namespace. Status: reconstruction preserves mathematical meaning (the DWAR expression re-derives the obstruction/admission pair, not a look-alike statement).

| Original declaration | Structural assumptions | GenerativeIR expression | Required admissions | Required demands | Reconstruction argument | Preserved distinctions | Lost distinctions | Status |
|---|---|---|---|---|---|---|---|---|
| `SubMinusOne.premark_representation` | `Read S` natural | SLOT: reader ↦ `r S id` | MARK inhabited | uniform reading `r X a = a s` | Yoneda evaluation at `id` | slot content | housing, anonymity | PROVED (file) |
| `MinusOne.primitive_obstruction_forces_distinct_loci` | confrontation + exclusive verdicts | DWAR projection side; separation corollary | Tok, Role₂, Pol₂+flip, Glue+closure, Exclusive contracts | profile collision + exclusive hit/miss at q | `HasHit.congr` transport along glue | verdict polarity | wiring path | PROVED |
| `MinusOne.confrontation_representation_unique` | `ReducedPresentation` of `PartialIncidence` | RECONSTRUCTION: canonical tokens = exhibited incidences; uniqueness up to `ConfrontationIso` | no_dup reduction (Forget redundant tokens) | faithful loci recovery + soundness | `canonTok_ext`, iso built from realize/glue_iff | observational content | token multiplicity | PROVED |
| `MinusOne.confrontation_lawvere_missing_image` | coherent + SelfPairing | LIFT limit L1: flipped diagonal unrepresentable | all seeds + coherent | represent flipped `diagSpec` | case on verdict; coherence transitivity clash | coherence excludes spoof | diagonal representability persists lost | PROVED (persistence) |
| `One.bitConfrontation_obstruction_iff_kernelO` | bit tokens, BitRep/BitDem | BIT bridge translation confrontation↔kernel | seeds + bit tag admission | exact biconditional | four `bit_has*` lemmas + profile collision case analysis | report/demand split | carrier housing | PROVED |
| `One.O_blocks_factors` | π, need | DWAR spine | witness pair | `Factors π need` | `hd (congrArg d h.1)` | — | — | PROVED |
| `Aleph.counting_obstruction_at_stage` | stage glyphs | CAPACITY lift forced | pigeonhole (`fin_pigeonhole`) | resolve n+1 demands with n glyphs | collision ⇒ KernelO ⇒ blocks decoders/Resolves | capacity | glyph internal structure | PROVED |
| `Aleph.erasure_completion` | Rules, Cl | ERASURE lift: least safe closure | closure induction (`cl_least`) | Safe P N existence ↔ closure safe | both directions exhibited | safety | unsafe derivations | PROVED |
| `PrimitiveDifference.cotrans_schema_iff_wlem` | DiffObs observers | SCHEMA PRICE: universal cotransitivity ↔ WLEM | observer pair viewObs | schema over all X R O | `wlemView i0 i1` witness; zero_trans | apartness | — | PROVED (exact price) |
| `PrimitiveDifference.LU_not_injective` | obsId/obsDouble | FORGET limit: delta→ZeroRel loses scale | Zero refl/symm/trans contract | ZeroRel equivalence demand | same ZeroRel, delta 1≠2 | zero-equivalence | scale | PROVED countermodel |
| `LiftForgetAndCohomology.lf_allModels` | retraction L/F | word NF `L^m∘F^n` joint syntactic NF | retraction `F∘L=id` | all-model agreement | soundness+free model | word content modulo retraction | path order beyond NF | PROVED |
| `LiftForgetAndCohomology.lf_loss` | retraction, missing image in L | DUALITY: Lift missing image ⇒ Forget kernel collision | retraction | injectivity demand on F | `⟨L(Fa), g(Fa), h(Fa)⟩` | — | — | PROVED |
| `LiftForgetAndCohomology.ir1_does_not_determine_ir2` | Diff triples, d0N/d0Ntwice | PATH DEPENDENCE: same IR-1, lost IR-2 | doubling forget + halfN residual | factoring demands ∀Q need; image demand g | `diff_twiceN_inj` + `diff_division_obstruction` missing image | all factoring power | image membership `cycleWitnessG` | PROVED separation |
| `LiftForgetAndCohomology.lggr_three_patch_all_green_global_red` | patches/edges | LOCAL GREEN GLOBAL RED: local adequacy ≠ global | patch decomposition | local tally 0 per patch | `patchLocalTally α = 0`, sum=6 | local green | global compatibility | PROVED |
| `TOE.relativistic_path_reunion` | Int intervals | REUNION obstruction `¬fits 10 6` | c=1 flat interval admission (ASSUMED) | single shared clock interval | `Int.ofNat.inj` 10≠6 | spatial reunion | universal clock | arithmetic PROVED; physical reading ASSUMED |
| `TOE.toe_controls` | Defect channels | NONCOMMUTING three-channel admission | elapsed/excess/oddLoop channels | commutator control | ablations (0,0)/(80,0) | coupling | single-channel determinism | PROVED arithmetic |
| `TOE.certificate_gap` | Decision | FIREWALL DWAR projection side | Obligation fence | certified→permitted decoder | witness ⟨true,false⟩⟨true,true⟩ | certification | authorization minting | PROVED |

**Transitions (§7 of assignment) — where new mathematics enters:**

- `Empty → Mark`: new = inhabitation witness (`markToken`); before: no readers, no witnesses (`empty_no_witness`).
- `Mark → Oriented confrontation`: new = Role₂ static pair, Pol₂ + free flip, Tok, Glue+closure — the language seeds; each priced by ablation. **Here the mathematics of loci/verdicts is created, not derived.**
- `Confrontation → Recovered loci`: new = priced closure refl/fwd/bwd/trans; recovery = invariant factorization (`locusEq_invariant`).
- `Recovered loci → Projection obstruction`: new = probe family `Rep` + exclusivity contracts; separation corollary.
- `Projection obstruction → Refinement`: new = JOINT product admission with initiality (`joint_least`).
- `Refinement → Stable observational structure`: new = K1 coherence + rehousing invariance (Forget housing).
- `Tally → Signed difference`: new = cancellation-pair admission (ℤ correspondence); norm = Forget preserving cross-equality.
- `Signed difference → Ratio`: new = fraction admission (ℚ correspondence) covering `2x=1` missing image.
- `Incidence → Additive exactness`: new = boundary/coboundary composition (`d0Z3`, `d1Z3`); equal-support falsifier shows additive structure strictly beyond incidence.
- `Local adequacy → Global obstruction`: new = patch holonomy sum `I=6`; coupling lift reconciles only under all-green shared fiber.
- `Finite algebraic control → Physical representation`: new = **nothing derived** — fences (`Obligation`, `Ends` blocking Hilbert hosts, firewall) are admissions whose physical content requires explicit data-bearing bridges; see §10.

---

## 8. Normal-form theorem: existence, termination, confluence, uniqueness

**Candidate theorem T-NF (restricted class).** Let a *demand system* be (X, report π : X→R, demand q : X→Q) with witness set W = KernelO witnesses. Define the *joint normal form* NF(π,q) = Joint π q. Then:

- **Existence**: PROVED (`joint_adequate`): NF resolves every witness (report (πx,qx) determines q).
- **Minimality**: PROVED (`joint_least`): any T fiber-constant w.r.t. π and q is fiber-constant w.r.t. Joint — the joint is initial among refinements; reconstruction map refined→joint exists.
- **Uniqueness up to iso under reduction**: PROVED for confrontation presentations (`confrontation_representation_unique`) **only under** `no_dup`; without reduction, REFUTED (`redundant_token_invisible`, `duplicatedWitness`).
- **Termination/confluence**: PROVED for the word calculus (`lf_sound`, `lf_allModels`: NF `(m,n)` unique across all retraction models) and for `Diff.norm` (`normalize_idem`, `norm_eq_iff`). Architecture-wide: **OPEN**.
- **Universal impossibility**: REFUTED as universal — two obstructions persist under all admissions: (L1) Lawvere flipped diagonal under coherent self-pairing (`confrontation_lawvere_missing_image`); (L2) division `2x=1` persists until fraction admission, and beyond `Ratio` new rung obstructions are OPEN; plus path-dependence inequivalence (`ir1_does_not_determine_ir2`) breaks confluence for image demands. **Therefore no universal generative normal form exists; the largest defensible restricted class is**: presentations whose demand set is *factoring demands* (∀Q need, Factors), over injective-residual maps, under reduction contracts — for this class IR-1 equivalence is PROVED (`ir1_does_not_determine_ir2` first conjunct generalizes: injective residual preserves all factoring demands). Image demands (IR-2) break it: REFUTED beyond restricted class.

**Strongest new theorems justified by surviving evidence** (each CONJECTURE unless read off file):

- **T1 (PROVED, file)**: obstruction forces separation — every kernel witness forces locus/report distinctness under exclusivity contracts (`primitive_obstruction_forces_distinct_loci` generalized across namespaces by `O_blocks_factors` instances).
- **T2 (PROVED, file)**: Lift/Forget duality — under retraction, Lift missing image ⇔ Forget kernel collision (`lf_loss`); under injective residual, Forget preserves all factoring demands but may lose image (`ir1_does_not_determine_ir2`).
- **T3 (PROVED, file)**: exact prices — universal cotransitivity of observer-apartness ↔ WLEM; universal stability ↔ DNE; located ⇒ WLEM.
- **T4 (CONJECTURE)**: the DWAR schema with seeds {MARK, SLOT, ROLE₂, POL₂+flip, TOKEN, GLUE+closure, VERDICT+exclusivity} plus rules {LIFT priced by ablation, FORGET preserving declared demand, PAIR/context, PRICE} generates the essential content of all namespaces except the fenced physical layer. Supported by §2 ledger coverage; falsified instances recorded §6.
- **T5 (REFUTED)**: universal confluence of admission paths — countermodel `ir1_does_not_determine_ir2`.
- **T6 (OPEN)**: rung-obstruction generation in arithmetic ladder beyond halving.

---

## 9. Implications for Aleph IR and the Omega Engine

- **Aleph IR** should be GenerativeIR, not Lean-hosted syntax: the file's own IR-1/IR-2 distinction (`Factors`-power vs image) is exactly the T-NF restricted-class boundary; Aleph IR-3/IR-4 (dynamics closure, erasure closure) are DWAR Lift instances (`mergeFeasible` admits stable equivalence; `erasure_completion` admits least safe closure). **Compression estimate**: the essential mathematical content (obstruction witnesses, admission contracts, prices, separations) is carried by the §2 ledger + §7 table, i.e., on the order of 10² lines of GenerativeIR contracts versus 2.5×10³ lines Lean — but **CHECKED only structurally, not by re-implementation** (not performed; do not claim).
- **Omega Engine** verification obligations shift from term-checking to **admission-contract checking**: (i) every LIFT must carry its ablation countermodel (joint minimality price); (ii) every FORGET must carry its preserved-demand proof and residual inverse or its loss record; (iii) schema prices must be exact equivalences (WLEM/DNE-style), not implications, else false universality; (iv) fences (`Obligation` data-bearing, `certificate_gap`) must remain non-default — the engine must refuse authority minting from certificates (PROVED `certificate_gap`, `open_fiber_supplies_no_authority`).

---

## 10. The physics question: derived mathematics vs. physical assumptions

Per structure, three-way classification (A forced / B admissible realization / C independent assumption):

| Structure | Classification | Evidence in file | Countermodel where possible |
|---|---|---|---|
| Relational geometry (loci, gluing) | **A** (forced by confrontation demands) | representation/uniqueness theorems | `redundant_token_invisible` shows observational equivalence ≠ presentation equivalence — geometry forced only up to reduction |
| Relative duration / path comparison | **B** | `¬fits 10 6`: arithmetic obstruction to single shared clock is PROVED; the *reading* "proper times per path, c=1 flat interval" is an **admission** (`fits` uses Int intervals; units c=1 built into `relativistic_path_reunion` Pythagorean identity) — ASSUMED physical frame | an alternative single-clock ontology is refuted only under the interval admission; without it, OPEN |
| Contextuality (CHSH excess 20) | **C** | `chshScore e - 50`: the classical bound **50 is not derived in the file** (constant only); excess arithmetic PROVED, bound ASSUMED | REFUTED as derivation; fence `Target.qm` + `Obligation` requires explicit bridge |
| Noncommutativity | **B** | commutator `(-80,0)` nonzero under three-channel coupling; ablations kill it — noncommutativity is forced *by the coupling admission*, which itself is one admissible realization among channel-pairings | single-channel countermodel (`toe_controls` ablation) shows noncommutativity not universal |
| Phase / sign | **B** | oddLoop parity flips `(80,0)→(-80,0)`; sign from odd loop is arithmetic parity, physical sign-phase reading is fence-gated | even-loop countermodel flips sign away |
| Global compatibility | **B/A hybrid** | local green global red `I=6` PROVED obstruction; coupled soundness shows **under shared-fiber coupling** all-green ⇒ `I=0 ∧ atX=0` — compatibility forced **given coupling admission**; uncoupled patches keep global red (countermodel: separate patches) | uncoupled countermodel preserved |
| Composition of physical systems | **B** | `CoupledSection atX/atU1/atU2` composition via coupledJ1/J2 vanishing; no general composition law derived | OPEN |
| Probability | **C (absent)** | **no probability measure, no Bell inequality derivation, no measure theory in file**; CHSH table deterministic | REFUTED: probability cannot be derived before empirical assumptions; boundary placed here |
| Finite quantum representations | **B/C** | X/Z gates on `V2 = Int×Int` arithmetic PROVED (`quantum_order_control`); the leap "these are Pauli gates" is fence-gated; **two-end floor blocks Nat-indexed Hilbert hosts** (`ends_not_nat_indexed`, `ends_blocks_hilbert_hosts`) — PROVED cardinality obstruction removes continuum/L²/Hilbert hosts *for two-end carriers*; whether physical representation must be two-end is **C** | `boolEnds` satisfies Ends; infinite-host demand refuted for Ends carriers |

**Boundary (the required precise statement).** PROVED-before-physics: all confrontation/locus/obstruction/prices/normal-form mathematics of §§1–8, plus the arithmetic identities behind TOE controls, plus the blocking theorems (`ends_blocks_hilbert_hosts`, `certificate_gap`, `open_fiber_supplies_no_authority`). **Physical assumptions enter exactly at**: (i) the flat-interval c=1 frame of `fits`/reunion; (ii) the unproven classical bound 50 in CHSH excess; (iii) the reading of Defect channels as elapsed/excess/odd-loop physical channels; (iv) X/Z as quantum gates; (v) any Target ontology — each requires an explicit data-bearing `Obligation (interpret, adequate)` bridge with **no default instance** (fence PROVED necessary by `certificate_gap`-style laundering countermodels). Probability and Hilbert-space ontology are **C**: not derivable, actively blocked for two-end carriers.

---

## 11. Remaining irreducible admissions (final list)

1. MARK inhabitation (subsingleton witness carrier) — countermodel `empty_no_witness`.
2. ROLE₂ static oriented pair — countermodel `ablation_single_role`.
3. POL₂ + fixed-point-free involution flip — countermodel `ablation_no_polarity` / `flip_fpf`.
4. TOKEN carrier + rehousing Forget — countermodels `ablation_no_tok`, F03 iso theorems.
5. GLUE + priced closure — countermodel `ablation_no_glue`; closure irreducibility via `locusEq_invariant`.
6. VERDICT exclusivity/coherence contract — countermodel `clashingSystem` (F01).
7. WITNESS pair (KernelO / missing image dual) — spine `O_blocks_factors`; independence countermodels §4.7.
8. JOINT product admission — universal resolver, minimal by `joint_least`.
9. PAIR/context rule — countermodel `lf_noPair` (`unary_term_drops_one_arg`); channel coupling ablations.
10. PRICE rule (schema universality ↔ logical principle) — exact prices WLEM/DNE; not expressible as Lift/Forget.
11. SIGN/phase channel — oddLoop ablation `(80,0)` flip.
12. Reduction contract no_dup — necessary for uniqueness (`redundant_token_invisible`).
13. Fences (data-bearing Obligation; certificate≠authority) — laundering countermodels.

**Two minimal signatures preserved** (per assignment §5): signature Σ₁ = DWAR+Lift/Forget+PAIR+PRICE+SIGN (structural/generative reading); signature Σ₂ = spine-KernelO + representation-uniqueness reading (admission-compression reading). They are incomparable: Σ₂ generates the obstruction ledger without the seed ablations; Σ₁ generates seeds without spine centrality. CONJECTURE both minimal; REFUTED any single smaller signature covering §4.7 independence + `lf_noPair` + prices simultaneously.

---

## 12. Final status summary

- **PROVED (from file, static reading)**: DWAR schema coverage of §2 ledger; two-rule hypothesis answers 1–2 affirmative with three irreducible rule exceptions; path-dependence inequivalence; exact prices; separation corollary; duality `lf_loss`; blocking/firewall theorems; equal-support falsifier; local-green-global-red separation.
- **CHECKED**: syntactic duplicates and semantic equivalences listed §0 (read off, not compiled).
- **ASSUMED**: the file's zero-axiom census and compilation; physical frames of §10(i)–(v) as admissions.
- **CONJECTURE**: T4 generative completeness of Σ₁∪Σ₂; rung-obstruction generation beyond halving; architecture-wide confluence under factoring-only demands.
- **REFUTED**: universal normal form (L1 Lawvere persistence; L2 division rung; path-dependence countermodel); erasure-completion as Forget; CHSH bound as derivation; probability as pre-empirical.
- **OPEN**: termination of the admission ladder under growing demand sets; the next arithmetic rung; whether Σ₁ and Σ₂ merge under a third signature; physical representation beyond fences.

**The normal form of the mathematics itself** is therefore: *a demand-witness lattice over two dual failure forms, generated by obstruction-priced lifts and demand-preserving forgets, stabilized only under reduction contracts and declared demand sets, with three irreducible rule types and a fenced physical layer whose every ontology requires an explicit data-bearing bridge.* The tower is a fan-in of schema instances; its height is narrative, its depth is the pair (witness, contract).

---

## PERPLEXITY

The file compresses a lot, but it isn't a tower, and it doesn't reduce to Lift and Forget alone. What generates its content is one question: does a given report determine a given demand? That question has two conjugate failure modes, collision and gap. Alongside it sit one recurring two-element object (a free involution) and one quotient-to-demand operation. I did not compile the Lean. I read the file through retrieval, so a few mid-file proof bodies were only partly visible. I ran small Python checks on the numeric and finite claims and mark those CHECKED. "PROVED" means a standard argument I can state, or a file theorem I read but did not machine-check. Nothing here is Lean-verified.

## 1. Verdict and evidence base

**Compression, by kind**

| Kind | Finding | Status |
|---|---|---|
| Syntactic | Heavy and unremarkable: the repeated `bit_hasHit_*` and `bit_hasMiss_*` lemmas, `Diff.norm` lemmas and `cases` chains. | CHECKED by reading |
| Structural | Most obstruction theorems have one shape: equal report, unequal demand (`KernelO`). Cohomology, closure and Lawvere do not. | PROVED by reading |
| Semantic | `Tok/Role/Glue` and `PartialIncidence` are equivalent presentations. The file proves this itself (`confrontation_representation_unique`)  [ppl-ai-file-upload.s3.amazonaws](https://ppl-ai-file-upload.s3.amazonaws.com/web/direct-files/attachments/56701512/23f2b60b-7d9b-4f76-9472-42fbdae83d42/MinusOneToToe.lean?X-Amz-Algorithm=AWS4-HMAC-SHA256&X-Amz-Checksum-Mode=ENABLED&X-Amz-Credential=ASIA2F3EMEYE74Y53SVV%2F20261219%2Fus-east-1%2Fs3%2Faws4_request&X-Amz-Date=20261219T075315Z&X-Amz-Expires=2228&X-Amz-Security-Token=IQoJb3JpZ2luX2VjEBgaCXVzLWVhc3QtMSJIMEYCIQDhXeS0M6Wph7rTbzmaGBLkiuoXqRTUZdGihJUY2YzLugIhAIkfV%2FLbbTqQtaZUaKPlGGvkmz7LkjzUVLGL54TGO2UuKokFCOD%2F%2F%2F%2F%2F%2F%2F%2F%2F%2FwEQARoMNjk5NzUzMzA5NzA1Igz8SOId%2FbXgkmjW15Qq3QTIzxV7Q1%2FhgUcSWgZgZOJRX7B4Huh3ajQ9EG5IdJw5xgk5%2Fpcf%2F6uMWKcU37GLNd8XGrHXjTz4hcPn5CshFx6VXqBIeLQDKtVJ7doVvXmmvnpLf4Bv%2Bags6nwDVE88uj8I%2FKlBoozSOxVznvIM58dFsVeX1fumudOzHvOoNFC%2B5v9KbgC2mElJj2%2BAixWNWWTdr%2B0hPRAMLcB1fRzjACcHL26cyLkWuJi%2BIIDdetnOOZMu8dippNMVYJPQGhnxNthhkih4hLRF0W0Pzu41v8wUKY4h5Gx6BewURHYNZ3MqyYISHYjcYkwsnOoLOewS%2Fafx0qKwnyYq8ssHZhctxhWKTNDLc%2BjKeErZeGTEbtr444LCjEbAApHlxMOjfUP33Iztlkufyz4dL0oCIPhgc0H2GW9JM1dAg%2Fi6M0bPMcUuUVlN7%2BX7HX6G9J1vAQNGHl0fuPM7%2FzaEUhk0yNaoqAsGKTfSTYgpe9ePZ36oRMUKjilT%2FQF2J0D%2F40kjIzoJVT9EvU8NaF9CFj2roP2aySn7c39%2FnYE27MFwZgT%2B%2Fd%2B1qUgGgWERGW62th5lerYt8HNbjqf7B2z5TlJg9ARMd5jQhjgBHmsTS7QQV04waV0Lu5nhq0Hr6wqT2ATC6K7MbDQgaRjZBlv0JA7Aduc2lrMCpLmte4R6cf26Ms03Uju3UKZD86upBsPkUjfNE0SC%2FOB1G2fqjYR7QiMNXAgqxDeAcSkDgG4poAo8ufaH9JWtVjGFE2BmZdPixXepltK9zjhGrvEvQDe9j11pqBUHxuRcgXQMbCu5EfuZBQAovjDM5ZjZBjqXAa9DpcCunGOr6GwPwAPJ%2BzM1Ut38JDb558Zhokh380ZvU6dVGyyQ6uo01E%2BCVY8fnn942fNlfeOGo%2BRa8pJQHkrYtlfrTQnEx2wVRWNQE8LJYbdKwPRMt0EGuGhWhmSNe4na1NW7LXSkAK3csaG6lix6%2Bl%2FnZcsNh66SPxT5Z7fpLBiv%2BkxLFUj%2BhHG%2F9%2Byn3M9t%2BAHW8W8%3D&X-Amz-SignedHeaders=host&x-id=GetObject&X-Amz-Signature=b0943e886864068d4a1772e59190c52548329b4a90ddb44ff8989fa0bd1b75d5). | PROVED in file |
| Generative | Two independent invariants of a map, kernel and image, generate most obstructions. The file separates them (`ir1_does_not_determine_ir2`)  [ppl-ai-file-upload.s3.amazonaws](https://ppl-ai-file-upload.s3.amazonaws.com/web/direct-files/attachments/56701512/23f2b60b-7d9b-4f76-9472-42fbdae83d42/MinusOneToToe.lean?X-Amz-Algorithm=AWS4-HMAC-SHA256&X-Amz-Checksum-Mode=ENABLED&X-Amz-Credential=ASIA2F3EMEYE74Y53SVV%2F20261219%2Fus-east-1%2Fs3%2Faws4_request&X-Amz-Date=20261219T075315Z&X-Amz-Expires=2228&X-Amz-Security-Token=IQoJb3JpZ2luX2VjEBgaCXVzLWVhc3QtMSJIMEYCIQDhXeS0M6Wph7rTbzmaGBLkiuoXqRTUZdGihJUY2YzLugIhAIkfV%2FLbbTqQtaZUaKPlGGvkmz7LkjzUVLGL54TGO2UuKokFCOD%2F%2F%2F%2F%2F%2F%2F%2F%2F%2FwEQARoMNjk5NzUzMzA5NzA1Igz8SOId%2FbXgkmjW15Qq3QTIzxV7Q1%2FhgUcSWgZgZOJRX7B4Huh3ajQ9EG5IdJw5xgk5%2Fpcf%2F6uMWKcU37GLNd8XGrHXjTz4hcPn5CshFx6VXqBIeLQDKtVJ7doVvXmmvnpLf4Bv%2Bags6nwDVE88uj8I%2FKlBoozSOxVznvIM58dFsVeX1fumudOzHvOoNFC%2B5v9KbgC2mElJj2%2BAixWNWWTdr%2B0hPRAMLcB1fRzjACcHL26cyLkWuJi%2BIIDdetnOOZMu8dippNMVYJPQGhnxNthhkih4hLRF0W0Pzu41v8wUKY4h5Gx6BewURHYNZ3MqyYISHYjcYkwsnOoLOewS%2Fafx0qKwnyYq8ssHZhctxhWKTNDLc%2BjKeErZeGTEbtr444LCjEbAApHlxMOjfUP33Iztlkufyz4dL0oCIPhgc0H2GW9JM1dAg%2Fi6M0bPMcUuUVlN7%2BX7HX6G9J1vAQNGHl0fuPM7%2FzaEUhk0yNaoqAsGKTfSTYgpe9ePZ36oRMUKjilT%2FQF2J0D%2F40kjIzoJVT9EvU8NaF9CFj2roP2aySn7c39%2FnYE27MFwZgT%2B%2Fd%2B1qUgGgWERGW62th5lerYt8HNbjqf7B2z5TlJg9ARMd5jQhjgBHmsTS7QQV04waV0Lu5nhq0Hr6wqT2ATC6K7MbDQgaRjZBlv0JA7Aduc2lrMCpLmte4R6cf26Ms03Uju3UKZD86upBsPkUjfNE0SC%2FOB1G2fqjYR7QiMNXAgqxDeAcSkDgG4poAo8ufaH9JWtVjGFE2BmZdPixXepltK9zjhGrvEvQDe9j11pqBUHxuRcgXQMbCu5EfuZBQAovjDM5ZjZBjqXAa9DpcCunGOr6GwPwAPJ%2BzM1Ut38JDb558Zhokh380ZvU6dVGyyQ6uo01E%2BCVY8fnn942fNlfeOGo%2BRa8pJQHkrYtlfrTQnEx2wVRWNQE8LJYbdKwPRMt0EGuGhWhmSNe4na1NW7LXSkAK3csaG6lix6%2Bl%2FnZcsNh66SPxT5Z7fpLBiv%2BkxLFUj%2BhHG%2F9%2Byn3M9t%2BAHW8W8%3D&X-Amz-SignedHeaders=host&x-id=GetObject&X-Amz-Signature=b0943e886864068d4a1772e59190c52548329b4a90ddb44ff8989fa0bd1b75d5). | PROVED in file |
| Admission | Most admissions are universal solutions to one equation, either factoring or lifting. | PROVED for the listed cases, CONJECTURE as a universal law |

Admission compression is real but partial. Five distinct structures turn out to be one object:
- `Role` (adm/dem).
- `Polarity.flip`.
- `Bool.not` on `boolEnds`.
- `negV`, the odd-loop sign.
- The free involution `t` required by the Lawvere diagonal.

Each is the 2-point set with a fixed-point-free swap, a Z/2-torsor. `Polarity.flip_fpf` and `Ends.free` are literally the same axiom. I found no place where the file notices this. [ppl-ai-file-upload.s3.amazonaws](https://ppl-ai-file-upload.s3.amazonaws.com/web/direct-files/attachments/56701512/23f2b60b-7d9b-4f76-9472-42fbdae83d42/MinusOneToToe.lean?X-Amz-Algorithm=AWS4-HMAC-SHA256&X-Amz-Checksum-Mode=ENABLED&X-Amz-Credential=ASIA2F3EMEYE74Y53SVV%2F20261219%2Fus-east-1%2Fs3%2Faws4_request&X-Amz-Date=20261219T075315Z&X-Amz-Expires=2228&X-Amz-Security-Token=IQoJb3JpZ2luX2VjEBgaCXVzLWVhc3QtMSJIMEYCIQDhXeS0M6Wph7rTbzmaGBLkiuoXqRTUZdGihJUY2YzLugIhAIkfV%2FLbbTqQtaZUaKPlGGvkmz7LkjzUVLGL54TGO2UuKokFCOD%2F%2F%2F%2F%2F%2F%2F%2F%2F%2FwEQARoMNjk5NzUzMzA5NzA1Igz8SOId%2FbXgkmjW15Qq3QTIzxV7Q1%2FhgUcSWgZgZOJRX7B4Huh3ajQ9EG5IdJw5xgk5%2Fpcf%2F6uMWKcU37GLNd8XGrHXjTz4hcPn5CshFx6VXqBIeLQDKtVJ7doVvXmmvnpLf4Bv%2Bags6nwDVE88uj8I%2FKlBoozSOxVznvIM58dFsVeX1fumudOzHvOoNFC%2B5v9KbgC2mElJj2%2BAixWNWWTdr%2B0hPRAMLcB1fRzjACcHL26cyLkWuJi%2BIIDdetnOOZMu8dippNMVYJPQGhnxNthhkih4hLRF0W0Pzu41v8wUKY4h5Gx6BewURHYNZ3MqyYISHYjcYkwsnOoLOewS%2Fafx0qKwnyYq8ssHZhctxhWKTNDLc%2BjKeErZeGTEbtr444LCjEbAApHlxMOjfUP33Iztlkufyz4dL0oCIPhgc0H2GW9JM1dAg%2Fi6M0bPMcUuUVlN7%2BX7HX6G9J1vAQNGHl0fuPM7%2FzaEUhk0yNaoqAsGKTfSTYgpe9ePZ36oRMUKjilT%2FQF2J0D%2F40kjIzoJVT9EvU8NaF9CFj2roP2aySn7c39%2FnYE27MFwZgT%2B%2Fd%2B1qUgGgWERGW62th5lerYt8HNbjqf7B2z5TlJg9ARMd5jQhjgBHmsTS7QQV04waV0Lu5nhq0Hr6wqT2ATC6K7MbDQgaRjZBlv0JA7Aduc2lrMCpLmte4R6cf26Ms03Uju3UKZD86upBsPkUjfNE0SC%2FOB1G2fqjYR7QiMNXAgqxDeAcSkDgG4poAo8ufaH9JWtVjGFE2BmZdPixXepltK9zjhGrvEvQDe9j11pqBUHxuRcgXQMbCu5EfuZBQAovjDM5ZjZBjqXAa9DpcCunGOr6GwPwAPJ%2BzM1Ut38JDb558Zhokh380ZvU6dVGyyQ6uo01E%2BCVY8fnn942fNlfeOGo%2BRa8pJQHkrYtlfrTQnEx2wVRWNQE8LJYbdKwPRMt0EGuGhWhmSNe4na1NW7LXSkAK3csaG6lix6%2Bl%2FnZcsNh66SPxT5Z7fpLBiv%2BkxLFUj%2BhHG%2F9%2Byn3M9t%2BAHW8W8%3D&X-Amz-SignedHeaders=host&x-id=GetObject&X-Amz-Signature=b0943e886864068d4a1772e59190c52548329b4a90ddb44ff8989fa0bd1b75d5)

## 2. The actual dependency graph

I read the `open` statements and the lemmas each proof uses, and ignored the namespace order. The result is a hub-and-spoke DAG with islands. It is not a tower.

| Node | Real dependence | Narrative-only link |
|---|---|---|
| SubMinusOne (`Read`, `Empty`, `Mark`) | Standalone. MinusOne uses it only in ablation proofs, not definitions. | "`?` below MinusOne" |
| MinusOne (`Confrontation`, `LocusEq`, `Coherent`) | Standalone. The representation theorem shows `Tok`/`Glue` are presentation, with content (V, Hit, Miss). | None needed |
| One (`KernelO`, `Factors`, `Joint`) | Its definitions do not mention MinusOne. This is the main hub. | "MinusOne → One" |
| Bridge `bitConfrontation` | An adapter, not a derivation. It covers only Bool-valued `π, q : X → Bool`. | Advertised as "exact functorial" |
| Aleph.Capacity, ProductLoss | Use `KernelO` and `Factors`. | |
| Aleph.Dynamics, Erasure (`Future`, `Cl`, `PartialSection`) | Independent of everything. | "One → Aleph" |
| PrimitiveDifference | Uses `singleWitness`, `Idx3`, and the pair views. | |
| Lift/Forget words (`Op`, `norm`, `lf_sound`) | Standalone free monoid with a retraction law. | |
| Tally → Diff → Ratio | A real chain of depth 3, with an obstruction proved at each rung. | |
| Z3, LGGR 3-patch | Arithmetic, hand-built cochains. Only `ir1_does_not_determine_ir2` uses `Factors`. | |
| TOE | Mostly independent Int arithmetic. Only the loss audit and firewall use `Factors`. | "LGGR → TOE" |

The hubs are:
- `Factors/KernelO`.
- The 3-point carrier `Idx3`, reused in g3, the WLEM price and Z3.
- The 2-point Bool (d2, `pairView`, `boolEnds`, `Polarity`).

Statuses: the graph is CHECKED by inspection, with no machine confirmation. The one genuine tower is Tally → Diff → Ratio (PROVED in file).

The bridge theorem's limits matter. It proves obstruction ⇔ `KernelO` for one purpose-built confrontation per `(π, q)`. It does not show that every confrontation system or every `One` structure arises from MinusOne.

## 3. The generative calculus

I'll call it CG, the collision–gap calculus. The metalanguage, stated explicitly, uses sets, functions, Nat and equality. The object language is below.

**Objects**
- Loci V, with a partial 3-valued incidence: two disjoint relations Hit and Miss. This is `PartialIncidence`, and Tok/Role/Glue is a presentation of it.
- A Z/2-torsor Σ, used for orientation, polarity and sign.
- A demand, which is an equation to solve.

**Demand shapes**
- Factoring: given π and need, find d with d∘π = need.
- Lifting: given a map a and a target b, find x with a∘x = b.

**Witnesses**
- Collision: a pair with equal report and unequal need. This is `KernelO`, PROVED in `O_blocks_factors`.
- Gap: a target outside the image, or a test functional that vanishes on the image but not on the target. Examples are `MissingImage`, `omegaNonExact` and `d0N_twice` missing `cycleWitnessG`.

**Rules**
- Join (admission for a collision): adjoin the demand to the report. `joint_adequate` and `joint_least` prove it universal.
- Adjoin (admission for a gap): add the free solution. Diff is the group completion, Ratio is localization, `Cl` is the free closure, and a potential is a free primitive.
- Quotient (the Forget operation): collapse to the coimage of the demand. `Future` is the largest compatible congruence (`merge_feasible`), and `Diff.norm` is a canonical representative.

**Normal forms**
- Presentations are canonical up to isomorphism (PROVED in file).
- Demand-minimal reports are canonical via the coimage.

**Theorem N0 (dichotomy for factoring, PROVED in the metatheory).** Factors(π, need) holds if and only if both conditions hold:
1. The fibers are constant: no collision.
2. The decoder extends off the image of π: no gap.

The file itself proves both modes occur independently. `empty_source_no_O_and_no_factors` shows ¬KernelO and ¬Factors together, a pure gap. `ir1_does_not_determine_ir2` shows two maps with the same kernel and different images. The converse ¬Factors ⇒ KernelO is not in the file, and I expect it needs classical reasoning. At least Markov-strength is needed for enumerable X, which is CONJECTURE. By the file's own pricing logic, this should be a priced admission. [ppl-ai-file-upload.s3.amazonaws](https://ppl-ai-file-upload.s3.amazonaws.com/web/direct-files/attachments/56701512/23f2b60b-7d9b-4f76-9472-42fbdae83d42/MinusOneToToe.lean?X-Amz-Algorithm=AWS4-HMAC-SHA256&X-Amz-Checksum-Mode=ENABLED&X-Amz-Credential=ASIA2F3EMEYE74Y53SVV%2F20261219%2Fus-east-1%2Fs3%2Faws4_request&X-Amz-Date=20261219T075315Z&X-Amz-Expires=2228&X-Amz-Security-Token=IQoJb3JpZ2luX2VjEBgaCXVzLWVhc3QtMSJIMEYCIQDhXeS0M6Wph7rTbzmaGBLkiuoXqRTUZdGihJUY2YzLugIhAIkfV%2FLbbTqQtaZUaKPlGGvkmz7LkjzUVLGL54TGO2UuKokFCOD%2F%2F%2F%2F%2F%2F%2F%2F%2F%2FwEQARoMNjk5NzUzMzA5NzA1Igz8SOId%2FbXgkmjW15Qq3QTIzxV7Q1%2FhgUcSWgZgZOJRX7B4Huh3ajQ9EG5IdJw5xgk5%2Fpcf%2F6uMWKcU37GLNd8XGrHXjTz4hcPn5CshFx6VXqBIeLQDKtVJ7doVvXmmvnpLf4Bv%2Bags6nwDVE88uj8I%2FKlBoozSOxVznvIM58dFsVeX1fumudOzHvOoNFC%2B5v9KbgC2mElJj2%2BAixWNWWTdr%2B0hPRAMLcB1fRzjACcHL26cyLkWuJi%2BIIDdetnOOZMu8dippNMVYJPQGhnxNthhkih4hLRF0W0Pzu41v8wUKY4h5Gx6BewURHYNZ3MqyYISHYjcYkwsnOoLOewS%2Fafx0qKwnyYq8ssHZhctxhWKTNDLc%2BjKeErZeGTEbtr444LCjEbAApHlxMOjfUP33Iztlkufyz4dL0oCIPhgc0H2GW9JM1dAg%2Fi6M0bPMcUuUVlN7%2BX7HX6G9J1vAQNGHl0fuPM7%2FzaEUhk0yNaoqAsGKTfSTYgpe9ePZ36oRMUKjilT%2FQF2J0D%2F40kjIzoJVT9EvU8NaF9CFj2roP2aySn7c39%2FnYE27MFwZgT%2B%2Fd%2B1qUgGgWERGW62th5lerYt8HNbjqf7B2z5TlJg9ARMd5jQhjgBHmsTS7QQV04waV0Lu5nhq0Hr6wqT2ATC6K7MbDQgaRjZBlv0JA7Aduc2lrMCpLmte4R6cf26Ms03Uju3UKZD86upBsPkUjfNE0SC%2FOB1G2fqjYR7QiMNXAgqxDeAcSkDgG4poAo8ufaH9JWtVjGFE2BmZdPixXepltK9zjhGrvEvQDe9j11pqBUHxuRcgXQMbCu5EfuZBQAovjDM5ZjZBjqXAa9DpcCunGOr6GwPwAPJ%2BzM1Ut38JDb558Zhokh380ZvU6dVGyyQ6uo01E%2BCVY8fnn942fNlfeOGo%2BRa8pJQHkrYtlfrTQnEx2wVRWNQE8LJYbdKwPRMt0EGuGhWhmSNe4na1NW7LXSkAK3csaG6lix6%2Bl%2FnZcsNh66SPxT5Z7fpLBiv%2BkxLFUj%2BhHG%2F9%2Byn3M9t%2BAHW8W8%3D&X-Amz-SignedHeaders=host&x-id=GetObject&X-Amz-Signature=b0943e886864068d4a1772e59190c52548329b4a90ddb44ff8989fa0bd1b75d5)

**Theorem N1 (retraction conjugacy, PROVED).** For `F∘L = id`, a gap in L forces a collision in F. This is `lf_loss`. My Python check on the Diff case gives F(0,1) = F(0,0) = 0. Path dependence of Lift/Forget (L∘F ≠ id) therefore produces exactly a kernel pair. It is not a new kind of obstruction. [ppl-ai-file-upload.s3.amazonaws](https://ppl-ai-file-upload.s3.amazonaws.com/web/direct-files/attachments/56701512/23f2b60b-7d9b-4f76-9472-42fbdae83d42/MinusOneToToe.lean?X-Amz-Algorithm=AWS4-HMAC-SHA256&X-Amz-Checksum-Mode=ENABLED&X-Amz-Credential=ASIA2F3EMEYE74Y53SVV%2F20261219%2Fus-east-1%2Fs3%2Faws4_request&X-Amz-Date=20261219T075315Z&X-Amz-Expires=2228&X-Amz-Security-Token=IQoJb3JpZ2luX2VjEBgaCXVzLWVhc3QtMSJIMEYCIQDhXeS0M6Wph7rTbzmaGBLkiuoXqRTUZdGihJUY2YzLugIhAIkfV%2FLbbTqQtaZUaKPlGGvkmz7LkjzUVLGL54TGO2UuKokFCOD%2F%2F%2F%2F%2F%2F%2F%2F%2F%2FwEQARoMNjk5NzUzMzA5NzA1Igz8SOId%2FbXgkmjW15Qq3QTIzxV7Q1%2FhgUcSWgZgZOJRX7B4Huh3ajQ9EG5IdJw5xgk5%2Fpcf%2F6uMWKcU37GLNd8XGrHXjTz4hcPn5CshFx6VXqBIeLQDKtVJ7doVvXmmvnpLf4Bv%2Bags6nwDVE88uj8I%2FKlBoozSOxVznvIM58dFsVeX1fumudOzHvOoNFC%2B5v9KbgC2mElJj2%2BAixWNWWTdr%2B0hPRAMLcB1fRzjACcHL26cyLkWuJi%2BIIDdetnOOZMu8dippNMVYJPQGhnxNthhkih4hLRF0W0Pzu41v8wUKY4h5Gx6BewURHYNZ3MqyYISHYjcYkwsnOoLOewS%2Fafx0qKwnyYq8ssHZhctxhWKTNDLc%2BjKeErZeGTEbtr444LCjEbAApHlxMOjfUP33Iztlkufyz4dL0oCIPhgc0H2GW9JM1dAg%2Fi6M0bPMcUuUVlN7%2BX7HX6G9J1vAQNGHl0fuPM7%2FzaEUhk0yNaoqAsGKTfSTYgpe9ePZ36oRMUKjilT%2FQF2J0D%2F40kjIzoJVT9EvU8NaF9CFj2roP2aySn7c39%2FnYE27MFwZgT%2B%2Fd%2B1qUgGgWERGW62th5lerYt8HNbjqf7B2z5TlJg9ARMd5jQhjgBHmsTS7QQV04waV0Lu5nhq0Hr6wqT2ATC6K7MbDQgaRjZBlv0JA7Aduc2lrMCpLmte4R6cf26Ms03Uju3UKZD86upBsPkUjfNE0SC%2FOB1G2fqjYR7QiMNXAgqxDeAcSkDgG4poAo8ufaH9JWtVjGFE2BmZdPixXepltK9zjhGrvEvQDe9j11pqBUHxuRcgXQMbCu5EfuZBQAovjDM5ZjZBjqXAa9DpcCunGOr6GwPwAPJ%2BzM1Ut38JDb558Zhokh380ZvU6dVGyyQ6uo01E%2BCVY8fnn942fNlfeOGo%2BRa8pJQHkrYtlfrTQnEx2wVRWNQE8LJYbdKwPRMt0EGuGhWhmSNe4na1NW7LXSkAK3csaG6lix6%2Bl%2FnZcsNh66SPxT5Z7fpLBiv%2BkxLFUj%2BhHG%2F9%2Byn3M9t%2BAHW8W8%3D&X-Amz-SignedHeaders=host&x-id=GetObject&X-Amz-Signature=b0943e886864068d4a1772e59190c52548329b4a90ddb44ff8989fa0bd1b75d5)

**Hypothesis test: Lift, Forget, and an initial inscription**

| Question | Result |
|---|---|
| Is every structural admission a Lift? | Collision-driven Join, gap-driven Adjoin, Diff, Ratio, `Cl` and potentials all fit. PROVED for the listed cases. |
| Is every normalization a Forget? | `Future`, `Diff.norm`, `LocusEq` and the coimage all fit. |
| Does the two-rule calculus suffice? | REFUTED as stated. `lf_no_pair` shows unary Lift/Forget terms cannot build binary pairing  [ppl-ai-file-upload.s3.amazonaws](https://ppl-ai-file-upload.s3.amazonaws.com/web/direct-files/attachments/56701512/23f2b60b-7d9b-4f76-9472-42fbdae83d42/MinusOneToToe.lean?X-Amz-Algorithm=AWS4-HMAC-SHA256&X-Amz-Checksum-Mode=ENABLED&X-Amz-Credential=ASIA2F3EMEYE74Y53SVV%2F20261219%2Fus-east-1%2Fs3%2Faws4_request&X-Amz-Date=20261219T075315Z&X-Amz-Expires=2228&X-Amz-Security-Token=IQoJb3JpZ2luX2VjEBgaCXVzLWVhc3QtMSJIMEYCIQDhXeS0M6Wph7rTbzmaGBLkiuoXqRTUZdGihJUY2YzLugIhAIkfV%2FLbbTqQtaZUaKPlGGvkmz7LkjzUVLGL54TGO2UuKokFCOD%2F%2F%2F%2F%2F%2F%2F%2F%2F%2FwEQARoMNjk5NzUzMzA5NzA1Igz8SOId%2FbXgkmjW15Qq3QTIzxV7Q1%2FhgUcSWgZgZOJRX7B4Huh3ajQ9EG5IdJw5xgk5%2Fpcf%2F6uMWKcU37GLNd8XGrHXjTz4hcPn5CshFx6VXqBIeLQDKtVJ7doVvXmmvnpLf4Bv%2Bags6nwDVE88uj8I%2FKlBoozSOxVznvIM58dFsVeX1fumudOzHvOoNFC%2B5v9KbgC2mElJj2%2BAixWNWWTdr%2B0hPRAMLcB1fRzjACcHL26cyLkWuJi%2BIIDdetnOOZMu8dippNMVYJPQGhnxNthhkih4hLRF0W0Pzu41v8wUKY4h5Gx6BewURHYNZ3MqyYISHYjcYkwsnOoLOewS%2Fafx0qKwnyYq8ssHZhctxhWKTNDLc%2BjKeErZeGTEbtr444LCjEbAApHlxMOjfUP33Iztlkufyz4dL0oCIPhgc0H2GW9JM1dAg%2Fi6M0bPMcUuUVlN7%2BX7HX6G9J1vAQNGHl0fuPM7%2FzaEUhk0yNaoqAsGKTfSTYgpe9ePZ36oRMUKjilT%2FQF2J0D%2F40kjIzoJVT9EvU8NaF9CFj2roP2aySn7c39%2FnYE27MFwZgT%2B%2Fd%2B1qUgGgWERGW62th5lerYt8HNbjqf7B2z5TlJg9ARMd5jQhjgBHmsTS7QQV04waV0Lu5nhq0Hr6wqT2ATC6K7MbDQgaRjZBlv0JA7Aduc2lrMCpLmte4R6cf26Ms03Uju3UKZD86upBsPkUjfNE0SC%2FOB1G2fqjYR7QiMNXAgqxDeAcSkDgG4poAo8ufaH9JWtVjGFE2BmZdPixXepltK9zjhGrvEvQDe9j11pqBUHxuRcgXQMbCu5EfuZBQAovjDM5ZjZBjqXAa9DpcCunGOr6GwPwAPJ%2BzM1Ut38JDb558Zhokh380ZvU6dVGyyQ6uo01E%2BCVY8fnn942fNlfeOGo%2BRa8pJQHkrYtlfrTQnEx2wVRWNQE8LJYbdKwPRMt0EGuGhWhmSNe4na1NW7LXSkAK3csaG6lix6%2Bl%2FnZcsNh66SPxT5Z7fpLBiv%2BkxLFUj%2BhHG%2F9%2Byn3M9t%2BAHW8W8%3D&X-Amz-SignedHeaders=host&x-id=GetObject&X-Amz-Signature=b0943e886864068d4a1772e59190c52548329b4a90ddb44ff8989fa0bd1b75d5). Join (product/pairing) is a third operation. |
| Is Lift/Forget a joint normal form? | Only for the free word algebra, `L^m F^n` (PROVED in file). It is not a normal form for the architecture. |
| Is the initial inscription needed? | Yes, as a point of either d2 or Mark. |

**Termination, confluence and uniqueness**
- Termination holds for finite X and finitely many demands. Join needs at most one step per demand. Partition refinement terminates.
- Termination fails for the demand class "represent every g : A → Y" when Y has a fixed-point-free map. Any lift adding rows regenerates a new diagonal (`diagonal_not_represented` applies to the enlarged A'). So there is no stable presentation (PROVED).
- Confluence holds for independent free admissions, up to isomorphism (PROVED, standard).
- Uniqueness of minimal reports fails. Take X = Bool², columns x, y and x⊕y, and demand x⊕y. Then {x⊕y} and {x, y} are both inclusion-minimal sufficient reports. Two incomparable minimal signatures exist (CHECKED by inspection).

**Primitive elimination**

| Primitive | Eliminable? | Evidence |
|---|---|---|
| Tok, Glue | Yes, replaced by loci. | Representation theorem (PROVED in file) |
| Role (orientation) | No, but only as a Z/2-torsor. | `single_role` ablation; `symmetric_apartness_refuted` |
| Polarity | No. | `ablation_no_polarity`: Unit codomain gives no diagonal |
| Role merged into Polarity | OPEN | Countermodel: `singleWitness` has a hit without an exhibited converse miss. Merging would assert one. |
| Mark | No, ASSUMED. | `premark_possible` is an iff with Nonempty S. Nothing generates the point. |
| Distinction, mark, gluing, context, composition | Distinction is Σ. Context is a choice of report columns. | Not separately primitive |
| Demand, witness | Not eliminable; they are the objects. | |
| Residual | Not eliminable: collision and gap are the residuals. | |
| Composition | Needed for the factoring equation d∘π. | |

## 4. Reconstruction and new mathematics

Original structural assumptions are folded into the second column, and "Admissions/demands" combines two requested columns. Statuses refer to the reconstruction argument, not to Lean.

| Original declaration | CG expression | Admissions / demands | Argument | Lost | Status |
|---|---|---|---|---|---|
| `premark_representation`, `no_anonymous_choice` | Yoneda: a natural reading is a projection | Point of S (ASSUMED) | Natural reading = evaluation at `r S id`. Needs a point. | Nothing | PROVED in file |
| `confrontation_representation_unique` | (V, Hit, Miss) up to iso | Glue = equality of endpoints | Canonical presentation ≅ any reduced one | Token count | PROVED in file |
| `confrontation_lawvere_missing_image` | Gap witness via free involution | Coherence, `SelfPairing` | Diagonal row must differ from itself | Nothing | PROVED in file |
| `bit_confrontation_obstruction_iff_kernelO` | Collision in a 3-valued matrix | Bool-valued π, q only | Profile collision with exclusive hit/miss = kernel pair | Non-Bool demands | PROVED in file, limited scope |
| `counting_obstruction_at_stage` | Pigeonhole collision | n glyphs, n+1 demands | `fin_pigeonhole`, a pure collision | Nothing | PROVED in file |
| `product_loss` | Collision of additive report vs product readout | Concrete numbers | `O_blocks_factors` on (1,0,0), (0,1,1) | Nothing | PROVED in file |
| `merge_feasible` | Nerode quotient | Step function | Largest congruence refining q | Nothing | PROVED in file |
| `d2_initial`, `s2_no_hom_to_d2` | Walking arrow; S2 is its Σ-symmetrization | Bool carrier | Hom(d2, T) ≅ edges of T | Nothing | PROVED in file |
| `cotrans_schema_iff_wlem` | Cotransitivity over all observers costs WLEM | 3-point observer `wlemView` | Schema on all observers ⇔ LEM | Nothing | PROVED in file |
| `lf_all_models` | Free monoid mod F∘L = id | `L^m F^n` | NF complete and sound | Pairing | PROVED in file |
| Tally → Diff → Ratio | Group completion, then localization | Obstructions x+1=0, 2x=1 | Cross-sum, then cross-product quotient | Nothing | PROVED in file |
| `equal_support_separates_exact_and_nonexact` | Additive structure beyond support | Z/3 values | Same support, different class | Nothing | PROVED in file |
| `lggr_three_patch_all_green_global_red` | Local tally 0, global I = 6 | Hand-coded `patchDefect` | Arithmetic check | The defect is stipulated | ASSUMED model |
| `relativistic_path_reunion` | Additive functional with nonzero holonomy | Lorentz signature, 3-4-5 | 10 ≠ 6 | Metric is chosen | ASSUMED model |
| `ends_blocks_hilbert_hosts` | Pigeonhole on an assumed host | `NatIndexed` host type | |X| = 2 cannot inject ℕ | See below | Vacuous |

**Transitions: where new mathematics enters**
- Empty → Mark: a point is assumed. This is the only creative step, and nothing generates it.
- Mark → oriented confrontation: a second locus and the torsor Σ. This is forced only relative to the demand "asymmetric cut", via the single-role ablation.
- Confrontation → recovered loci: equality (`LocusEq`), openly priced.
- Recovered loci → projection obstruction: a demand column and a profile.
- Projection obstruction → refinement: Join, with universality proved.
- Refinement → stable observational structure: iteration over input words, giving a coalgebraic quotient. This is standard.
- Tally → signed difference: quotient by cross-sum.
- Signed difference → ratio: quotient by cross-product. Both are one construction, calculus of fractions, applied to different operations.
- Incidence → additive exactness: a group of values (Z/3). New content is additive inverses.
- Local adequacy → global obstruction: aggregation across patches, with the cochain stipulated by hand.
- Finite algebraic control → physical representation: the data-bearing `Obligation`, with no derivation.

## 5. Theorems, countermodels and the physics boundary

**Strongest results the evidence supports**

1. Dichotomy (PROVED, standard). Any factoring demand fails by collision, gap, or both, and the file's own countermodels realize each case independently.
2. Retraction conjugacy (PROVED, standard). A gap in L forces a collision in F, which is `lf_loss`.
3. Restricted normal form (PROVED, standard). Over finite presentations with finitely many demands, minimal sufficient reports are the demand coimage (universal, unique up to isomorphism). Minimal sub-column choices can be non-unique, as the XOR example shows.
4. Impossibility (PROVED, standard). No stable lift sequence exists for the class "represent all g : A → Y" with a fixed-point-free map on Y, by Cantor/Lawvere.
5. Undecidability (PROVED, standard reduction). For general step functions, deciding whether a demand factors, i.e. whether two states are `Future`-equivalent, is undecidable. A Turing-machine step with q = halted reduces from halting.
6. Fractions unification (PROVED for the listed cases, CONJECTURE as a universal law). Diff and Ratio are calculus-of-fractions admissions. Whether every admission fits is OPEN.

**Smallest decisive countermodels**

| Model | What it refutes |
|---|---|
| Empty source (`emptyReport`) | "Obstruction ⇔ kernel pair" (a gap without collision) |
| `clashingSystem` | Raw collision without exclusivity |
| `singleWitness` | Symmetric apartness |
| g3 on three points | Transitivity; `cotrans_auto_on_two` shows two points never suffice |
| Bool, x⊕y | Unique minimal report |
| Two-point `Bool` | A swap-invariant natural reader |
| Same kernel, different image (d0N vs 2·d0N) | "Demand-factoring determines the image" |

**Physics boundary (A forced / B one realization / C independent assumption)**

| Item | Class | Reason |
|---|---|---|
| Path-dependence of an additive clock | A | Demand "single clock" fails when the holonomy is nonzero. |
| Lorentz signature, 3-4-5 | C | Chosen. |
| Contextuality (no global section) | A for the structure, C for the numbers | See CHSH check below. |
| Noncommutativity | B | See shear check below. |
| Phase/sign | B or C | `oddLoop : Bool` is an input to `Defect`, not derived. |
| Composition of systems | OPEN | No tensor product of systems in the file. |
| Probability | C | No measure anywhere in the file. |
| Finite quantum representation | C | `ends_blocks_hilbert_hosts` is vacuous. |

Computational checks (CHECKED):
- The file's scaled CHSH table (20, 20, 20, −10 at scale 25) gives S = 2.8. Local deterministic assignments reach at most 2, which scales to 50. The classical bound 50 is stated in the file but, as far as I read, not proved there.
- Under the standard reading as zero-marginal correlators, the Tsirelson–Landau condition fails. The sum of arcsines is 3.1934, which exceeds π. The table is therefore not quantum-realizable, even though S = 2.8 sits below the Tsirelson value 2.828.
- The −80 in `to_e_controls` is elapsed × excess = 4 × 20, up to sign. It is the commutator of a horizontal and a vertical integer shear. Two horizontal shears with the same numbers commute, giving (0,0). So noncommutativity depends on choosing different shear directions for the two defects.
- XZ = −ZX is realized in D4 ⊂ GL2(ℤ). It reflects a nontrivial Z/2 central extension, and many models share that structure.
- The Z3 "cohomology" is a holonomy sum. Exact and closed cochains coincide (9 = 9), so no closed-but-nonexact class appears. The nonexact witnesses are failures of closedness. A genuine H¹ needs the unfilled cycle, which the file does not use.
- The `Ends` theorem blocks a host defined as an injection ℕ → X. A 2-element carrier fails by pigeonhole. A qubit's basis is Fin 2-indexed, not ℕ-indexed. The theorem therefore blocks a strawman and says nothing about finite quantum representations.

Everything the file derives before empirical assumptions is combinatorial: dependency, collision, gap, closure, quotient and fraction constructions. Everything specific to physics (the metric, the 50 bound, the odd-loop input, the shear directions, the choice of a Z/2 extension) enters as stipulation.

**Irreducible admissions**
- A point (Mark).
- The Z/2-torsor Σ, which appears in at least two independent copies (orientation and polarity).
- Equality or quotient of loci.
- Join (pairing).
- At least one Adjoin per demand type.
- The classical or Markov-strength step in ¬Factors ⇒ KernelO.
- Numeric stipulations in the TOE section.

**Implications for Aleph IR and the Omega Engine.** I have no definition of either beyond the vocabulary in this file, so these hold for any engine that consumes these artifacts.
- Type every obstruction as a collision or a gap, and tag the admission as Join, Adjoin or Quotient.
- Record the logic strength used (LEM, Markov, none) in the admission contract, as the WLEM/DNE price theorems already do.
- Keep the stipulated numerics (50, 3-4-5, `oddLoop`) in a separate "assumed model" lane. Do not report them under the same status as the combinatorial theorems.
- Treat `Future` and Nerode refinement as decidable only for finite X. The general case is undecidable.

All four items are worked below. Two come out as sharper theorems with exact scope, one is refuted as stated, and one is a concrete example you can lift into Lean. The finite computations were run in Python (CHECKED). Nothing was compiled in Lean.

## 1. A reflection law for admissions

The file's admissions are not all fractions. A fractions-only law is false, because the partition join and the least closure are not inverse-adjoining. What does cover them is a reflection law, and fractions is its algebraic special case.

Law R (PROVED, standard). An admission is the unit of a reflection. Given a demand, let 𝒮 be the full subcategory of presentations where the demand is solved. If 𝒮 is reflective, the admission is the reflector's unit. It is the universal arrow into 𝒮, so every other solution factors uniquely through it.

| Admission in the file | Solved class 𝒮 | Reflector | Status |
|---|---|---|---|
| Tally → Diff | monoids where 1 is invertible | group completion (fractions) | PROVED |
| Diff → Ratio | rings where 2 is invertible | localization (fractions) | PROVED |
| `Joint` (refinement) | partitions finer than ker(need) | join in the partition lattice | PROVED |
| `LocusEq` | equivalence relations | least equivalence containing Glue | PROVED |
| `Cl` | models of the rules | least closure (initial model) | PROVED |
| `PartialSection` refusal | pointed sets | free pointed set, `Option` | PROVED |
| `Mark` | pointed sets | `Option Empty = Unit` | PROVED |
| Potential for ω | cochains that are exact | free primitive, or covering space | PROVED |
| Lawvere "represent every g" | rows representing all g | no reflector exists | REFUTED as an admission law |

Three consequences:

- **Mark is generated, but the demand is not.** Mark is the free solution to the demand "a natural reader exists", via `premark_possible`. What stays assumed is the demand, not the point.
- **Least versus greatest.** Lift-type admissions are least fixed points: `LocusEq` and `cl_least`. The Forget-type normalization is a greatest one: `future_largest` gives the largest congruence inside ker(q). This μ/ν split is the cleanest statement of the Lift/Forget duality I found. [ppl-ai-file-upload.s3.amazonaws](https://ppl-ai-file-upload.s3.amazonaws.com/web/direct-files/attachments/56701512/23f2b60b-7d9b-4f76-9472-42fbdae83d42/MinusOneToToe.lean?X-Amz-Algorithm=AWS4-HMAC-SHA256&X-Amz-Checksum-Mode=ENABLED&X-Amz-Credential=ASIA2F3EMEYEWNBXKAOM%2F20261219%2Fus-east-1%2Fs3%2Faws4_request&X-Amz-Date=20261219T080042Z&X-Amz-Expires=1781&X-Amz-Security-Token=IQoJb3JpZ2luX2VjEBgaCXVzLWVhc3QtMSJHMEUCIQDrQVk9GtNLHgYoW2XA3sf2dQ9XOQti%2FwvkkBEy3cjNnwIgM7JTl8jLv6cWgOHSeVgAUuXodEs%2FWnMzQDxCVOw3Mn4qiQUI4P%2F%2F%2F%2F%2F%2F%2F%2F%2F%2FARABGgw2OTk3NTMzMDk3MDUiDLTnEX0RjQFfxATVfCrdBJ7iO8wsmyEHtlDrhNgPn0IUJtzVfqdIG3U04XprW96J3F%2FGsK2njeQsx0ZiYC79euDygAhDMXSuuDGrFRbXM4a2n76tYHMXEvjQtgUZQkHfAEQzeKS48UY7VpIda945Zf7B7GTy8Pl2G8jTlW%2F8aOegoW1lLZ4qzeCQuw6LPgoBDd6jZPkpmyrEqd5K3Em%2BTTSNx78DmlQiau5Mf3OIenol8VKeL%2FZgDIlJkrCfkXV4UaGkokd5GdK1mQZvuh6vpotwhe3NIL90J0DhYGpvFvETHE4p4InRdLfZwvDzzp4%2BAfqR6I7GNcmWBsC9wq2lz17EA%2FXF62hEZnHT3enme6o3lliGnNtp4dhgXLih0eYYCxQhxVAlB7bzYYrXKffzwYlFdjIJp6sFFpwVw%2FU02UhLjQTSE42XI%2BVqpNGV5j2aEILnuFEJd4xMCdgj5I7FV02DEnMUpzkG1mpDdeOY2jKlnWDMXkQNkcIvTuwuBSRiqtXDnw8%2FOmeIccwhwMCBwmPKSBByWWwfhbTYUYCTrmhSnjPDth2kNLv%2BO0SNrx77mPqlnxE5qEQxvtKPfg8vXEj4%2BdF0%2BxveUfyjB9rAHSjC6z4c%2F1U9Im4e5ffwiAB8d5TlpcVyKbKOzyRnHFTo3JdgS0vwi%2F8W%2FFJm3x6yBKXPDbPpqkcQeRq3THOE9K091yoMoYb%2BZCRcKN9QUFR2pguM3p%2FwD845HfCajSJIvTcZfT0IvX6AMyEI9t00tPHojveJvoyByRJD5R87YcLroiniA2E69FfOPhUMkkvNo3om%2BvN9BqS9hBtwWaH5MMzlmNkGOpgBELXAIxIx%2BebBXGch3K%2Fa%2BxedADqlRKRyO6iuacM5oov1xJaPgJIuAn3Q72ZjeYEiUjg2%2FVQqpDuzgBGmEYBwrjp%2FXi4XeeGTansJdIu%2BdT3N2zRJqTzRV%2B90TmnY6BK5MPxhn33OFDkWAPE%2BK%2BUuBpyruAQToIKaHP1u4KmvugyDsvlIVRPa6pDkcC1dGoHpi%2BaLLEWOtNM%3D&X-Amz-SignedHeaders=host&x-id=GetObject&X-Amz-Signature=eab1c7cbfb70c2c2d7b9f144931442d135a3a30a09ce3cc237d9241614e58182)
- **Fractions need a side condition.** For commutative monoids, the cross-relation without an existential witness, as in `Diff.same` and `Ratio.same`, is correct only in the cancellative case. I enumerated all 105 commutative monoid tables with identity of order 2 to 4. In every one, the plain cross-sum relation is transitive if and only if the monoid is cancellative. In every one, the map into the group completion is injective if and only if the monoid is cancellative. By hand: localizing ℤ/6 at 2 sends 3 to 0, since 2·3 = 0.

The last point links to Forget. A lift that is not injective makes F∘L = id impossible, so a non-conservative admission is exactly a new collision. This sharpens `lf_loss` and refines my earlier retraction-conjugacy theorem: the retraction exists exactly when the admission is conservative. OPEN: whether every admission in a larger architecture is reflective.

## 2. Merging Role into Polarity: refuted, with an exact boundary

REFUTED. The skew merge asserts that a hit from a to d forces a miss from d to a. On 3 loci there are 729 partial incidences. Only 27 satisfy the skew condition (CHECKED).

Neither `singleWitness` nor `g3` survives:
- `singleWitness` has an exhibited hit and no converse. It is not skew.
- `g3` has miss(0,1), miss(1,2) and hit(0,2). It is not skew either. It is not bipartite, which is what `g3_not_rolePreserving` records. [ppl-ai-file-upload.s3.amazonaws](https://ppl-ai-file-upload.s3.amazonaws.com/web/direct-files/attachments/56701512/23f2b60b-7d9b-4f76-9472-42fbdae83d42/MinusOneToToe.lean?X-Amz-Algorithm=AWS4-HMAC-SHA256&X-Amz-Checksum-Mode=ENABLED&X-Amz-Credential=ASIA2F3EMEYEWNBXKAOM%2F20261219%2Fus-east-1%2Fs3%2Faws4_request&X-Amz-Date=20261219T080042Z&X-Amz-Expires=1781&X-Amz-Security-Token=IQoJb3JpZ2luX2VjEBgaCXVzLWVhc3QtMSJHMEUCIQDrQVk9GtNLHgYoW2XA3sf2dQ9XOQti%2FwvkkBEy3cjNnwIgM7JTl8jLv6cWgOHSeVgAUuXodEs%2FWnMzQDxCVOw3Mn4qiQUI4P%2F%2F%2F%2F%2F%2F%2F%2F%2F%2FARABGgw2OTk3NTMzMDk3MDUiDLTnEX0RjQFfxATVfCrdBJ7iO8wsmyEHtlDrhNgPn0IUJtzVfqdIG3U04XprW96J3F%2FGsK2njeQsx0ZiYC79euDygAhDMXSuuDGrFRbXM4a2n76tYHMXEvjQtgUZQkHfAEQzeKS48UY7VpIda945Zf7B7GTy8Pl2G8jTlW%2F8aOegoW1lLZ4qzeCQuw6LPgoBDd6jZPkpmyrEqd5K3Em%2BTTSNx78DmlQiau5Mf3OIenol8VKeL%2FZgDIlJkrCfkXV4UaGkokd5GdK1mQZvuh6vpotwhe3NIL90J0DhYGpvFvETHE4p4InRdLfZwvDzzp4%2BAfqR6I7GNcmWBsC9wq2lz17EA%2FXF62hEZnHT3enme6o3lliGnNtp4dhgXLih0eYYCxQhxVAlB7bzYYrXKffzwYlFdjIJp6sFFpwVw%2FU02UhLjQTSE42XI%2BVqpNGV5j2aEILnuFEJd4xMCdgj5I7FV02DEnMUpzkG1mpDdeOY2jKlnWDMXkQNkcIvTuwuBSRiqtXDnw8%2FOmeIccwhwMCBwmPKSBByWWwfhbTYUYCTrmhSnjPDth2kNLv%2BO0SNrx77mPqlnxE5qEQxvtKPfg8vXEj4%2BdF0%2BxveUfyjB9rAHSjC6z4c%2F1U9Im4e5ffwiAB8d5TlpcVyKbKOzyRnHFTo3JdgS0vwi%2F8W%2FFJm3x6yBKXPDbPpqkcQeRq3THOE9K091yoMoYb%2BZCRcKN9QUFR2pguM3p%2FwD845HfCajSJIvTcZfT0IvX6AMyEI9t00tPHojveJvoyByRJD5R87YcLroiniA2E69FfOPhUMkkvNo3om%2BvN9BqS9hBtwWaH5MMzlmNkGOpgBELXAIxIx%2BebBXGch3K%2Fa%2BxedADqlRKRyO6iuacM5oov1xJaPgJIuAn3Q72ZjeYEiUjg2%2FVQqpDuzgBGmEYBwrjp%2FXi4XeeGTansJdIu%2BdT3N2zRJqTzRV%2B90TmnY6BK5MPxhn33OFDkWAPE%2BK%2BUuBpyruAQToIKaHP1u4KmvugyDsvlIVRPa6pDkcC1dGoHpi%2BaLLEWOtNM%3D&X-Amz-SignedHeaders=host&x-id=GetObject&X-Amz-Signature=eab1c7cbfb70c2c2d7b9f144931442d135a3a30a09ce3cc237d9241614e58182)

Role is eliminable exactly on bipartite systems, where no locus is both source and target. In that case, replace each locus by a source copy and a target copy, so Role becomes the copy index. This works for exactly 37 of the 729 incidences on 3 loci (CHECKED), and it covers `bitConfrontation`  (PROVED by construction). Role is irreducible exactly where chaining occurs, meaning one locus is both admitted and demanded. That is also where non-transitivity lives. [ppl-ai-file-upload.s3.amazonaws](https://ppl-ai-file-upload.s3.amazonaws.com/web/direct-files/attachments/56701512/23f2b60b-7d9b-4f76-9472-42fbdae83d42/MinusOneToToe.lean?X-Amz-Algorithm=AWS4-HMAC-SHA256&X-Amz-Checksum-Mode=ENABLED&X-Amz-Credential=ASIA2F3EMEYEWNBXKAOM%2F20261219%2Fus-east-1%2Fs3%2Faws4_request&X-Amz-Date=20261219T080042Z&X-Amz-Expires=1781&X-Amz-Security-Token=IQoJb3JpZ2luX2VjEBgaCXVzLWVhc3QtMSJHMEUCIQDrQVk9GtNLHgYoW2XA3sf2dQ9XOQti%2FwvkkBEy3cjNnwIgM7JTl8jLv6cWgOHSeVgAUuXodEs%2FWnMzQDxCVOw3Mn4qiQUI4P%2F%2F%2F%2F%2F%2F%2F%2F%2F%2FARABGgw2OTk3NTMzMDk3MDUiDLTnEX0RjQFfxATVfCrdBJ7iO8wsmyEHtlDrhNgPn0IUJtzVfqdIG3U04XprW96J3F%2FGsK2njeQsx0ZiYC79euDygAhDMXSuuDGrFRbXM4a2n76tYHMXEvjQtgUZQkHfAEQzeKS48UY7VpIda945Zf7B7GTy8Pl2G8jTlW%2F8aOegoW1lLZ4qzeCQuw6LPgoBDd6jZPkpmyrEqd5K3Em%2BTTSNx78DmlQiau5Mf3OIenol8VKeL%2FZgDIlJkrCfkXV4UaGkokd5GdK1mQZvuh6vpotwhe3NIL90J0DhYGpvFvETHE4p4InRdLfZwvDzzp4%2BAfqR6I7GNcmWBsC9wq2lz17EA%2FXF62hEZnHT3enme6o3lliGnNtp4dhgXLih0eYYCxQhxVAlB7bzYYrXKffzwYlFdjIJp6sFFpwVw%2FU02UhLjQTSE42XI%2BVqpNGV5j2aEILnuFEJd4xMCdgj5I7FV02DEnMUpzkG1mpDdeOY2jKlnWDMXkQNkcIvTuwuBSRiqtXDnw8%2FOmeIccwhwMCBwmPKSBByWWwfhbTYUYCTrmhSnjPDth2kNLv%2BO0SNrx77mPqlnxE5qEQxvtKPfg8vXEj4%2BdF0%2BxveUfyjB9rAHSjC6z4c%2F1U9Im4e5ffwiAB8d5TlpcVyKbKOzyRnHFTo3JdgS0vwi%2F8W%2FFJm3x6yBKXPDbPpqkcQeRq3THOE9K091yoMoYb%2BZCRcKN9QUFR2pguM3p%2FwD845HfCajSJIvTcZfT0IvX6AMyEI9t00tPHojveJvoyByRJD5R87YcLroiniA2E69FfOPhUMkkvNo3om%2BvN9BqS9hBtwWaH5MMzlmNkGOpgBELXAIxIx%2BebBXGch3K%2Fa%2BxedADqlRKRyO6iuacM5oov1xJaPgJIuAn3Q72ZjeYEiUjg2%2FVQqpDuzgBGmEYBwrjp%2FXi4XeeGTansJdIu%2BdT3N2zRJqTzRV%2B90TmnY6BK5MPxhn33OFDkWAPE%2BK%2BUuBpyruAQToIKaHP1u4KmvugyDsvlIVRPa6pDkcC1dGoHpi%2BaLLEWOtNM%3D&X-Amz-SignedHeaders=host&x-id=GetObject&X-Amz-Signature=eab1c7cbfb70c2c2d7b9f144931442d135a3a30a09ce3cc237d9241614e58182)

Converse and complement are two commuting involutions. Skew restriction takes the fixed points of their composite. Quotienting by that composite instead would identify hit(a→d) with miss(d→a), which changes the open-world meaning. Polarity also cannot be dropped, by `ablation_no_polarity`. The two torsors stay independent.

## 3. Composition of systems

The file has no composition of systems beyond the abstract `PointedMagmoidalDiag`. In CG, the composite of two systems with projections p₁, p₂ is Cartesian when the pair (p₁, p₂) is injective.

- C1 (PROVED, standard). Cartesian composition creates no new collision. Local reports determine the joint.
- C2 (PROVED). A composite is non-Cartesian exactly when `KernelO((p₁, p₂), id)` has a witness. This is the same collision shape as before, now across components.
- C3 (PROVED, standard, Fox's theorem). A symmetric monoidal category is Cartesian exactly when the diagonal is natural for all morphisms. The file's `diag_pt_nat` assumes naturality only for points. That is a weakening in the non-Cartesian direction, in the same spirit as no-cloning. [ppl-ai-file-upload.s3.amazonaws](https://ppl-ai-file-upload.s3.amazonaws.com/web/direct-files/attachments/56701512/23f2b60b-7d9b-4f76-9472-42fbdae83d42/MinusOneToToe.lean?X-Amz-Algorithm=AWS4-HMAC-SHA256&X-Amz-Checksum-Mode=ENABLED&X-Amz-Credential=ASIA2F3EMEYEWNBXKAOM%2F20261219%2Fus-east-1%2Fs3%2Faws4_request&X-Amz-Date=20261219T080042Z&X-Amz-Expires=1781&X-Amz-Security-Token=IQoJb3JpZ2luX2VjEBgaCXVzLWVhc3QtMSJHMEUCIQDrQVk9GtNLHgYoW2XA3sf2dQ9XOQti%2FwvkkBEy3cjNnwIgM7JTl8jLv6cWgOHSeVgAUuXodEs%2FWnMzQDxCVOw3Mn4qiQUI4P%2F%2F%2F%2F%2F%2F%2F%2F%2F%2FARABGgw2OTk3NTMzMDk3MDUiDLTnEX0RjQFfxATVfCrdBJ7iO8wsmyEHtlDrhNgPn0IUJtzVfqdIG3U04XprW96J3F%2FGsK2njeQsx0ZiYC79euDygAhDMXSuuDGrFRbXM4a2n76tYHMXEvjQtgUZQkHfAEQzeKS48UY7VpIda945Zf7B7GTy8Pl2G8jTlW%2F8aOegoW1lLZ4qzeCQuw6LPgoBDd6jZPkpmyrEqd5K3Em%2BTTSNx78DmlQiau5Mf3OIenol8VKeL%2FZgDIlJkrCfkXV4UaGkokd5GdK1mQZvuh6vpotwhe3NIL90J0DhYGpvFvETHE4p4InRdLfZwvDzzp4%2BAfqR6I7GNcmWBsC9wq2lz17EA%2FXF62hEZnHT3enme6o3lliGnNtp4dhgXLih0eYYCxQhxVAlB7bzYYrXKffzwYlFdjIJp6sFFpwVw%2FU02UhLjQTSE42XI%2BVqpNGV5j2aEILnuFEJd4xMCdgj5I7FV02DEnMUpzkG1mpDdeOY2jKlnWDMXkQNkcIvTuwuBSRiqtXDnw8%2FOmeIccwhwMCBwmPKSBByWWwfhbTYUYCTrmhSnjPDth2kNLv%2BO0SNrx77mPqlnxE5qEQxvtKPfg8vXEj4%2BdF0%2BxveUfyjB9rAHSjC6z4c%2F1U9Im4e5ffwiAB8d5TlpcVyKbKOzyRnHFTo3JdgS0vwi%2F8W%2FFJm3x6yBKXPDbPpqkcQeRq3THOE9K091yoMoYb%2BZCRcKN9QUFR2pguM3p%2FwD845HfCajSJIvTcZfT0IvX6AMyEI9t00tPHojveJvoyByRJD5R87YcLroiniA2E69FfOPhUMkkvNo3om%2BvN9BqS9hBtwWaH5MMzlmNkGOpgBELXAIxIx%2BebBXGch3K%2Fa%2BxedADqlRKRyO6iuacM5oov1xJaPgJIuAn3Q72ZjeYEiUjg2%2FVQqpDuzgBGmEYBwrjp%2FXi4XeeGTansJdIu%2BdT3N2zRJqTzRV%2B90TmnY6BK5MPxhn33OFDkWAPE%2BK%2BUuBpyruAQToIKaHP1u4KmvugyDsvlIVRPa6pDkcC1dGoHpi%2BaLLEWOtNM%3D&X-Amz-SignedHeaders=host&x-id=GetObject&X-Amz-Signature=eab1c7cbfb70c2c2d7b9f144931442d135a3a30a09ce3cc237d9241614e58182)

CHECKED, finite computation. Take the two-party binary no-signalling polytope: 16 local vertices plus 8 PR vertices. The PR box has the same single-party marginals as the uniform product box. Its CHSH correlators are (1,1,1,−1) against (0,0,0,0). So marginals do not determine the joint, which is a collision across a non-Cartesian composite. This is also the file's `hiddenSuffix` loss class. [ppl-ai-file-upload.s3.amazonaws](https://ppl-ai-file-upload.s3.amazonaws.com/web/direct-files/attachments/56701512/23f2b60b-7d9b-4f76-9472-42fbdae83d42/MinusOneToToe.lean?X-Amz-Algorithm=AWS4-HMAC-SHA256&X-Amz-Checksum-Mode=ENABLED&X-Amz-Credential=ASIA2F3EMEYEWNBXKAOM%2F20261219%2Fus-east-1%2Fs3%2Faws4_request&X-Amz-Date=20261219T080042Z&X-Amz-Expires=1781&X-Amz-Security-Token=IQoJb3JpZ2luX2VjEBgaCXVzLWVhc3QtMSJHMEUCIQDrQVk9GtNLHgYoW2XA3sf2dQ9XOQti%2FwvkkBEy3cjNnwIgM7JTl8jLv6cWgOHSeVgAUuXodEs%2FWnMzQDxCVOw3Mn4qiQUI4P%2F%2F%2F%2F%2F%2F%2F%2F%2F%2FARABGgw2OTk3NTMzMDk3MDUiDLTnEX0RjQFfxATVfCrdBJ7iO8wsmyEHtlDrhNgPn0IUJtzVfqdIG3U04XprW96J3F%2FGsK2njeQsx0ZiYC79euDygAhDMXSuuDGrFRbXM4a2n76tYHMXEvjQtgUZQkHfAEQzeKS48UY7VpIda945Zf7B7GTy8Pl2G8jTlW%2F8aOegoW1lLZ4qzeCQuw6LPgoBDd6jZPkpmyrEqd5K3Em%2BTTSNx78DmlQiau5Mf3OIenol8VKeL%2FZgDIlJkrCfkXV4UaGkokd5GdK1mQZvuh6vpotwhe3NIL90J0DhYGpvFvETHE4p4InRdLfZwvDzzp4%2BAfqR6I7GNcmWBsC9wq2lz17EA%2FXF62hEZnHT3enme6o3lliGnNtp4dhgXLih0eYYCxQhxVAlB7bzYYrXKffzwYlFdjIJp6sFFpwVw%2FU02UhLjQTSE42XI%2BVqpNGV5j2aEILnuFEJd4xMCdgj5I7FV02DEnMUpzkG1mpDdeOY2jKlnWDMXkQNkcIvTuwuBSRiqtXDnw8%2FOmeIccwhwMCBwmPKSBByWWwfhbTYUYCTrmhSnjPDth2kNLv%2BO0SNrx77mPqlnxE5qEQxvtKPfg8vXEj4%2BdF0%2BxveUfyjB9rAHSjC6z4c%2F1U9Im4e5ffwiAB8d5TlpcVyKbKOzyRnHFTo3JdgS0vwi%2F8W%2FFJm3x6yBKXPDbPpqkcQeRq3THOE9K091yoMoYb%2BZCRcKN9QUFR2pguM3p%2FwD845HfCajSJIvTcZfT0IvX6AMyEI9t00tPHojveJvoyByRJD5R87YcLroiniA2E69FfOPhUMkkvNo3om%2BvN9BqS9hBtwWaH5MMzlmNkGOpgBELXAIxIx%2BebBXGch3K%2Fa%2BxedADqlRKRyO6iuacM5oov1xJaPgJIuAn3Q72ZjeYEiUjg2%2FVQqpDuzgBGmEYBwrjp%2FXi4XeeGTansJdIu%2BdT3N2zRJqTzRV%2B90TmnY6BK5MPxhn33OFDkWAPE%2BK%2BUuBpyruAQToIKaHP1u4KmvugyDsvlIVRPa6pDkcC1dGoHpi%2BaLLEWOtNM%3D&X-Amz-SignedHeaders=host&x-id=GetObject&X-Amz-Signature=eab1c7cbfb70c2c2d7b9f144931442d135a3a30a09ce3cc237d9241614e58182)

The file's own TOE sample table gives CHSH value 2.8 at correlators (0.8, 0.8, 0.8, −0.4). An LP decomposition shows it is a mixture of 0.4 PR plus 0.6 local, and 0.4 is the minimum PR weight. Combined with my earlier Landau check (3.1934 > π), the sample lives in the no-signalling polytope but outside the quantum set. Composition in the file's example is therefore no-signalling composition, not quantum. In my A/B/C classes, that is B at best.

## 4. A genuine closed-but-nonexact class

The file's Z3 complex is a filled triangle. There, exact equals closed (9 = 9, CHECKED earlier), so no cohomology appears. A minimal repair keeps the file's filled triangle and attaches a hollow one.

The complex has vertices 0 to 4. The filled triangle is (0,1,2). A hollow triangle sits on (2,3,4). That gives 5 vertices, 6 edges and 1 face. Define ω as 1 on the edge (2,3) and 0 elsewhere. Over Z3, enumerating all cochains gives:
- 81 exact cochains.
- 243 closed cochains.
- Ratio of closed to exact: 3.

So H¹ ≅ ℤ/3 (CHECKED). ω is closed, because the filled face sums to zero. ω is nonexact. Any f with d₀f = ω would force the holonomy around the hollow loop to telescope to 0, but it equals 1. That is genuinely "local green, global red". The hand proof is short, so porting to Lean should be straightforward. I have not attempted it.

Two further checks, both CHECKED by rank computations:
- A 6-vertex triangulated annulus has H¹ of dimension 1 over Z2, Z3 and Z5.
- The 6-vertex triangulation of the real projective plane has H¹ of dimension 1 over Z2 and 0 over Z3 and Z5.

Coefficients matter. A Z3-valued `omegaNonExact` cannot detect a sign defect that lives in Z2 coefficients. That supports treating the file's odd-loop bit as a Z2 holonomy, so the Z2 class is the right home for the sign.

The admission picture is also informative. Filling the hollow triangle with a 2-cell does not remove the obstruction. It turns the global failure into a local one, because ω is no longer closed after filling. Passing to a covering space makes ω exact but records monodromy. In both cases, the obstruction is relocated or recorded, never deleted. This is the Lift side of the same collision/gap picture.

OPEN: contextuality as the Z2 class of the measurement nerve fits this exactly, and it is standard in the contextuality literature. I have not derived it from the file's own definitions, so I leave it as a connection, not a theorem.

## 5. What changes in the earlier results

- The two-rule claim is now sharper. Lift is a reflector, Forget is a coreflection (the μ/ν split), and Join is a reflector in the partition lattice. That is three kinds of operation in the file, grouped as two directions.
- Mark is no longer a bare assumption. It is a free solution. Only the demand for a reading is assumed.
- Role is irreducible only for chained systems. The One bridge does not need it.
- The file's physical sample is no-signalling and outside the quantum set. That should be flagged wherever "finite quantum representation" is claimed.
- A genuine H¹ example now exists for the file's own filled triangle, with a transparent proof.

Still open: the Lean port of the wedge example, a general reflection-existence criterion beyond Horn and equational classes, and any account of composition that is both Cartesian-breaking and quantum-realizable.
---

## 10. Next Research Targets

Ordered strictly by mathematical dependency and foundational value (maximum five):

### Target 1: Exact Constructive Price of Factoring Failure ($\neg\mathrm{Factors} \Rightarrow \mathrm{KernelO}$)
* **Exact mathematical question**: Over `Init` (intuitionistic type theory without `Classical.choice`, `propext`, `funext`), assuming $\pi: X \to R$ is surjective and $Q$ has decidable equality, what exact non-constructive principle (e.g., Markov's principle, `WLPO`, `LPO`, `WLEM`, `LEM`) is equivalent to the schema $\forall \pi, \mathrm{need},\; \neg\mathrm{Factors}(\pi, \mathrm{need}) \to \exists a, b,\; \mathrm{KernelO}(\pi, \mathrm{need}, a, b)$ as a function of domain class ($X$ finite, countable $\mathbb{N}$, or arbitrary `Type`)?
* **Why it remains unresolved**: The file proves only `O_blocks_factors` ($\mathrm{KernelO} \implies \neg\mathrm{Factors}$) and an empty-source gap counterexample; no converse price theorem exists.
* **Smallest decisive theorem or countermodel**: Prove decidability/existence constructively for finite decidable $X$, and construct a Brouwerian/Kripke or `Idx`-indexed reduction on $X = \mathbb{N}$ showing the schema implies `MP` or `WLPO` (mirroring `cotrans_schema_iff_wlem`).
* **Dependencies**: `One.KernelO`/`Factors`, `Init` intuitionistic logic, `PrimitiveDifference` exact-price methodology.
* **What would become possible if resolved**: Completes the constructive characterization of the main spine (`One`) and fixes the exact logical-price contract required whenever an admission engine searches for collision witnesses.

### Target 2: Reflection-Existence and Conservativity Calculus with Pairing and Contracts
* **Exact mathematical question**: Characterize the exact subclass of demand-and-contract specifications $(D, C)$ on presentations (including binary pairing `Joint`, coherence `Coherent`, and algebraic equations) for which a reflective universal admission $\eta: P \to R(P)$ exists, and determine sharp necessary and sufficient conditions for $\eta$ to be (a) conservative (monic) and (b) algebraically retractable ($F \circ \eta = \mathrm{id}$).
* **Why it remains unresolved**: Law R is verified only piecemeal on standard equational/Horn examples, while non-reflective demands (Lawvere, XOR sub-columns) and non-conservative reflections ($\mathbb{Z}/6 \to \mathbb{Z}/3$) show that reflectiveness and conservativity fail unpredictably outside known categorical criteria (e.g., Gabriel–Ulmer / orthogonal factorization / cancellativity).
* **Smallest decisive theorem or countermodel**: A criterion separating (i) reflective conservative admissions, (ii) reflective destructive admissions (generalizing Theorem 5.1 beyond commutative monoids to relational/confrontation categories), and (iii) non-reflective demands with incomparable minimal solutions.
* **Dependencies**: Target 1 (for constructive witness extraction); `Joint`, `LocusEq`, `Cl`, `Diff`/`Ratio`, Theorem 5.1.
* **What would become possible if resolved**: Replaces informal `Lift`/`Forget` heuristics with a sound, non-vacuous four-rule admission calculus (`Reflect`, `Pair`, `Quotient`, `Contract`) whose conservativity and failure modes are statically decidable.

### Target 3: Confluence and Normal-Form Boundary Under Alternating Lift/Forget/Reduce (IR-1 vs. IR-2)
* **Exact mathematical question**: For a presentation system equipped with factoring demands (IR-1), image demands (IR-2), and reduction contracts (`no_dup`), what is the largest class of transition sequences under which alternating `Reflect`, `Pair`, and `Quotient` is terminating and confluent up to isomorphism?
* **Why it remains unresolved**: Confluence is proved only for free bicyclic words (`lf_allModels`) and single-step arithmetic normalizers (`Diff.normalize`), whereas `ir1_does_not_determine_ir2` and `redundant_token_invisible` prove confluence fails across paths when image demands or unreduced presentations are present.
* **Smallest decisive theorem or countermodel**: Either a Church–Rosser theorem for reduced presentations equipped with *paired* `(IR-1, IR-2)` invariants (tracking both kernel and image/residual inverse), or a minimal finite presentation where two conservative, demand-preserving paths diverge even with `no_dup` and IR-2 tracked.
* **Dependencies**: Target 2; `confrontation_representation_unique`, `lf_allModels`, `ir1_does_not_determine_ir2`.
* **What would become possible if resolved**: Establishes the exact mathematical boundary of architectural normal forms and specifies what metadata (`IR-1` vs. `IR-2` vs. residual inverses) an intermediate representation must preserve to remain path-independent.

### Target 4: Minimal Genuine $H^1 \neq 0$ Cohomology and Coefficient-Sensitive Holonomy ($\mathbb{Z}/2$ vs. $\mathbb{Z}/3$)
* **Exact mathematical question**: Formalize and characterize the minimal finite simplicial complex exhibiting closed-but-nonexact $H^1 \neq 0$ alongside coefficient-sensitive torsion/sign detection (comparing $\mathbb{Z}/2$ vs. $\mathbb{Z}/3$ coefficients) and the exact obstruction-relocation laws under 2-cell filling and covering-space lifts.
* **Why it remains unresolved**: The file's current `Z3` complex is a filled triangle ($H^1 = 0$, $9 = 9$ exact = closed), and its `oddLoop` sign is a detached `Bool` input rather than a $\mathbb{Z}/2$ holonomy class.
* **Smallest decisive theorem or countermodel**: Formalize the 5-vertex filled+hollow triangle $(0,1,2) \cup \partial(2,3,4)$ ($|\mathrm{exact}| = 81$, $|\mathrm{closed}| = 243$, $H^1(\mathbb{Z}/3) \cong \mathbb{Z}/3$) together with the 6-vertex $\mathbb{R}P^2$ triangulation separating $\mathbb{Z}/2$ holonomy ($H^1 \neq 0$) from $\mathbb{Z}/3$ ($H^1 = 0$), and prove the relocation theorem (filling $\to$ non-closedness; cover $\to$ monodromy).
* **Dependencies**: `Diff`/modular arithmetic, `d0`/`d1` coboundary maps; independent of Targets 1–3, directly feeds Target 5.
* **What would become possible if resolved**: Replaces the degenerate `Z3` toy and hand-coded `LGGR` numbers with genuine local-green/global-red cohomology and gives the `oddLoop` sign a mathematical home as $\mathbb{Z}/2$ holonomy.

### Target 5: Non-Cartesian Composition and the Quantum-vs.-No-Signalling Boundary
* **Exact mathematical question**: What minimal algebraic/monoidal admission beyond Cartesian composition (weakening naturality of the diagonal per Fox's theorem) separates (a) local-hidden-variable models, (b) finite-dimensional quantum-realizable correlations (satisfying the Tsirelson–Landau boundary), and (c) general no-signalling polytope boxes—without relying on vacuous $\mathbb{N}$-indexed cardinality fences?
* **Why it remains unresolved**: The file contains no tensor-product composition law for systems, its CHSH sample $(0.8, 0.8, 0.8, -0.4)$ is strictly super-quantum ($3\arcsin(0.8)+\arcsin(0.4) > \pi$, minimum PR weight $0.4$), its classical bound `50` is unproved, and `ends_blocks_hilbert_hosts` misses finite-dimensional qubits.
* **Smallest decisive theorem or countermodel**: First, prove the classical CHSH bound $S \le 2$ inside the finite local-deterministic model and replace the super-quantum table with a genuinely quantum-realizable rational/scaled correlator inside the Landau region (e.g., isotropic $(0.7, 0.7, 0.7, -0.7)$, $S = 2.8$, $4\arcsin(0.7) \approx 3.1016 < \pi$); second, exhibit the minimal non-Cartesian monoidal obstruction separating product marginals from correlated joints (connecting PR/quantum contextuality to Target 4's $\mathbb{Z}/2$ cohomological obstruction).
* **Dependencies**: Target 4 (cohomological contextuality over $\mathbb{Z}/2$); `PointedMagmoidalDiag`, `TOE.Obligation`, Tsirelson–Landau criterion.
* **What would become possible if resolved**: Establishes an honest, mathematically valid boundary between combinatorial obstruction theory, no-signalling composition, and finite quantum representations—closing the false-quantum and vacuous-fence defects before any further physical formalization.
