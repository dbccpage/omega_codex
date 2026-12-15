# Slice B — Source Scrutiny: ANA000000001 / ANA000000002

AuthorityEffect: None. No endorsement. No code was fetched or run; only the five
documents below, sequentially via `get_file_contents` from `dbccpage/omega_codex`,
`_ow/uros_ascent_tower/omega_engine_archive-main/` (ref in listing:
`bc514db18c3e89eb996f310830e5a048451e6eeb`). No 429 encountered.

| Local | Exact source filename | Bytes |
|---|---|---|
| doc1.md | `ANA000000002-PROBLEM-The Measure Problem in Quantum Gravity Born Rule from Sheaf Structure.md` | 3707 |
| doc2.md | `ANA000000002-SOLUTION-The Measure Problem in Quantum Gravity Born Rule from Sheaf Structure.md` | 6642 |
| doc3.md | `ANA000000001-PROBLEM-Causal Set Theory as Sheaf Extension - A Structural Proof of Reality via Category Theory.md` | 1079 |
| doc4.md | `ANA000000001-SOLUTION-Causal Set Theory as Sheaf Extension - A Structural Proof of Reality via Category Theory.md` | 24391 |
| doc5.md | `ANA000000001-RUST-PORT-Lambda-060-Causal-Set-Rust-Engine.md` | 18527 |

Evidence classes: PROVED (argument in doc or standard theorem correctly invoked) /
FINITELY CHECKED (explicit finite check, here or supplied) / ASSUMED / REFUTED
(counterexample below) / OPEN. "Supplied" = asserted in doc, not recomputed here
(code/tests not fetched). "Recomputed" = checked in this scrutiny (exact rational
arithmetic only).

## 1. Claim table

### ANA000000002 — Born rule from sheaf (doc1 problem, doc2 "PROOF-SKETCH")

| # | Claim (atomized) | Class | Basis |
|---|---|---|---|
| B1 | Quantum presheaf `Q: Caus(C)^op → Hilb`, `Q(x)=ℂ^{d(x)}`, `d(x)=\|past(x)\|` | ASSUMED (definition, ill-typed) | §2.1: partial trace does not act on vectors; `d=0` for minimal x if past is strict |
| B2 | Restriction = partial trace over `past(x)\past(y)` | REFUTED as stated | §2.1 type/dimension mismatch |
| B3 | Quantum state = global section of Q | ASSUMED | No normalization/compatibility content; §2.2 |
| B4 | `D(α,β)=⟨ψ_init\|T†(α)T(β)\|ψ_init⟩` is a section of `Q⊗Q*` over `C×C` | ASSUMED | Histories α are chains, not points of C; no sheaf on C×C, fibers, or restriction maps defined |
| B5 | `P(α)=D(α,α)=\|T(α)\|²` is the Born rule, not postulated | REFUTED (circular) | §2.2: inner product + amplitudes already assumed; diagonal of Hermitian form is a definition of P, not a derivation of the exponent/normalization |
| B6 | `D(α,α)≥0` from sheaf structure | PROVED but misattributed | Positivity of inner product on one fiber; sheaf/descent unused |
| B7 | P is a probability (normalization, additivity over disjoint/coarse-grained histories) | REFUTED as stated | §2.2 scaling counterexample; additivity needs sesquilinearity in class operators, never assumed/proved |
| B8 | Classical (Kolmogorov) iff `H¹(C,Q)=0`; interference = nontrivial H¹ | REFUTED both directions | §2.3 counterexamples; H¹ for Hilb-valued Q undefined |
| B9 | Čech complex with `δ(p)_{xy}=ρ_{x,y}(p_x)−p_y`, `H¹=ker δ¹/im δ⁰` | ASSUMED/ill-defined | δ¹ never defined; overlaps of events undefined; subtraction needs abelian-group coefficients |
| B10 | Causal partial order forces Gleason non-contextuality | REFUTED/OPEN | §2.4: no events→projections/contexts map; dim<3 at early events; contextual assignments exist on any poset |
| B11 | Gleason derives Born from non-contextuality in dim ≥3 | PROVED (standard, supplied citation-free) | Correct in outline; hypotheses (frame function on all projections, additivity over orthogonal resolutions) not imported into the construction |
| B12 | Local finiteness forces third-order interference `I₃=0` | REFUTED | §2.5 finite counterexample, I₃=1 recomputed |
| B13 | Preclusion `D(A,A)=0 ⇒ A never occurs` + descent ⇒ Born | REFUTED | §2.6: any normalized assignment, e.g. quartic rule, satisfies preclusion |
| B14 | Comonad `W(x)=(x,past(x))`, `extend(born)=P(x\|past(x))` = projection postulate | ASSUMED | W is not shown to be a comonad (no counit/comultiplication laws checked); conditional probability is named, not derived; division by P(past)=0 unhandled |
| B15 | Malament: conformal ≅ causal; Born measure absolutely continuous wrt counting/conformal μ | ASSUMED | Malament needs distinguishing spacetimes etc., hypotheses dropped; absolute continuity is a hope ("should be"), and on a finite set every measure is a.c. wrt counting measure — vacuous |
| B16 | Discriminator tests 1–4 (H¹ small/large, H¹→0 under growth) | OPEN | No code, no numbers; "expected" only. H¹→0 under growth is false in general (§2.3) |
| B17 | Manifold-likeness hypothesis imported from ANA000000001 | REFUTED as a usable hypothesis | §3: the criterion is vacuous/undefined there, so B-theorem's hypothesis is empty |

### ANA000000001 — Causal set as sheaf extension (doc3 problem, doc4 "Solved")

| # | Claim | Class | Basis |
|---|---|---|---|
| C1 | Causal set = locally finite poset; Hauptvermutung | ASSUMED/OPEN | Standard definition; Hauptvermutung correctly labelled open conjecture in §8 of doc4 |
| C2 | Poset = thin category Caus(C) | PROVED | Standard; trivial |
| C3 | Intervals I(x,y) are "open sets"; interval Grothendieck topology J | ASSUMED/ill-defined | §3.1: intervals are not objects of Caus(C); stability/pullback axioms unchecked; overlaps need not be intervals |
| C4 | Geometric sheaf `F: Caus(C)^op → GrVect`, `F(I)=(V,d,κ,L)`, restriction = recompute | REFUTED as sheaf-with-content | §3.2: codomain wrong (tuple of scalars, not graded vector space); F is a singleton-valued invariant assignment, hence a sheaf for *every* poset, noise included |
| C5 | Sheaf descent ⟺ manifold-like (the "universal property", §5.2/§10.1) | REFUTED | §3.2: descent holds vacuously for noise (doc4's own table: noise "Sheaf consistent: Yes (vacuously)"); converse also fails for arbitrary local data |
| C6 | Sprinkling `S_ρ: Lor_d → Caus` and realization `\|·\|=Lan_K(F)` form adjunction `\|·\| ⊣ S_ρ`; manifold-like iff unit η_C iso | ASSUMED/REFUTED as stated | §3.3: S_ρ stochastic, not a functor; K, codomain of Lan, morphism actions undefined; η_C iso fails a.s. even for genuine sprinklings (Poisson cardinality) |
| C7 | Kan sandwich `Lan ≤ True ≤ Ran`, width →0 manifold / O(1) noise | ASSUMED | No order on the values; measured width 0.0 for both manifold and noise (supplied) — discriminator does no work |
| C8 | MM fractions f₁=0.5, f₂=0.25, f₃=0.1143, f₄=0.0500 | FINITELY CHECKED (recomputed) | Exact: 1/2, 1/4, 4/35=0.114285…, 1/20. Formula itself supplied from literature |
| C9 | Chain-volume `d≈log n/log L` | ASSUMED (biased estimator) | Prefactor c_d dropped (doc admits); degenerate: L=1 ⇒ division by zero; n=1 undefined; total order gives d=1 regardless |
| C10 | BD coefficients 2D (2,−2,1), 4D (4/3,−8,16,−64/3,32/3); S_BD→0 flat | ASSUMED (supplied literature) | Normalization/prefactors and dimension-choice circularity (which coefficient set if d is what is being estimated?) unaddressed |
| C11 | `sprinkle_minkowski` = Poisson sprinkling | REFUTED as named | Fixed-n uniform in a rectangular box = binomial process in a non-diamond region; doc admits fraction distortion 0.6–0.8 vs 0.25 |
| C12 | `random_poset` = "no geometric origin" negative control | ASSUMED | Dense random DAGs are near-total-orders (doc admits d≈1.35); one control family, one p, one seed |
| C13 | 51 Python tests pass; n=40 seed=137: manifold curv. var. ≈12.3, conf. 0.88, manifold-like; noise ≈474.7, conf. 0.00 | FINITELY CHECKED (supplied, not recomputed) | Single seed, single n, single dimension (2D), flat only; thresholds/confidence formula not stated in doc, so verdict is not reproducible from the doc |
| C14 | Curvature variance discriminates manifold from noise (general) | ASSUMED/OPEN | §3.4 counterexamples: curved manifold (high variance, false negative), lattice/total-order/antichain degenerates; no threshold, no scaling law, no error rates |
| C15 | Dimension coherence discriminates | REFUTED on doc's own numbers | Noise variance 0.003 < manifold 0.06; means 1.35 vs 1.53, both far from 2 |
| C16 | "Structural proof of reality"; universe = poset whose sheaf descends | ASSUMED | Rhetorical restatement of C5; no theorem |
| C17 | Estimator convergence (MM, BD, chain-volume) in literature | PROVED (supplied citations) | Correctly fenced in doc4 §8; but convergence is as ρ→∞ for sprinklings, which is not the finite test actually run |

### Rust port (doc5)

| # | Claim | Class | Basis |
|---|---|---|---|
| R1 | 32 Rust tests pass in 0.34s; Python 51 tests 5.16s ⇒ ~15× faster | FINITELY CHECKED (supplied); ratio REFUTED as like-for-like | Different test counts and different algorithms (R3); ratio compares unlike workloads |
| R2 | Release speedup 50–100×; n=100 <50ms, n=1000 feasible | ASSUMED | Projection, untested; max tested n=40 in both |
| R3 | Parity with Python | REFUTED (doc's own matrix) | Sheaf check replaced by dimension-diff<2.0; Kan replaced by local-deviation proxy; `causal_category`, `all_maximal_intervals` not ported; seeds not cross-compatible. "Functionally equivalent" is asserted, no differential test reported |
| R4 | API example: n=100, seed=42 ⇒ manifold-like, confidence 0.88, curv. var. ~12.3 | ASSUMED/inconsistent | Those numbers are doc4's Python n=40 seed=137 values; doc5 itself says seeds differ across languages and n differs — values cannot transfer |
| R5 | Lanczos gamma errors <1e-8 | FINITELY CHECKED (supplied) | Float; adequate for estimator, not exact |
| R6 | `comb` exact | ASSUMED | Iterative multiplication in machine integers overflows for large n; bounds unstated |
| R7 | xorshift64 deterministic PRNG | PROVED with degenerate case | Seed 0 is a fixed point (all-zero stream) — unguarded in doc |
| R8 | kan.rs BindContinuation fix | FINITELY CHECKED (supplied) | `bind()` commented out, not fixed; doc is honest about this |

## 2. Born-from-sheaf bridge: refutations and smallest counterexamples

### 2.1 The presheaf does not typecheck
- Partial trace acts on operators/density matrices, not on vectors in `ℂ^{d(x)}`.
  A restriction `Q(x)→Q(y)` in Hilb cannot be a partial trace. If instead
  `Q(x)` = density matrices, Q is not Hilb-valued and "global section" /
  superposition language breaks.
- Dimension arithmetic is wrong for the stated physics: tracing out
  `past(x)\past(y)` degrees of freedom presupposes a tensor factorization
  `ℂ^{d(x)} ≅ ℂ^{d(y)} ⊗ ℂ^{d(x)−d(y)}` (or exponential dimensions for
  per-event factors). `d(x)=|past(x)|` gives neither; no factorization is given.
- Degenerate cases: minimal x has strict past ∅ ⇒ `d(x)=0`, `Q(x)=ℂ⁰={0}` —
  the earliest events carry no state at all. If past is inclusive, `d=1` for
  minimal x and every restriction into it lands in ℂ. Singleton C: Q is one
  space, descent/H¹ vacuous, yet Born probabilities for a 2-outcome measurement
  are unconstrained by the structure. Empty C: everything vacuous.
- Unused hypotheses: local finiteness is never used in Steps 1–3 of doc2;
  manifold-likeness (B17) is never used anywhere in the proof sketch. A proof
  whose hypotheses are unused and whose conclusion is about geometry is a
  red flag that the geometry is decoration.

### 2.2 Diagonal restriction is a definition, not a derivation; normalization fails
- `D(α,β)=⟨ψ|T†(α)T(β)|ψ⟩` already contains the Hilbert inner product and
  amplitudes; `P(α)=D(α,α)=|T(α)|²`-shaped output is built in. Sheaf language
  (section, pullback Δ*) renames evaluation on the diagonal; no descent datum
  constrains the exponent 2. Replace inner product by any positive sesquilinear
  form, or T by T², and the same "sheaf argument" yields a different rule.
- **Scaling counterexample (smallest):** one history, ψ ↦ 2ψ. Sheaf, descent,
  H¹ unchanged; `P` scales by 4 (recomputed: two outcomes at 1/2 each become
  sum 4). So P is not a probability from sheaf structure; normalization
  `‖ψ‖=1` + completeness of histories are additional assumptions; neither alone selects the Born exponent.
- Additivity: for coarse-graining A∪B one needs
  `D(A∪B,A∪B)=D(A,A)+D(B,B)+2Re D(A,B)` and decoherence `Re D(A,B)=0` to get
  Kolmogorov additivity. Neither follows from D being a section; both are
  properties of class operators that are never constructed.
- Quantifier width: theorem quantifies over all locally finite C and all
  histories, but the construction only ever addresses a single chain pair
  (α,β); no outcome space, no σ-algebra, no exhaustive mutually exclusive
  family is defined, so "P(A)" has no stated domain.

### 2.3 H¹ bridge fails in both directions; H¹ is not defined
- Coefficients: Hilb-valued data may be forgotten to additive coefficients, but no such site/cochain construction is specified, so `H¹(C,Q)` and subtraction `ρ(p_x)−p_y` are undefined as written.
  δ¹ is never defined, so `ker δ¹` is meaningless; "overlap" of two events
  x,y (for C¹) is never defined.
- H¹=0 with interference: C = singleton or two-element antichain. Any
  reasonable site on it has vanishing H¹ (no nontrivial covers/nerve), while a
  qubit state on Q(x)=ℂ² exhibits interference. So H¹=0 ⇏ classical.
- H¹≠0 with classical probabilities: take a poset whose nerve is a circle
  (e.g. crown poset) with constant rational coefficients: H¹≠0, while the
  uniform classical probability assignment glues perfectly. So classical ⇏ H¹=0.
  (This also kills Test 4's "growth ⇒ H¹→0": growing C can create cycles.)
- The classical/quantum boundary in decoherent-histories theory is
  (approximate) vanishing of off-diagonal D(α,β), a condition on D, not a
  cohomology class of Q. The doc never relates the two.

### 2.4 Gleason hypotheses are not supplied by causal order
Gleason needs: dim ≥3; a frame function on *all* projections of one Hilbert
space; additivity over every orthogonal resolution of identity;
non-contextuality (value depends on projection alone). The construction gives:
no map from events/intervals to projections or measurement contexts;
`d(x)=|past(x)|` is 0,1,2 for all sufficiently early x (dim-2 Gleason fails —
explicit non-Born frame functions exist on ℂ²); and nothing prevents a
contextual assignment on a poset (assign values per maximal chain/context
independently — the partial order imposes no constraint linking contexts).
Hence "partial order forces non-contextuality" is not just unproved; the
smallest posets (chain of 2, antichain of 2) admit contextual assignments
trivially. This is the doc's own identified "hard part", and it remains open.

### 2.5 I₃: local finiteness does not force vanishing
Finite counterexample (recomputed exactly): outcome set {A,B,C},
μ(singletons)=μ(pairs)=0, μ({A,B,C})=1, μ(∅)=0. Then
I₃ = 1 − 0 − 0 − 0 + 0 + 0 + 0 = 1 ≠ 0. The underlying set is finite, hence
locally finite under any embedding into a causal set. What forces I₃=0 in QM
is that μ is a *quadratic* function of amplitudes (D sesquilinear in class
operators) — an assumption about D, not a consequence of finiteness.
Doc2's argument ("rank-2 tensor", "C×C×C has no additional descent data",
"collapses via the diagonal") is incorrect: a bilinear form is not rank 2;
the triple product sheaf exists regardless of local finiteness; no collapse
map is defined. Conditional residue: *if* D is sesquilinear and additive over
disjoint unions in each argument, *then* I₃=0 — a finite algebraic identity
(see §4), with the sesquilinearity doing all the work.

### 2.6 Preclusion does not select Born
Any normalized assignment P with "occurs ⟺ P>0" satisfies preclusion by
construction, e.g. P(α) ∝ |T(α)|⁴, or P uniform over histories with
T(α)≠0. Descent data is identical in all cases. So the "falsifiable
prediction" in doc1 is false as stated; preclusion + sheaf structure
underdetermines the rule completely.

## 3. Causal-set-sheaf bridge: refutations and smallest counterexamples

### 3.1 Site is not established
Caus(C) has events as objects; covers are declared for intervals I(x,y),
which are subcategories, not objects. No Grothendieck topology axioms
(identity covers, stability under pullback, transitivity) are checked;
pullbacks of interval inclusions need not be intervals (intersection of two
Alexandrov intervals can be disconnected / not of the form I(a,b), e.g. in a
V-shaped poset). The Alexandrov topology is dismissed by assertion
("the correct one") without argument.

### 3.2 The geometric "sheaf" is a sheaf for every poset — descent cannot discriminate
F(I) is defined as the *computed* tuple (V,d,κ,L) of I, and restriction as
recomputation on the sub-interval. So each F(I) is effectively a singleton
{computed value}; a compatible family over any cover is forced to be the
computed values, and the computed global value restricts to them. Gluing and
separatedness hold trivially for **every** finite poset — manifold-like,
random, antichain, total order. Doc4's own results confirm this: noise is
"Sheaf consistent: Yes (vacuously)", and §9.3 concedes vacuity. Therefore
C5 ("manifold-like ⟺ descent") is refuted by the doc's own noise example:
descent holds, manifold-likeness (by their test) fails. The actual
discriminator is curvature variance, a statistic, not descent; the sheaf
packaging contributes no constraint. Conversely, if F(I) were meant to be
*all* geometric assignments, gluing fails immediately: cover a 2-element
chain by singletons, assign V=999 to each; overlaps agree, no global tuple
restricts (by recomputation) to V=999. Either reading breaks the bridge.
Also `F: Caus(C)^op → GrVect` is a type error: (V,d,κ,L) is not a graded
vector space and recomputation is not linear.

### 3.3 Adjunction / Kan extension are undefined, and the unit criterion fails
- S_ρ is a random sampling procedure, not a functor: no action on morphisms,
  output depends on ρ and seed; "adjunction" with a stochastic map needs a
  Markov/Kleisli setting (doc4 §8 concedes this) — so §5.2's theorem is
  stated in a category where it cannot yet be formulated.
- `|C| = Lan_K(F)`: K : Caus(C) → Lor_d is never defined (Caus(C) depends on
  C; Lor_d objects are manifolds), F lands in tuples, not manifolds; the Kan
  extension's type does not produce a Lorentzian manifold.
- Unit criterion: even for a genuine sprinkling C of a manifold, η_C : C →
  S_ρ(|C|) lands in a fresh Poisson sample whose cardinality differs from
  |C| with high probability, so η_C is not guaranteed to be an isomorphism.
  "Up to coarse-graining" is undefined and does all the work. Conversely,
  small posets (chain, antichain, diamond) embed faithfully into Minkowski
  space, so embeddability at finite size does not separate manifold from
  noise either — manifold-likeness is asymptotic/statistical, not a finite
  isomorphism property. Quantifier width: theorem says "iff" for all locally
  finite C; evidence is n=40, d=2, flat, one seed.

### 3.4 The discriminator statistic: untested directions
- Curved manifold sprinkling: BD action varies with curvature across
  intervals ⇒ high curvature variance ⇒ false negative by the stated rule.
  Only flat Minkowski was tested.
- Degenerate posets: total order (1D), antichain (spacelike slice), regular
  lattice grid (manifold-like, deterministic) — verdicts unknown/unstated;
  dimension estimator degenerates (L=1 or L=n).
- Thresholds: verdict formula uses sheaf/dim/curv coherence booleans whose
  cutoffs are not in the doc; confidence = min of four scores, none defined.
  The n=40 numbers (supplied) cannot be reproduced or falsified from the doc.
- Kan width 0.0 for both classes (supplied): the sandwich contributes nothing
  at tested scale, contrary to §5.3's claim.

## 4. Formalizable finite residue (core-only Lean, exact arithmetic)

Worth formalizing — each is finite, exact (Int/Rat; Gaussian rationals as
pairs for complex), no Mathlib, no floats:

1. **Poset/thin category**: finite poset as decidable relation; interval
   I(x,y) finite; local finiteness for finite C trivial; composition/identity.
2. **Singleton-invariant sheaf triviality** (the key negative result): any
   assignment I ↦ {f(I)} with restriction = recompute satisfies separatedness
   + gluing for every cover of every finite poset. Hence descent of such F
   cannot discriminate. Also the converse-reading counterexample (V=999).
3. **Ordering fraction**: related-pair count / total pairs as exact Rat;
   MM constants f₁..f₄ = 1/2, 1/4, 4/35, 1/20 as rational identities.
4. **BD action as exact rational sum** over interval-count vector n_k with
   stated coefficients (2D/4D); linearity in counts; values on chain/antichain/
   diamond computed exactly. (Convergence to Einstein–Hilbert: analytic Term,
   not finite core.)
5. **Longest chain** DP on finite DAG: correctness (equals max chain length),
   bounds 1 ≤ L ≤ n, degenerate cases L=1, L=n.
6. **Finite decoherence functional**: histories = finite type, D given by a
   Hermitian matrix over Gaussian rationals; diag ≥ 0; normalization
   Σ_α D(α,α)=1 is an independent hypothesis (scaling counterexample:
   D ↦ 4D preserves Hermiticity/positivity/descent-style conditions, breaks
   normalization); coarse-graining additivity iff off-diagonal condition.
7. **I₃ identity conditional on sesquilinearity**: if μ(S)=D(1_S,1_S) for
   sesquilinear D additive over disjoint unions, then I₃=0 — exact finite
   algebra. Plus the unconditional counterexample μ above with I₃=1,
   refuting "finite ⇒ I₃=0".
8. **Preclusion underdetermination**: two distinct normalized assignments on a
   2-history set (e.g. quadratic (1/5,4/5) vs quartic (1/17,16/17) on
   amplitudes (1,2))
   both satisfying preclusion.
9. **Finite Čech H¹ for constant Rat coefficients** on a finite poset nerve:
   crown poset H¹≠0 with a gluing classical assignment; singleton/antichain
   H¹=0. Formalizes §2.3's separation, once coefficients are honestly abelian.
10. **Contextual assignment on a 2-element poset / dim-2 frame function**:
    explicit finite non-Born, non-contextuality-violating assignments,
    showing causal order alone imposes no Gleason hypotheses.
11. **Manifold-likeness predicate as decidable statistic**: once thresholds are
    made explicit, the test is a finite computable predicate on posets —
    formalizable as such, with *no* bridge theorem to embeddability.
12. **Partial trace** on finite rational matrices: linearity, trace preservation,
    dimension bookkeeping showing the tensor-factorization requirement in §2.1.

Not formalizable as finite core (analytic Terms / open): Hauptvermutung,
Malament, Gleason in full, BD/MM convergence, sprinkling adjunction,
H¹(C,Q) for Hilb-valued Q, Born rule derivation.

## 5. Bottom line

- Born-from-sheaf: **refuted as stated.** Diagonal restriction renames
  |amplitude|²; normalization, additivity, exponent, and non-contextuality are
  all assumed or absent; H¹ bridge fails both directions and H¹ is undefined
  for the stated coefficients; I₃ claim refuted by a 3-element finite
  counterexample; preclusion underdetermines the rule. Conditional residue:
  sesquilinear D ⇒ I₃=0 and diag positivity — standard, sheaf-free.
- Causal-set-sheaf: **refuted as stated.** The geometric sheaf descends for
  every poset by construction (doc's own noise row), so descent ⟺
  manifold-like is false; adjunction/Kan/unit criterion undefined or unsupported as a categorical claim (fresh Poisson cardinality can differ with positive probability); the working discriminator is one statistic (curvature variance) at
  n=40, d=2, flat, one seed, thresholds unstated — supplied, not recomputed.
- Rust port: supplied test pass; parity and speedup claims refuted/
  unsupported on the doc's own matrix; API example numbers inconsistent with
  seed non-parity.
- Salvageable: the finite residue in §4, notably formalizing the triviality
  of invariant-sheaf descent and the conditional I₃ identity, which together
  fence exactly where the bridges break.

## Review correction — estimator conventions and evidence
The published Myrheim–Meyer ratio of expectations R/n² has reference values 1/2, 1/4, 4/35, 1/20; the comparable-pair fraction 2R/[n(n−1)] has fixed-size Alexandrov reference values twice those. See S. Surya, *The causal set approach to quantum gravity*, Living Rev. Relativ. 22, 5 (2019), eqs. 14, 17–18, https://doi.org/10.1007/s41114-019-0023-1. For the dimensionless unsmeared 2D BD bracket use N−2H₀+4H₁−2H₂, Hₖ counting intervals with k interior events (e.g. Surya, *Directions in Causal Set Quantum Gravity*, eq. 8). The archived estimator coefficients are not adopted. The previous chain histogram {0:6,1:4,2:1} on four events was impossible (11 pairs > 6); corrected Python computes the actual histogram. The revised Python controls and Lean comment changes are not a fresh full-toolchain receipt. Lean arithmetic does not derive MM or BD, and the uniqueness lemma does not prove descent. No calibrated classifier, causal-set reconstruction, or continuum convergence is established. Existing 000/010 owners and licensing remain open checks before integration; this package remains a scoped review/diagnostic.
