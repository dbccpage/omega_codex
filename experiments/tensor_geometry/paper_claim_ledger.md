# Claim ledger — tensor_geometry / ALEPH extension

**AuthorityEffect: None.** Classifications: **PROVED** (proof in this
package: Lean 4 core, or a complete proof in the paper text),
**CHECKED** (exact finite computation in this package),
**ASSUMED** (taken from the literature or the source, not re-derived),
**CONJECTURE**, **REFUTED** (counterexample in this package),
**UNRESOLVED** (open; the missing premise is named). Evidence classes:
*recomputed* (Lean/Python here), *supplied* (from the source or a
cited work), *unchecked*. `holds_on` = the terms on which the claim
has force.

## Part I — the Maaz post (assessment; details in `docs/review.md`)

**C-01 — ASSUMED (standard literature).** Tensor basics: tensor
product, direct sum, Kronecker product, rank; order-2 agreement with
matrix rank. Source: post, "Basics of tensors". Evidence: standard
definitions, restated correctly; finite instances recomputed in C-13.
holds_on: the post's entrywise definitions. Does not establish: any
novel claim.

**C-02 — CHECKED.** The post's two displays of `M(2)` (formula form
and printed NumPy array) agree on all 64 entries. Evidence:
`code/checks.py` (i), *recomputed*. holds_on: row-major flattening
`(i,j) ↦ 2i + j` as in the post's `M(n)` code.

**C-03 — PROVED (finite part) / ASSUMED (sharp bound).** Strassen's
7-term decomposition as printed sums to `M(2)`; `R(M(2)) ≤ 7`;
`R(M(2)) ≥ 2`. Evidence: Lean `strassen_eq`, `M2_rank_le_7`,
`not_rankLE_M2_one`, `not_rankLE_M2_zero` (*recomputed*). The sharp
`R(M(2)) ≥ 7` is Hopcroft–Kerr/Winograd [14][15], *supplied*.
holds_on: integer entries; the displayed `M(2)`.

**C-04 — ASSUMED (Strassen).** Submultiplicativity of rank; asymptotic
rank via Fekete; `ω = log₂ R̃(M(2))`. Evidence: the general finite
submultiplicativity is PROVED here (Lean `RankLE_kron`,
`M2_kron_rank_le_49`); the limit statements are Strassen's theorems,
*supplied*, not re-proved. Boundary: `RankLE_kron` is stated for the
Kronecker product on product index types.

**C-05 — ASSUMED (standard).** LP/conic duality, weak/strong duality
(as stated in the post's LP section), Farkas' lemma in both forms,
with the conic closedness caveat. *Supplied* (textbook theory,
restated correctly).

**C-06 — ASSUMED (Strassen).** Restriction, asymptotic restriction
and its algebraic properties, the asymptotic spectrum `Δ_k`, and
Strassen's duality theorem as a statement, with its corollary
`ω = max_{φ∈Δ₃} log₂ φ(M(2))`. *Supplied*. Does not establish: any
property of any *specific* spectral point beyond the flattening
examples (C-07).

**C-07 — CHECKED.** Flattening spectral points: the post's worked
`S ⋠ T` example (values 2 vs 1), and in the geometrization example the
flattening ranks of `S = D₃(64)`, `T = D_AB(64) ⊕ D_AC(64) ⊕ D_BC(64)`
are 64 and 129 on all three axes. Evidence: `code/checks.py` (v),
exact rational elimination, *recomputed*. Consequence: flattening
points do *not* separate that `S` from that `T`.

**C-08 — CHECKED (arithmetic only).** The feasibility point
`a=b=c=2/3` gives `φ(T) = 48 < 64 = φ(S)` *if* a spectral point with
those wire prices exists. Evidence: `code/checks.py` (iii-a).
Disposition in the original review: STANDS-AS-ARITHMETIC-ONLY. The
existence is C-18.

**C-09 — CHECKED (arithmetic only).** The AM–HM chain: if the tripod
inequality (C-20) held for all `φ ∈ Δ₃`, then `ω ≤ 9/4` would follow;
equality conditions at `a=b=c=3/8`. Evidence: `code/checks.py` (iii-b).

**C-10 — CHECKED (arithmetic only).** Goemans–Williamson on `K₃`:
value `9/4`, with `cos 120° = −1/2` *supplied*. Evidence:
`code/checks.py` (iv). Does not establish: any value of `ω`; the
post itself concedes it "isn't a proof in any sense".

**C-11 — ASSUMED (small steps).** `φ(D_k(r)) = r`; `D_J(64) =
D_J(2)^{⊗6}`; the tripod parametrization of a 3-point metric
(`a, b, c ≥ 0` from pairwise distances). Standard, correct.

**C-12 — ASSUMED (provenance).** The post's references [13]–[15] are
real and correctly cited. References [10]–[12], [16] are X posts;
[17] is an arXiv identifier not verified by this review.

**C-13 — PROVED.** Finite core: `RankLE M2 7`, `¬ RankLE M2 1`,
`¬ RankLE M2 0`, `RankLE (D3 2) 2`, `¬ RankLE (D3 2) 1`,
`RankLE (kron T S) (r·s)` in general, `RankLE (kron M2 M2) 49`.
Evidence: `lean4/TensorGeometry.lean`, axioms ⊆ {propext, Quot.sound}.
holds_on: Lean core only; `Int` entries.

**C-14 — REFUTED (as stated) / PROVED (repair).** "M(2) is the
Kronecker product of three binary wires." As arrays under the post's
own conventions the wire product `W` differs from `M(2)` in 12/64
entries (witnesses `(2,2,0)`, `(1,2,0)`): Lean `wire_product_ne_M2`;
`code/checks.py` (vi-a). The repair `W[a][b][c] = M(2)[σa][b][σc]`
(bit-swap in axes A, C) holds on all 64 entries: Lean `wire_perm`;
checks (vi-b). Census: exactly 1 of 8 bit-swap combinations and
exactly 8 of 13,824 within-axis permutations repair it; the identity
is not among them (checks (vi-c,d)). Does not establish (even
repaired): the perimeter formula for `H_φ(M(2))`, which additionally
needs permutation-invariance of spectral points — true, standard, and
not argued in the post.

**C-15 — UNRESOLVED (stated in the cited preprint; proof
unverified).** Euclidean geometrization: every placement of distinct
points is realized by a spectral point, joint prices = "normalized
mean width". In the post: no proof and no precise statement
("normalized mean width" is not defined there precisely enough to
check — standard mean width of a planar body is perimeter/π; the post
needs half-perimeter). In the cited primary source it *is* stated
precisely: Theorem 1.1 ("Euclidean prices") of *Euclidean geometry
in the asymptotic spectrum of tensors* (fetched 2026-12-26, see
`docs/openai_math_assessment.md`), with the normalization given
there. The preprint's proof was not verified in this pass, so the
disposition stands as UNRESOLVED — on correctness, no longer on
existence or precision. Every new-theory application routes through
this.

**C-16 — UNRESOLVED.** CAT(0) embedding for the metric of an
arbitrary spectral point. Asserted without proof; stronger than the
argument needs (3-point metrics are tripods by C-11); and false for
arbitrary finite metrics (A-09).

**C-17 — UNRESOLVED.** The tripod inequality
`H_φ(D_{A,B,C}(2)) ≥ a+b+c − (1/a+1/b+1/c)⁻¹` for all `φ ∈ Δ₃`.
Asserted in the post; provenance "some additional results from
polynomial multiplication", unstated there. The corresponding
argument exists in the fetched nine-fourths preprint, routed through
a strict-saving hypothesis and a tripod-exclusion step (see
`docs/openai_math_assessment.md`); whether that hypothesis is
discharged inside the preprint was not determined in this pass.
With C-14 repaired, this is the entire remaining content of the
`ω ≤ 9/4` argument.

**C-18 — UNRESOLVED.** Tightness: a spectral point attaining
`a=b=c=3/8` exists ("OpenAI then shows via contradiction…"). The
argument is not given in the post in any form; the nine-fourths
preprint's Theorem 1.1 asserts `ω_F = 9/4` outright (fetched; proof
unverified). Without a verified tightness argument the post gives
at most `ω ≤ 9/4` (granting C-15/C-17), never `ω = 9/4`.

**C-19 — REFUTED (as an explanation).** The duality-direction wording
in the `ω ≤ 9/4` section ("an upper bound on the optimum of the dual
also provides an upper bound on the optimum of the primal"; "a
relaxation of the dual… gave us an upper bound on the primal").
Correct directions stated in `docs/review.md` §3.G6: weak duality
bounds the primal from *below* via dual feasible points; the transfer
used is strong duality (Strassen's theorem); the tripod step is a
necessary condition on all dual points, not a relaxation of the dual.

**C-20 — UNRESOLVED (partial sketch only).** The sunflower
conjecture. The post sketches the `k`-partite 3-petal case with an
alphabet-dependent bound `(1 + 3q^{2/3})^k` (at `q = 64`: `49^k`,
arithmetic CHECKED), conditional on C-15 extended to dimension-`q`
wires (itself unproved), with two unargued steps (sign-invariance of
`φ` on the wire summands; subadditivity via `X + Y ≼ X ⊕ Y`). The
full conjecture is explicitly deferred by the post to machinery it
does not give.

**C-21 — UNRESOLVED (no content to check).** VP vs VNP. The post has
no VP vs VNP section: the claim exists only in the Overview and in
references [7][8]. Nothing is stated checkably.

**C-22 — UNRESOLVED (no content to check).** The Riemann hypothesis.
The post's section explicitly declines details ("I won't go into the
details here"); no tensor, bound, or certificate is stated.

**C-23 — Provenance ESTABLISHED (existence); correctness
UNVERIFIED (see A-21).** References [1]–[9]: the `openai/math`
repository and eight "OpenAI Math Release preprints". All eight
cited preprint directories exist in the fetched repository, and the
three papers this package depends on were downloaded as PDFs and
text-extracted (`docs/openai_math_assessment.md`). The earlier label
"no such papers in the public record" is withdrawn. Existence is
established; no proof in them was verified in this pass.

**C-24 — ASSUMED (context).** `2 ≤ ω < 2.373` (published range,
*supplied*). Hence `ω = 9/4` contradicts no known theorem; it is
unproven, not refuted.

## Part II — the ALEPH extension (this commission)

**A-01 — PROVED.** Obstruction rule: for any `Bool`-valued relation
`R` and any monotone `F`, `F(B) < F(A)` implies `R A B = false`. No
hypotheses on `R`. Lean `FiniteObstruction.obstruction_rule`.
holds_on: the declared `R` and `F` only.

**A-02 — PROVED.** Boolean-witness completeness for finite preorders:
if `R` is reflexive and transitive, each `F_A(X) = [A ≼ X]` is
monotone and separates every failed reconstruction. Lean
`boolWitness_mono`, `boolWitness_values`. Crosswalk: the
order-theoretic shadow of ANA-000's obstruction kernel and of
`AlephIR/DemandCheck`'s demand witnesses (docs/aleph_crosswalk.md).

**A-03 — PROVED (the fence).** Circularity: `(F_A(X) = 1) ↔ (R A X =
true)` is definitional (Lean `boolWitness_circular`). Completeness of
the unrestricted family therefore does not yield usable certificates;
restricted families must be evaluated independently. This is the
§19-obstruction to the unrestricted "discoverable complete family".

**A-04 — REFUTED (single-scalar completeness).** In the V-poset
(`RV` on `Fin 3`), no single `Int`-valued monotone separates all
failed reconstructions (Lean `no_single_scalar_monotone_V`, axioms
[propext] only). The argument is order-theoretic and applies to any
linear-order codomain; the `ℚ` instance is the same proof, not
separately formalized. Smallest counterexample: 3 elements, one
incomparable pair. Crosswalk: GS-000's "single unweighted score"
caveat is a weighted refinement of the same phenomenon.

**A-05 — PROVED.** Composition accounting in the two-atom sharing
model: subadditivity always; additivity iff disjoint supports
(`atomCount_orComp_eq_iff`); the max lower bound holds; both
multiplicativity failures for shared-obligation composition exhibited
(`atomCount_andComp_not_mul`: `0 ≠ 1·1` and `2 ≠ 2·2`). Lean
`FiniteObstruction`, §6 block. holds_on: the declared model (Bool
pairs, union/intersection, atom count) — the *form* of the conclusion
(additivity is a disjointness assumption, not a law) is the claim.

**A-06 — PROVED.** The 4-cycle metric `dC4` is a metric with
separation: `dC4_self`, `dC4_nonneg`, `dC4_pos_of_ne`, `dC4_symm`,
`dC4_triangle` (all `decide`-checked over `Fin 4`).

**A-07 — PROVED (scaled) / CHECKED (rational).** `dC4` is not
Euclidean-realizable: its centered Gram matrix `B` has witness
`v = (1,−1,1,−1)` with `vᵀBv = −4`. Lean proves the ×4-scaled integer
form (`gramC4_explicit`, `gramC4_witness_neg`: `vᵀ(4B)v = −16`); the
rational identity is CHECKED in `code/finite_checks.py` (A2, A3).
The bridge is Schoenberg's criterion, ASSUMED (standard literature).
Contrast CHECKED: the equilateral 3-point Gram matrix is PSD (A4).

**A-08 — PROVED (arithmetic core) / ASSUMED (criterion).** `dC4` is
not CAT(0)-realizable: in a CAT(0) space the midpoint `m` of the
diagonal pair `(0,2)` satisfies `d(1,m)² ≤ (1+1)/2 − 4/4 = 0`, so
`1 = m`, and symmetrically `3 = m`, contradicting `d(1,3) = 2`. The
inequality chain is rational arithmetic on A-06's values; the CAT(0)
midpoint inequality itself is ASSUMED (definition of CAT(0), as also
used by the post).

**A-09 — REFUTED.** "Every finite metric embeds isometrically into a
CAT(0) space" and "metricity implies Euclidean realizability": both
fail at four points (A-06–A-08). Three points do not separate the
notions (A-07 contrast).

**A-10 — PROVED.** Symmetry is not free: the two-point directed
distance `dDir` (`1` one way, `2` the other) satisfies the directed
triangle inequality and `d(x,x) = 0` but not symmetry
(`dDir_triangle`, `dDir_asymm`). A reconstruction-derived distance
needs an extra assumption to be a (pseudo)metric at all.

**A-11 — CHECKED.** §8 candidate, local tests: all three flattening
ranks of both `S = D_ABC(5)` and `T = D_AB(2) ⊕ D_AC(2) ⊕ D_BC(2)`
equal 5 (exact rational elimination, `finite_checks.py` (B2)). The
two constructions of `T` (iterated direct sum; Lean block formula)
agree on 125/125 entries (B1) — after a genuine catch: the `AC`
block sits at `C ∈ [1,3)` with `a = c + 1` under the post's
`direct_sum` placement, recorded in `LggrSlice.lean`.

**A-12 — PROVED.** `sliceRank(T) ≤ 3` for the §8 candidate: the three
wire blocks are three slices (Lean `T5_sliceRank_le_3`, 125 entries
`decide`-checked). Also `SliceRankLE S5 5` (the trivial direction).

**A-13 — ASSUMED (literature) with fence.** `sliceRank(S) = 5`: the
lower bound `sliceRank(D₃(n)) ≥ n` is a standard theorem of the
slice-rank literature; its proof is **not** reproduced in this pass,
and flattening ranks do not imply it (slice rank ≤ flattening rank,
and here both are 5). Status: the equality is used only where
explicitly flagged as literature input.

**A-14 — CHECKED (conditional arithmetic).** The spectral comparison
for §8: `5 > 3·2^{2/3}`, decided by cubing: `125 > 108` (integers,
`finite_checks.py` (C)). Conditional on: a spectral point with the
equilateral prices exists (C-15, UNRESOLVED) and the normalization
`F(S) = 5`, `F(T) = 3·2^{2/3}` — i.e. on Strassen duality (C-06)
applied to that point. What it would establish if the premises held:
`S ⋠ T` (asymptotic). What it does not establish by itself: anything.

**A-15 — UNRESOLVED (the §8 inference).** "The single-copy slice-rank
comparison obstructs asymptotic restriction." Not established, and
the naive route has a named hole: slice rank under tensor powers —
the naive proof that slice rank is submultiplicative fails on mixed
slice terms (an axis-1 slice times an axis-2 slice is not a slice),
and the effect of the subexponential factor `D(r_m)` must also be
bounded. The single-copy comparison *does* obstruct ordinary
restriction, conditional on A-13 and on monotonicity of slice rank
under restriction (standard; the slice-decomposition transport is
routine but is not formalized in this pass). The asymptotic statement
is obligation O-2. Additionally (crosswalk): the example is **not**
an instance of the repo's existing LGGR theorems
(`WorldLGGRWitness`/`PrimitiveDifference`); a bridge theorem is
obligation O-3. It is labelled an LGGR-*pattern* example only.

**A-16 — PROVED (Lean) / PROVED (prose counting) / CHECKED
(instance).** §11 paired-exchange family: the `m + 1` presentations
are pairwise distinct (Lean `presSwap_injective`, for all `m`, no
hypotheses); the independent-exchange presentations are pairwise
distinct (Lean `presBits_injective_at`); hence exact ordered
reconstruction needs `m + 1` distinguishable codes, i.e.
`⌈log₂(m+1)⌉` fixed-width bits (standard counting, proved in the
paper text); the unordered-multiset demand needs 0 additional bits
(all presentations are permutations of the same rows — in the Lean
model, each `presSwap` value is a permutation of positions, by
construction); worst-case deterministic identification by
single-position probes is exactly `m` (adversary argument in the
paper: a pair never probed can be flipped consistently with all
answers; one probe per pair suffices). At `m = 500,000`: 19 bits,
500,000 probes, 500,000 independent bits — CHECKED
(`finite_checks.py` (D1, D2), including small-`m` enumeration of both
families).

**A-17 — CHECKED (instance of §9).** For the §11 family at
`m = 500,000`, in the fixed-width description model: `L = U = 19`
bits (counting lower bound; explicit code construction), gap 0 —
certified optimal *relative to that model*. The four costs are kept
separate: `C_description = 19` bits; `C_discovery ≤ 500,000` probes
worst case (a different currency — probes, not bits);
`C_reconstruction = 1,000,000` row positions; `C_verification`
model-relative as stated in `finite_checks.py` (E). No identification
of any tensor rank with any of these quantities is made (O-4).

**A-18 — PROVED.** §12 false identification: `Slot(0)Slot(0) ≠
Slot(0)Slot(1)`, they emit identically under the collapsing
assignment and differently under the distinguishing one (Lean
`false_identification`, `agreement_under_collapse`). Crosswalk:
the two-element shadow of projection obstruction / fiber
non-constancy (PO-000) and of `DemandCheck`'s one-demand agreement;
see docs/aleph_crosswalk.md.

**A-19 — CHECKED (bounded discovery, §13).** Corpus: 8 tensors in
`𝔽₂^{2×2×2}`; restriction truth table by exhaustive search
(4,096 map triples per ordered pair). Findings: (i) all five candidate
families (3 flattening ranks, rank, slice rank) are monotones on the
corpus, validated against the truth table (F1); (ii) exactly one
ordered pair where flattenings fail and a joint certificate succeeds:
`(PAR, D)` — flattenings all equal (2,2,2), tensor rank separates
(3 > 2) (F2); (iii) exactly one ordered pair no candidate family
separates although it is a non-restriction: `(D, PAR)` — the combined
family is incomplete on this corpus (F3). Search space and caps
stated in `finite_checks.py` (slice rank capped at the ≤2 search;
rank ≤ 3 by the corpus's dimension bound). The Boolean witness
separates both pairs, circularly (A-03).

**A-20 — SUPPLIED (control data, §10).** WSC numbers: 1,000,000 Lean
declarations; source stream 104,800,130 bytes; 324-byte capsule +
16,797 bytes Python = 17,121 charged bytes (~6,121×); control
implementation 798 + 42 = 840 charged bytes (~124,762×); independent
replay succeeded. **Supplied, not recomputed in this pass** (no WSC
replay was run). Used only as the control for the
supplied-vs-discovered distinction (adversarial review, attack 12).

**A-21 — Provenance of the OpenAI sources — ESTABLISHED as
documents; correctness UNVERIFIED.** Fetched 2026-12-26 (full record
in `docs/openai_math_assessment.md`): the `openai/math` repository
exists and is public; `preprints/` lists at least 887 directories;
the recursive tree exceeds the API limit (54,906 entries returned,
53,086 of them `.lean` files, mostly `lean/ComparatorChallenges/`);
all eight blog-cited preprints exist; the geometrization,
arithmetic-tensor-geometry and nine-fourths papers were downloaded
(861,799 / 1,113,805 / 1,075,142 bytes) and text-extracted
(~49k / ~67k / ~63k words). The geometrization premise is Theorem
1.1 of the first; the nine-fourths paper states `ω_F = 9/4` as its
Theorem 1.1 via a strict-saving route. Not established: the
correctness of any proof in them, and whether the repo contains Lean
formalizations of these papers (code search needs authentication;
a full clone was abandoned at ~510 MB). The C-15/C-17/C-18
dispositions do not depend on this entry: a source's existence is
not its correctness.

**A-22 — The §19 target, strongest surviving form — PROVED in finite
scope, UNRESOLVED in general.** For finite preorders: obstruction
(A-01) + Boolean completeness (A-02) hold; every restriction of the
certificate family that this commission names loses something
exhibited here: single scalar (A-04), independently evaluable
families can be incomplete (A-19(iii)), additive accounting fails
under sharing (A-05), and completeness itself is circular
unrestricted (A-03). The general discoverable-complete-family
theorem as stated in §19 is **REFUTED** in its unrestricted form
(A-03 + A-04 are the smallest decisive counterexamples) and survives
exactly as: *completeness holds for the full Boolean family;
usefulness requires an independently evaluable subfamily, whose
completeness is a per-domain theorem, not a general one.* Whether
tensor geometry is a specialization: yes, conditionally — Strassen
duality (C-06, ASSUMED) is precisely the Boolean-completeness pattern
with the family `Δ_k` and an independent evaluability theory
(flattenings, and — if C-15/C-17 are ever proved — geometric
certificates). Whether existing Aleph obstruction results are
specializations: they are the same pattern at the report/factorization
level (crosswalk), not corollaries of the finite theorem proved here.

**A-23 — Determinedness is fiber constancy, DTA form — PROVED
(Lean, §10.1).** `determined_iff` in `lean4/DtaReconstruction.lean`:
for a fixed rule family, training observation, and target demand,
a decoder from attained observations to the demanded answer exists
iff the demand is constant on every compatible class (fiber of the
observation map). Decoder domain: attained observations only;
decoder is `Option`-valued (`decodeFirst`, first-match scan —
evaluation cost charged as discovery). Axioms: {propext}. No
choice. `determined_total_decoder` (axioms {propext}) takes the
default value as explicit data. Reuse, not reproof: this is the
DTA instantiation of `Aleph.Discovery.FiberDescent.factors_iff_fiberConstant`
and `no_obstruction_iff_fiberConstant`
(`fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean`), whose general proof
takes its default from `[Nonempty Q]` via `Classical.choose`, and
of `realized_fiber_decode_iff`
(`fm/lean/Aleph/0.0.0.0.3.Obstruction.lean`). `holds_on`: fixed
finite rule family; compatibility = agreement on all training
inputs; the decoder is only owed on attained observations. Does
not establish: anything about unattained observations, or about
rules outside the fixed family.

**A-24 — The fixed-width message bound — PROVED (Lean, §10.1).**
`message_bits_iff`: with the observation shared, a `b`-bit
encoder/decoder pair recovering the demanded value exactly exists
iff `W ≤ 2^b`, where `W` is the number of distinct demanded values
in the (finite, attained) fiber; minimum width `⌈log₂ W⌉`.
Necessity (`message_necessary`, axioms {propext, Quot.sound}) by
constructive pigeonhole over first representatives; sufficiency
(`message_sufficient`, axioms {propext}) by explicit indexing
(`idxOf` into the fiber value list, decode by lookup). Instantiates
the canonical `fm/lean/Aleph/0.2.1.3.1.FiberWidth.lean` results
(`exists_side_fin_recoverable_iff`, `binary_width_minimal`,
`factors_iff_recoverable_and_nonempty_of_nonempty_report`).
`holds_on`: finite attained fibers; at least one attained case
(sufficiency stated for `0 < k` messages; matched emptiness —
`Fin 0` carries no message); codebooks agreed beforehand. The
codebooks (fiber value list; the (encoder, decoder) pair) are
charged separately and are **not** inside the bound. Does not
establish: any bound for variable-width or unshared-observation
schemes, or any tensor-geometric quantity (see A-33).

**A-25 — The three notions are distinct — PROVED (Lean, §10.1).**
(i) Observed data always factors through the observation
(`observed_data_recoverable`, no axioms). (ii) The next demanded
output is governed by A-23. (iii) Rule identity is strictly
stronger. Smallest counterexample for (ii):
`two_rules_agree_train_disagree_new` (axioms {propext}) — rules
`id` and `fun _ => false` on `Bool`, training `[false]`, agree on
all training, disagree at `true`; 1 training row, 2 rules, 2
values. Separation of (iii) from (ii):
`demand_determined_rule_not_identified` (axioms {propext}) —
`ruleA`/`ruleB` on `Fin 4` agree on training `[0, 1]` and at the
demanded input `2`, differ at `3`. Consequence: a frozen match
establishes syntactic equality at specified positions within a row
only — not the generating rule, not equality across environments,
not type-correctness of a proof. `holds_on`: the stated finite
rule families and training lists.

**A-26 — A witness need not yield a separator under a coarser
observation — PROVED (Lean, finite scope only, §10.1).**
`witness_not_separator_for_coarser_observation` (axioms
{propext}): `ruleC`/`ruleD` on `Fin 2`; the demand at `1` is
determined under the full observation `[0, 1]`, not determined
under the coarsened observation `[0]`. This is a two-observation
information fact. **Explicitly not** a general complexity lower
bound: no bound on separator search cost is proved or claimed,
and the A-23 decoder is a family scan.

**A-27 — The 512-row DTA benchmark figures — SUPPLIED (§10.1).**
512 JSONL declarations, 426,240 bytes; two normalized shapes, both
seen in training; rule holes `[0, 1, 1]`; DTA 49,595 bytes vs HSC
50,066; untied 49,601; wrappers removed: 49,135 vs 49,104 (order
reverses); frequency reordering of DAG ids shrinks the original
gap to 172; dictionary over normalized rows (names/binder IDs
separate) 16,593 bytes in a different serialization; the
49,370-byte "final" file is an older single-application example;
source SHA-256
`a0cf477edc148a936aec310e4f136b2837d65d3fc8927c597c84b55368d58876`.
Supplied by Jeremy, 2026-12-26; treated as fixture results, not a
corpus estimate. Recomputed here: only the internal arithmetic
(controls S0 — gap 471; untying +6; wrapper-removal sign flip
−471 → +31; mean row 832.5 bytes exactly), which is consistent.
The 172 gap and the 16,593 dictionary figure have no operands
available to recompute and remain SUPPLIED only.

**A-28 — The corrected review fixture and the benchmark dataset
were not found — UNRESOLVED (availability, §10.1).** Searched
2026-12-26: no review ZIP in the repository or the workspace
locations searched; no `.jsonl` file in the repository matches
the supplied 426,240-byte size or the A-27 SHA-256 (controls S6).
Consequence: A-27 stays SUPPLIED and the Priority-2 controls run
on the independent fixture of A-29, identified as such. Missing
premise: the corrected fixture itself, if it is to be used.

**A-29 — Freeze-then-open discovery and the g/h control, on the
independent fixture — CHECKED (Python, §10.1).** Controls S1–S2 of
`code/dta_controls.py`, all PASS. Training: 8 rows, 1 normalized
context, 2 goals, 8 proofs, exactly 2 normalized proof shapes;
discovery (n-ary anti-unification, 13 search node visits) frozen
before held-out records were opened; the discovered pair rule is
the tied pattern `pair(app(F, v0), app(F, v0))`, one hole at the
reference position. Held out, reported separately: metadata-only
2/2 matched; new slots 2/2; structurally unseen template 0/2;
rule misses 0/2 (exceptions: normalized row + empty call vector,
exact order). Family overlap 6/8 held-out rows; 4 distinct
residual vectors. g/h: identical dependent type term for `g` and
`h` in one context; `(g x, g x)`, `(h x, h x)` accepted; `(g x, h x)`
rejected under the tied rule while scope-valid and type-valid;
new slot `(k x, k x)` accepted; changed occurrence `(g x, g y)`
verified against unchanged context and goal; retyping `g` with
proof fixed: scope VALID / type INVALID, recorded separately.
`holds_on`: this fixture only (8 training rows, 8 held-out rows);
evidence class *recomputed* (Python stdlib, exact counts).

**A-30 — Exceptions, replay, and a negative break-even — CHECKED
(Python, §10.1).** Controls S3, all PASS. `INVALID_INPUT`,
`BUDGET_EXHAUSTED`, `RULE_MISS` are distinct outcomes; independent
replay from the capsule alone reconstructs every row byte-exactly.
Negative result: the archival capsule (frozen rules + per-row call
vector and rule reference + outcome vector + exception rows)
exceeds the exact dictionary over the same rows at every swept
exception rate — 22,747 vs 1,817 bytes at rate 0; 38,686 vs 22,317
at rate 0.20 — so there is no break-even in the capsule's favor on
this fixture in [0, 0.20]; per-call bookkeeping dominates at this
row size. `holds_on`: the fixture and the capsule format as
implemented in `dta_controls.py`; not a claim about other capsule
formats or larger rows.

**A-31 — Scheme comparison under a common outer encoding —
CHECKED (Python, §10.1).** Controls S4, all PASS. Canonical JSON,
description currency only: tied template 181 bytes < untied 215;
exact dictionary 4,943; DAG structural sharing (experiment-local
hash-consing; **not** production `src/alephir`) 364 bytes with
sequential id numbering, 365 with frequency numbering (wrapper
depth 0); depths 1/2: DAG 471/471 and 571/571, dictionary 5,051
and 5,159. Identifier numbering changes the price and its sign is
not fixed on this fixture. Currencies kept separate: C_search 13
node visits; C_reconstruction 176 DAG intern visits (depth 0);
C_verification = the A-30 replay. No promotion on bytes.
`holds_on`: the 12-row S4 corpus of the independent fixture.

**A-32 — The smallest real Aleph export — CHECKED (census) and
PROVED-grade kernel check for the exported file (§10.1).**
Controls S5. Census (checked JSON, *recomputed*): `fm/lean/Aleph`
at this revision has 838 `.lean` files; 603 carry imports and are
refused for standalone export (aggregate build not run); the 235
import-free files carry 8,184 declarations by regex census, 233
of them proof-bearing — the census is **not** kernel-checked.
Export (kernel-checked Lean): `UnorderedPairs.lean`, the smallest
proof-bearing import-free file (970 bytes; `unorderedPairs` def;
theorems `unordered_pairs_values`, `unordered_pairs_pos`),
compiles under the pinned Lean 4.35.0 (exit 0); axiom audit:
`unordered_pairs_values` — no axioms; `unordered_pairs_pos` —
{propext, Quot.sound}; meets the package standard. Omitted fields
(recorded): proof bodies not decomposed into ctx/goal/proof;
docstrings/comments not exported; census records kind + name +
file bytes only. `holds_on`: standalone compilation only; nothing
is claimed about the aggregate Aleph build.

**A-33 — No bridge from the DTA bound to tensor geometry —
UNRESOLVED (§10.1).** A-24 is presented as an independent control
on price/reconstruction claims. No monotonicity or encoding
theorem relating the fiber-width bound to tensor rank, slice rank,
or any §6 quantity is proved in this addendum; the missing
premise is such a bridge (same status as obligation O-4 for the
§10 framework). Until one exists, A-23–A-32 neither support nor
undermine any bound in §§6–11.

**A-34 — The extension criterion — PROVED (paper, §10.2;
necessity core in Lean).** A future batch is feasible under a
latent partition of at most `K` blocks (fixed across rows,
refining the past classes) iff its joint class count is at most
`K`. Necessity: columns are constant on latent blocks — Lean
`columns_constant_on_blocks` (axioms {propext, Quot.sound});
the injection of distinct columns into blocks is the paper step.
Sufficiency: group equal joint columns. Outputs are tables,
counted once; several latent partitions may give one table.
`holds_on`: complete rows; fixed alignment; `c ≤ K ≤ n`; the
budget `K` and alignment are shared assumptions — observations
certify `c ≤ K`, never the upper bound. The case `c > K` is
infeasible already at the past. Does not establish: anything for
partial rows (see A-38), or any tensor quantity (A-33 fence).

**A-35 — The pairwise boundary and the four-position witness —
PROVED (paper) / CHECKED (Lean, §10.2).** `K = c` forces every
past class to stay together; `K > c` separates any named pair
inside a class with one row; pairs across classes are already
separated. Global obstruction despite pairwise separability:
`n = 4, c = 1, K = 2, q = 2` — all 16 single rows feasible
(`w1_singles_feasible`, no axioms), all 6 pairs separable
(`w1_pairs_separable`, no axioms), rows `0011` + `0101` give 4
distinct columns and fail (`w1_pair_fails`, no axioms).
`holds_on`: the stated finite instance for the Lean part.

**A-36 — Earliest obstruction depth — PROVED (paper, §10.2);
witnesses CHECKED (Lean + brute force).** Maximum joint class
count at depth `r` is `Σᵢ min(sᵢ, q^r)`; earliest obstruction is
the first `r` with the sum `> K`; `K = n` never obstructs; a
failed batch at the earliest depth has every proper sub-batch
feasible. Instance `n = 5, c = 1, K = 4, q = 2`: counts by depth
`1, 2, 4, 5, 5` (`w2_depth2_max`, `w2_depth3_max`, no axioms);
explicit failing batch at depth 3 with all proper sub-batches
feasible (`w2_depth3_witness`, `w2_depth3_subbatches`, no
axioms); brute force: 0 failures at depths 1–2, 6,720 of 32,768
batches fail at depth 3 (`obstruction_checks.py` W2).
**Correction recorded:** the commissioning note says this
instance separates "depths 3 and 4"; it separates depths 2 and 3.
Depth 4 adds nothing (count capped by `n`).

### A-37 — Largest inclusion-minimal failed batch

**Statement** — PROVED (paper, §10.2); sharpness CHECKED (Lean).
The largest inclusion-minimal failed batch has `K − c + 1` rows.
Each row of a minimal batch strictly refines the running classes;
a redundant row stays redundant under further refinement. The
penultimate count is at most `K`, so `c + (m − 1) ≤ K`.
The earliest failure depth is at most this largest size, since an
earliest failed batch is itself inclusion-minimal.

**Holds On (Terms)** — Complete rows, fixed alignment and past,
`q ≥ 2`, `c ≤ K < n`, and the latent-partition model of A-34.
Batches are ordered sequences; repeated rows cannot occur in a
minimal failed batch because deleting a repetition changes no class.

**Discharges / Extends** — Extends A-34 and distinguishes the earliest
failure depth of A-36 from the largest minimal-witness size.

**Counterexamples / Excluded Scope** — countermodel: at
`n = 5, c = 1, K = 4, q = 2`, earliest failure has 3 rows and the
largest minimal witness has 4. obstructs: identifying these two
quantities, or using earliest depth as an upper bound on all minimal
witness sizes. The reverse inequality always holds. No tensor claim.

**Lean / Rust / Receipt Pointers** — Sharpness reserves one occurrence
per past class, then adds a binary unit row for each of `K − c + 1`
picked nonreserved occurrences. The batch has `K + 1` classes and
each single deletion leaves `K`. `lean4/GlobalObstruction.lean`:
`w2_minimal_batch` checks the 4-row instance (no axioms); the general
bound remains a paper proof. Python W2 checks the finite witnesses;
`docs/verification.md` records the receipts. No Rust claim.

**A-38 — The residual count and its bit charge — PROVED
(paper, §10.2); formula CHECKED against brute force on 1,360
cases; witness scale in Lean.** With `M = q^r`, the number of
distinct future tables is
`N = Σ_{Σ jᵢ ≤ K} Πᵢ S(sᵢ, jᵢ) (M)_{jᵢ}`,
`1 ≤ jᵢ ≤ min(sᵢ, M)`. Word labels may repeat across past
classes. Fixed-width charge `⌈log₂ N⌉` bits for the batch,
conditional on shared past, alignment, `K`, `q`, `r` and the
enumeration (an A-24 fiber-width instance); shared data and
code charged separately. Witness: `N = 88` at `s = [4], K = 2,
M = 4` (`count1_witness`, no axioms), 7 bits suffice and 6 do
not (`w1_bits`, no axioms), 88 feasible two-row outputs counted
directly (`w1_feasible_pairs_count`, no axioms) vs 256 uncapped
(`w1_uncapped_count`), encode/decode round trip over all 88
outputs in the Python checks; growth `16, 88, 1696, 457216` at
`r = 1, 2, 4, 8` (`count1_depth1`, `count1_depth4`). Grid:
formula = brute force for all labeled past partitions,
`n = 1..5`, `K = 1..n`, `M = 1..4` (1,360 cases, 0 mismatches,
`obstruction_checks.py` C1); max-joint formula on its grid (C2).
The enumeration is classical Stirling / falling-factorial
counting; see A-39 for prior art. No novelty claimed for the
counting itself.

**A-39 — Prior art for §10.2 — CHECKED (archive inspection).**
The DTA-3 review archive (`008_DTA3_review.zip`, supplied by
Jeremy 2026-12-26) already contains this problem statement
(`006_Muse_Aleph_Obstruction.md`) and an independent verification
(`count.py`, `results.txt`): the same formula checked against
latent-partition enumeration on the same 1,360-case grid, the
same 88 / 7-bit witness, and threshold/long-witness constructions
(276). This addendum's contribution is the Lean formalization of
the witnesses and the necessity lemma, the paper proofs of
Theorems 1–5 in the experiment's own terms, and the two
discrepancies recorded in A-36 and A-40 — not the counting,
which is the review's (and is in any case classical). The
archive states "No novelty claim" for its result; this ledger
adopts the same position.

### A-40 — Partial occurrence histories

**Statement** — CHECKED (finite countermodel, Lean + Python, §10.2);
one commissioning statement REFUTED as printed. Agreement wherever
observed is not transitive. The archive variant `01*`, `*01`, `1*0`
admits no two-block assignment, while every proper subset does.
The literal triple `01*`, `01`, `10` admits two blocks.

**Holds On (Terms)** — The archive's "partial rows" are occurrence
histories (columns in A-34's model); coordinates index observations.
Missing entries impose no constraint. Two histories can share a
block iff they agree at every coordinate observed in both. Shorter
literal words are padded with missing entries.

**Discharges / Extends** — Identifies why A-34's sufficiency proof
cannot be applied unchanged to partial histories. Feasibility becomes
a compatibility constraint problem rather than an equivalence-class
count.

**Counterexamples / Excluded Scope** — countermodel: `(1,0)` agrees
with `(1,*)`, which agrees with `(*,1)`, but the endpoints disagree.
obstructs: forming equivalence classes by agreement wherever observed.
The literal triple has compatibility `[True, False, False]` and the
assignment {history1, history2} | {history3}; it does not obstruct two
blocks. The archive's copy prints the obstructing variant. Both
readings are checked; no general partial-table counting formula is
claimed.

**Lean / Rust / Receipt Pointers** — `lean4/GlobalObstruction.lean`:
`pcompat_not_transitive`, `prows_pairwise_conflict`,
`prows_no_two_block`, and `literal_prows_two_block`, each with axiom
set {propext}. `prows_no_two_block` now checks `threeCompatible` on
the actual words for every Boolean labeling, rather than only checking
that each labeling repeats a label. Python W3 exhaustively checks
assignments, including proper subsets. Mutation and compile receipts
are in `docs/verification.md`. No Rust claim.

**A-41 — DTA-3 engineering evidence — SUPPLIED, now verified
against the archive (§10.2).** The §10.1 S6 fence (dataset and
ZIP not found) is superseded for the review archive: the ZIP
was supplied 2026-12-26 and inspected. Its `results.txt`
confirms: source 5,639 bytes; the three original failures
(`children`, `instantiate`, binder-environment) reproduced;
repaired TIED 5,969 bytes with one exception, IND 6,056, HSC
(shared DAG) 2,656; six of eleven held-out proofs repeat
training; the positive C case's wrapper + two unused binders
remove to training A's normalized proof while context and goal
still differ. Byte figures are the archive's own reported
results (read, not recomputed); the archive's mathematical
counts (88, 1,360-case grid) were independently recomputed
here and agree (A-38). Fixture results, not a corpus estimate.
Does not establish: any property of a real Lean corpus.
