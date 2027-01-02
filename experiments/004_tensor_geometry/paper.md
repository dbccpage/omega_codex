# ALEPH: Geometry, Obstruction, and the Cost of Reconstruction

**Author:** Jeremy H. Carroll
**Date:** 2026-12-26
**Version:** v0.4.0 (v0.1.0 was the assessment of the Maaz post alone;
v0.2.0 extended it to the ALEPH commission; v0.3.0 adds the DTA and
reconstruction-costs addendum, §10.1; v0.4.0 adds the
global-obstruction addendum, §10.2)
**AuthorityEffect: None.**
**Companion files:** `paper_claim_ledger.md` (every claim classified
PROVED / CHECKED / ASSUMED / CONJECTURE / REFUTED / UNRESOLVED, with
`holds_on` terms), `paper_change_log.md`, `docs/review.md` (full
review of the source post), `docs/source_transcription.md`,
`docs/aleph_crosswalk.md`, `docs/adversarial_review.md`,
`docs/openai_math_assessment.md`, `docs/verification.md`,
`lean4/TensorGeometry.lean`, `lean4/FiniteObstruction.lean`,
`lean4/LggrSlice.lean`, `lean4/DtaReconstruction.lean`,
`lean4/GlobalObstruction.lean`,
`code/checks.py`, `code/finite_checks.py`, `code/dta_controls.py`,
`code/obstruction_checks.py`.

## 1. Abstract

Tensor geometry, as presented in Maaz's "An optimization view on
tensor geometry" (2026-12-25), shows a pattern worth isolating:
admissible transformations (tensor restrictions) admit quantitative
obstruction certificates (spectral points), and those certificates
induce geometry (wire prices, metrics, Euclidean placements). This
paper asks what the weakest machinery for that pattern is, and
subjects both the source post and the pattern itself to finite,
checkable assessment. On the source: its standard mathematics
(Strassen's asymptotic spectrum, conic duality) is correctly restated
and its local arithmetic recomputes exactly, but its headline results
rest on two unproven premises (a Euclidean geometrization theorem; a
tripod inequality), one false identity (`M(2)` as a product of three
binary wires — false at the entry level; the unique bit-swap repair is
identified and proved here), and one unargued tightness step; the
sunflower claim is a conditional sketch for a restricted case, and
the VP vs VNP and Riemann hypothesis claims have no checkable content
in the post. On the pattern: in finite preorders we prove the
obstruction rule and the completeness of the unrestricted Boolean
witness family, and prove in the same breath that this completeness
is circular — evaluating the witness *is* the reconstruction problem.
Every natural restriction of the certificate family then loses
something, and we exhibit the smallest counterexamples: no single
scalar monotone is complete (3-element V-poset); additivity of
composition accounting holds iff supports are disjoint (2-atom
sharing model); a 4-point metric with separation need be neither
Euclidean- nor CAT(0)-realizable (exact Gram witness); symmetry of a
reconstruction-derived distance is an extra assumption (2-point
directed example). For the LGGR-pattern candidate `S = D_ABC(5)` vs
`T = D_AB(2) ⊕ D_AC(2) ⊕ D_BC(2)`: all flattenings agree (rank 5,
checked exactly), `sliceRank(T) ≤ 3` is proved by exhibition, the
spectral comparison `125 > 108` is exact — and the asymptotic
conclusion is nevertheless *not* established, for named reasons. For
compression, we keep discovery, description, reconstruction and
verification costs in separate currencies and exhibit one family
where the description bound is tight (`L = U = 19` bits at
`m = 500,000`) while discovery costs 500,000 probes: the quantitative
form of the difference between supplied and discovered machinery.

## 2. Research questions

**Q1.** What is the weakest machinery under which admissible
transformations admit quantitative obstruction certificates?

**Q2.** When do such certificates induce geometry, and which metric
properties (nonnegativity, symmetry, triangle inequality, separation,
Euclidean/CAT(0) realizability) are forced, which are bought, and
which are imported by the choice of evaluation?

**Q3.** What does a certificate cost — to discover, to describe, to
reconstruct from, to verify — and can any of these costs be bounded
below independently of a construction?

**Q4.** Is tensor geometry a specialization of the finite pattern
(Q1–Q3), and are the existing Aleph obstruction results (ANA-000,
projection obstruction, AlephIR demand witnesses) the same pattern at
another level? (Crosswalk: `docs/aleph_crosswalk.md`.)

## 3. Historical and mathematical provenance

**The source post.** Maaz's post (transcribed in
`docs/source_transcription.md`; fetched 2026-12-26, sha256 recorded
there) presents "tensor geometry", attributed to an OpenAI model and
to preprints [1]–[9], as having solved the matrix multiplication
exponent (`ω = 9/4`), the sunflower conjecture, VP vs VNP, and the
Riemann hypothesis. The full review is `docs/review.md`; the verdict,
compressed: the Strassen/duality exposition is standard and correct
(ledger C-01–C-07); the local arithmetic is correct wherever
recomputed (C-08–C-11); the novel load-bearing steps are the
geometrization theorem (C-15, UNRESOLVED — unproved and not stated
precisely enough to check), the CAT(0) claim (C-16), the wire
identity (C-14, REFUTED as stated, repair PROVED), the tripod
inequality (C-17, UNRESOLVED), tightness (C-18, UNRESOLVED), and a
muddled statement of duality directions (C-19, REFUTED as an
explanation, corrected in the review); the applications are a
conditional restricted sketch (sunflower, C-20) and two headlines
with no checkable content (C-21, C-22). `ω = 9/4` contradicts no
known theorem (`2 ≤ ω < 2.373`, C-24); it is unproven.

**The cited OpenAI sources.** The post's references [1]–[9] point to
the `openai/math` GitHub repository and eight preprints inside it.
This pass fetched the repository itself and inventoried it as a
primary source: see `docs/openai_math_assessment.md` (ledger A-21).
Standing rule applied there and here: a source's existence is not
its correctness; a model-generated Lean development is assessed like
any other text — by what compiles and what the proofs actually
prove.

**Historical mathematics used.** Strassen's asymptotic spectrum and
duality (ASSUMED as literature, C-06); slice rank (Tao and others;
the diagonal lower bound is A-13, ASSUMED); Schoenberg's
Gram criterion for Euclidean realizability (ASSUMED, A-07); the
CAT(0) midpoint inequality (ASSUMED as the definition in use, A-08);
Farkas/conic duality (C-05). Everything finite that this paper
*asserts* is either proved in `lean4/` or checked in `code/`.

## 4. Primitive commitment ledger

Per the commission's foundational discipline, every piece of
machinery used is declared, with its class: **(A)** supplied by the
implementation host, **(B)** required by a particular construction,
**(C)** derived from previously admitted witnesses, **(D)**
indispensability established relative to a declared demand,
**(E)** elimination unresolved.

| Machinery | Class | Notes |
|---|---|---|
| Lean 4 types, functions, `Int`, lists, inductive types | A | Host machinery. No claim is made that the *mathematics* needs types; the formalization does. |
| A declared relation `R` (reconstruction/admissibility) on a declared domain | B | Each theorem states which `R`. Reflexivity/transitivity are hypotheses where used (A-02), never ambient. |
| Monotone evaluations `F` into a linear order | B | The certificate notion. Which `F` are *independently evaluable* is the content of A-03/A-19, not an assumption. |
| Composition operations `⊕`, `⊗` | B | Meaning fixed per model (§6 model: union/intersection of atoms; tensors: direct sum/Kronecker). No law is assumed; each is proved or refuted per model (A-05). |
| Finite domains with decidable equality | B/C | What makes `decide`-checking possible. Infinite analogues are UNRESOLVED unless separately proved. |
| The counting measure on codes (bits = log₂ of code count) | D | Indispensable *relative to the fixed-width demand* of §11: the bound is a counting argument and is labelled model-relative wherever used (A-16, A-17). |
| Euclidean space, norms, CAT(0) spaces | E (as primitives) | Never primitive here: they appear only as *realizability questions* about derived distances (§7), with counterexamples fencing what is not forced. |
| Carriers/identity of slots | E | §12 shows observational agreement does not yield identity; no carrier is posited beyond the declared presentations. |

## 5. Definitions

All definitions are as in the Lean files; this section fixes the
reading. `R x y = true` (Bool-valued) means *x can be reconstructed
from y* under the declared admissible transformations (`x ≼ y`).
A **monotone** is `F` with `R x y → F x ≤ F y`. The **Boolean
witness** for target `A` is `F_A(X) = 1` if `R A X` else `0`.
`RankLE T r` (TensorGeometry.lean): `T` is a sum of ≤ `r` rank-1
tensors over `Int`. `SliceRankLE T r`: `T` is a sum of ≤ `r` slice
terms (a vector along one axis times a matrix along the other two).
For a declared demand, representation language, decoder and cost
model, `C*(X)` is the minimum attainable representation cost, split
as `C_discovery`, `C_description`, `C_reconstruction`,
`C_verification` — four currencies, never summed silently.

## 6. Theorems (dependency-ordered)

Finite results proved in this package (Lean, core only; axiom
receipts in `docs/verification.md`):

**T1 (obstruction rule).** `F(B) < F(A) → ¬(A ≼ B)` for any monotone
`F`. No hypotheses on `R`. [A-01]

**T2 (Boolean completeness).** If `R` is a preorder, the Boolean
witnesses are monotone and separate every failed reconstruction.
[A-02]

**T3 (circularity fence).** `F_A(X) = 1 ↔ A ≼ X` definitionally:
T2's family is complete and useless by itself. Usefulness =
independent evaluability, an extra condition. [A-03]

**T4 (no single scalar).** Any preorder with an incomparable pair
admits no complete single scalar monotone; the V-poset (3 elements)
is the smallest instance. [A-04]

**T5 (finite tensor core).** Strassen's decomposition (rank ≤ 7),
rank ≥ 2 for `M(2)`, `R(D₃(2)) = 2` at the same completeness,
submultiplicativity `R(T ⊗ S) ≤ R(T)R(S)` in general, instance 49.
[C-13]

**T6 (composition accounting).** In the two-atom sharing model:
subadditivity always; additivity iff disjoint supports;
multiplicativity fails for shared-obligation composition in both
directions. [A-05]

**T7 (metric separation).** The 4-cycle metric is a metric with
separation, not Euclidean-realizable (Gram witness), not
CAT(0)-realizable (midpoint argument); a 2-point directed distance
satisfies the directed triangle inequality without symmetry.
[A-06–A-10]

**T8 (wire identity, settled).** `W ≠ M(2)` (12/64 entries);
`W[a][b][c] = M(2)[σa][b][σc]` for the unique bit-swap repair `σ`
in axes A, C. [C-14]

**T9 (presentation counting).** The paired-exchange family has
exactly `m + 1` distinct presentations; the independent-exchange
family `2^m`; unordered demand costs 0 extra bits; fixed-width
ordered reconstruction costs `⌈log₂(m+1)⌉` bits; worst-case
probe identification costs exactly `m` probes. [A-16]

**T10 (false identification).** Distinct presentations can agree
under one assignment and differ under another; agreement under a
report never authorizes identity of the reported objects. [A-18]

## 7. Finite counterexamples (collected)

1. **V-poset** (3 elements): kills single-scalar completeness. [A-04]
2. **Shared atom** (2 atoms): kills additivity under sharing;
   additivity is disjointness. [A-05]
3. **4-cycle metric**: kills "metric ⇒ Euclidean" and "metric ⇒
   CAT(0)", with separation intact. [A-06–A-09]
4. **Two-point directed distance**: kills "distance ⇒ symmetric".
   [A-10]
5. **Wire product**: kills the printed identity `M(2) = W`; the
   repair needs a permutation the source does not state. [C-14]
6. **`(D, PAR)` over 𝔽₂**: a non-restriction that an entire
   reasonable monotone family cannot certify — kills "natural
   families are complete" on that corpus. [A-19]
7. **Naive 8-term decomposition of `M(2)`**: kills "reconstruction
   implies minimality" (8 reconstructs; 7 is better). [§18.11]

## 8. Exact versus asymptotic distinctions

The package keeps four levels separate throughout, because the
source post's failures live in the gaps between them: (i) *finite*
statements (rank, slice rank, single restrictions) — proved/checked
here; (ii) *asymptotic* statements (`R̃`, `≾`, `ω`) — these are
limits over tensor powers and are never inferred from a single
finite instance without the power-behaviour theorems, which are
named as obligations where missing (O-2); (iii) *spectral*
statements (values of `φ ∈ Δ_k`) — available only relative to
Strassen duality (ASSUMED) and to the existence of specific points
(C-15/C-17/C-18, UNRESOLVED); (iv) *geometric* statements — derived
from an evaluation, never intrinsic (§18.6). §8 of the commission
(the LGGR candidate) is the worked example of all four levels being
kept apart: finite facts proved, spectral arithmetic checked,
asymptotic conclusion withheld.

## 9. The LGGR-pattern candidate and its bridge obligations

`S = D_ABC(5)`, `T = D_AB(2) ⊕ D_AC(2) ⊕ D_BC(2)` (post's
`direct_sum` placement; the `AC` block sits at `C ∈ [1,3)`,
`a = c + 1` — a placement subtlety the two constructions in this
package caught by disagreeing, ledger A-11). Established: all
flattening ranks are 5 for both (CHECKED) — the local tests agree;
`sliceRank(T) ≤ 3` (PROVED, three exhibited slices);
`sliceRank(S) = 5` (ASSUMED from the literature, A-13); the
equilateral spectral comparison `5 > 3·2^{2/3}` ⟺ `125 > 108`
(CHECKED, conditional on the geometrization premise C-15). Not
established: the asymptotic obstruction, by either route — the
spectral route needs C-15; the slice-rank route needs slice rank's
behaviour under tensor powers, whose naive proof fails on mixed
slice terms (A-15). And per the crosswalk, the example is **not**
an instance of the repo's LGGR theorems (`WorldLGGRWitness` over
`PrimitiveDifference`): no bridge from slice rank or spectral values
to those witness classes is proved. Obligations: **O-2** (asymptotic
slice-rank route), **O-3** (LGGR bridge).

## 10. Compression: upper bounds, lower bounds, and the four costs

Framework (§9 of the commission), stated once and used with the
currencies separated: given a declared demand, language, decoder and
cost model, a construction gives `U(X)` (certified upper bound on
`C*_description`), an independently checkable obstruction gives
`L(X)`; `L(X) ≤ C*(X) ≤ U(X)`; equality is a certificate of
optimality *relative to the declared model*. No tensor rank is
identified with any `C*` (attack 10: `D₃(n)` has rank `n` and an
`O(log n)` description; rank-1 tensors can have arbitrarily
expensive coefficients) — any such transfer needs a proved bridge
(O-4). Instantiation (A-17): the §11 family at `m = 500,000` has
`L = U = 19` bits for description, while `C_discovery` is 500,000
probes worst-case and `C_reconstruction` is 1,000,000 row positions
— the same object, four numbers, three currencies, and the gap
between the first and the second is exactly the supplied-vs-discovered
distinction that the WSC controls (A-20, SUPPLIED) failed to charge:
both WSC implementations already knew the generating rule, so their
~6,121× and ~124,762× ratios priced a *supplied* rule as if it were
discovered. This experiment's §9 layer is experimental: production
`src/alephir` deliberately scores no MDL proxy, and nothing here
changes that (crosswalk).

### 10.1 DTA and reconstruction costs (addendum, 2026-12-26)

This subsection prices a different reconstruction problem — DTA
(demand–tableau archive) reconstruction of declaration rows — as an
*independent control* on the price claims of §10–§11. **No bridge
to tensor geometry is proved here**: no monotonicity or encoding
theorem relates the message bound below to any tensor quantity, so
nothing in this subsection raises or lowers any bound in §§6–11. It
tests whether the accounting discipline of §10 (four currencies,
codebooks charged separately, supplied rules not priced as
discovered) survives contact with a second domain. Formalization:
`lean4/DtaReconstruction.lean` (Lean 4 core only, axioms ⊆
{propext, Quot.sound} throughout); controls:
`code/dta_controls.py` (Python stdlib only, 36/36 checks PASS;
full output in `docs/verification.md`). Ledger: A-23–A-33.

**The determinedness theorem (A-23, PROVED).** Fix a family of
candidate reconstruction rules, a training observation (the list of
training inputs), and a target demand (a new input). A rule is
*compatible* when it agrees with the demanded values on every
training input; the compatible rules form the fiber of the
observation map over the training record. `determined_iff`: the
demanded answer at the new input is determined — there is a decoder
from attained observations to answers, correct on every compatible
rule — **if and only if** the demand is constant on every nonempty
compatible class. The decoder's domain is the attained observations
only; it is built by first-match scan (`decodeFirst`), whose
evaluation cost is a scan of the candidate family and is charged
as discovery, not description. No choice is used: the decoder is
`Option`-valued and partial exactly where the observation is
unattained. The total-decoder form (`determined_total_decoder`)
takes the default value as explicit data. This is the DTA
instantiation of the repo's existing descent machinery, reused,
not reproved under a new name: `Aleph.Discovery.FiberDescent`
(`fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean`) proves
`factors_iff_fiberConstant` and `no_obstruction_iff_fiberConstant`
for the general factorization form — its proof takes the default
from `[Nonempty Q]` by `Classical.choose`, which is exactly the
choice the `Option`-valued form here avoids — and the realized
form `realized_fiber_decode_iff` in
`fm/lean/Aleph/0.0.0.0.3.Obstruction.lean`. The counting and
indexing arguments below likewise instantiate
`fm/lean/Aleph/0.2.1.3.1.FiberWidth.lean`
(`factors_iff_recoverable_and_nonempty_of_nonempty_report`,
`exists_side_fin_recoverable_iff`, `binary_width_minimal`).

**Three notions the WSC-style work conflates (A-25, PROVED).**
(i) *Recovery of observed data* is free: observed data always
factors through the observation (`observed_data_recoverable`, no
axioms). (ii) *The next demanded output* is determined exactly
under the constancy condition above. (iii) *Identity of the
generating rule* is strictly stronger. Smallest counterexample,
for (ii): the two rules `id` and `fun _ => false` on `Bool` agree
on the single training row `[false]` and disagree at the new
input `true` — one training row, two rules, two values; the demand
at `true` is not determined and no decoder exists
(`two_rules_agree_train_disagree_new`). For (iii) vs (ii):
`ruleA`/`ruleB` on `Fin 4` agree on training `[0, 1]` and on the
demanded input `2`, and differ at `3` — the demand at `2` *is*
determined while the rule is not identified
(`demand_determined_rule_not_identified`). A frozen match
therefore establishes syntactic equality at specified positions
within a row, and nothing more: not the generating rule, not
equality across environments, not type-correctness of the proof.

**The message bound (A-24, PROVED).** With the observation shared,
exact recovery of the demanded value needs an additional
fixed-width message. Let `W` be the maximum, over attained fibers,
of the number of distinct demanded values in the fiber.
`message_bits_iff`: a `b`-bit scheme (encoder into `Fin (2^b)`,
decoder back) exists **if and only if** `W ≤ 2^b`; equivalently
the minimum width is `⌈log₂ W⌉` (`message_necessary` by a
constructive pigeonhole over first representatives of the fiber's
demanded values; `message_sufficient` by explicit indexing —
`idxOf` into the fiber's value list, decoded by list lookup).
Terms: the fibers are finite and attained; at least one case
exists (sufficiency is stated for `0 < k` messages — with no
attained case there is nothing to send and `Fin 0` has no
messages, the matched-emptiness clause of the canonical result);
the codebooks — the fiber value list on the sufficiency side, the
(encoder, decoder) pair on the necessity side — are **agreed
beforehand and charged separately, never inside the bound**.

**Witness ≠ separator (A-26, PROVED, finite scope only).**
`ruleC`/`ruleD` on `Fin 2`: the demand at input `1` is determined
under the full observation `[0, 1]` and not determined under the
coarsened observation `[0]`; the witness that separates the rules
under the fine observation yields no separator under the coarse
one (`witness_not_separator_for_coarser_observation`). This is a
finite two-observation fact about information, not efficiency:
**no general complexity lower bound is claimed** — nothing here
bounds the cost of *finding* a separator in general, and the
first-match decoder above is a family scan, not an efficient
separator.

**The supplied 512-row benchmark (A-27, SUPPLIED; A-28,
UNRESOLVED).** Jeremy's figures for the independently replayed
synthetic benchmark — 512 JSONL declarations, 426,240 bytes; two
normalized shapes, both seen in training; the rule's holes
`[0, 1, 1]` (a captured domain used at the same reference twice);
original DTA 49,595 bytes vs structural-sharing HSC 50,066;
untying only the repeated reference 49,601; removing the 20 id
wrappers reverses the comparison (49,135 vs 49,104); frequency
reordering of DAG identifiers shrinks the original gap to 172; a
dictionary over normalized rows (names and binder IDs retained
separately) gives 16,593 bytes in a different serialization; the
49,370-byte file labelled final is an older single-application
example; source SHA-256
`a0cf477edc148a936aec310e4f136b2837d65d3fc8927c597c84b55368d58876`
— are recorded as **fixture results, not a corpus estimate**, and
stay SUPPLIED: neither the corrected fixture from the review ZIP
(no ZIP was attached or found) nor any file matching the supplied
size or SHA was found in this repository or in the workspace
locations searched on 2026-12-26 (controls S0, S6). What was
recomputed is the figures' internal arithmetic, which is
consistent: gap 471; untying +6; wrapper removal flips the sign
(−471 → +31); mean row size 832.5 bytes exactly. The controls
below therefore run on an **independent small fixture** built by
`dta_controls.py`, identified as such wherever its numbers appear.

**Controls on the independent fixture (A-29–A-31, CHECKED).**
Discovery was frozen before any held-out record was opened (S1):
8 training rows, 1 normalized context, 2 goals, 8 proofs, exactly
2 normalized proof shapes; n-ary anti-unification (13 search node
visits) finds the tied rule `pair(app(F, v0), app(F, v0))` — one
hole, at the reference position inside both `const` slots.
Held out, reported separately: metadata-only changes 2/2 matched;
new slots (fresh references) 2/2 matched; structurally unseen
template 0/2; rule misses 0/2, kept as exceptions carrying the
normalized row and an empty call vector, in exact order. Family
overlap: 6 of 8 held-out rows share a training shape (only the
unseen template is shape-disjoint); 4 distinct residual vectors,
one per captured reference. The g/h control (S2): in one context,
`g` and `h` carry the *identical* dependent type term; `(g x, g x)`
and `(h x, h x)` are accepted under the tied rule, `(g x, h x)` is
rejected — while remaining scope-valid and type-valid (a rule
miss, not an invalid input); a new slot `(k x, k x)` is accepted;
the changed occurrence `(g x, g y)` verifies against the
unchanged context and goal; retyping `g` with the proof text
fixed gives scope VALID / type INVALID, recorded separately.
Exceptions (S3): `INVALID_INPUT`, `BUDGET_EXHAUSTED` and
`RULE_MISS` are three distinct outcomes; independent replay from
the capsule alone reconstructs every row byte-exactly. The
break-even test is a **negative result**: the archival capsule
(frozen rules + one call vector and one rule reference per row +
outcome vector + exception rows) is larger than the exact
dictionary over the same rows at *every* swept exception rate,
including 0 (22,747 vs 1,817 bytes at rate 0; 38,686 vs 22,317 at
rate 0.20) — on rows this small the per-call bookkeeping
dominates, and no exception rate in [0, 0.20] rescues it.
Scheme comparison under the common outer encoding (S4, canonical
JSON; description currency only): tied template 181 bytes vs
untied 215; exact dictionary 4,943; DAG structural sharing
(experiment-local hash-consing, *not* production `src/alephir`)
364 with sequential identifier numbering and 365 with frequency
numbering at wrapper depth 0 — numbering changes the price and
its sign is not fixed — rising to 471/471 at depth 1 and 571/571
at depth 2, while the dictionary grows 4,943 → 5,051 → 5,159.
The four currencies stay separate: C_search = 13 discovery node
visits; C_description = the byte figures above; C_reconstruction
= 176 DAG intern visits at depth 0; C_verification = the S3
replay. No scheme is promoted on byte savings.

**The smallest real Aleph export (A-32, CHECKED census;
kernel-checked Lean for the export).** `fm/lean/Aleph` holds 838
`.lean` files at this revision; 603 carry imports and are refused
for standalone export (kernel-checking them needs the aggregate
build, not run here). The 235 import-free files were censused as
checked JSON (regex declaration census: 8,184 declarations, 233
proof-bearing files — *not* kernel-checked). The export itself is
the smallest proof-bearing import-free file:
`UnorderedPairs.lean` (970 bytes; 1 def, 2 theorems). It compiles
under the pinned toolchain (exit 0), and its axiom audit —
`unordered_pairs_values`: no axioms; `unordered_pairs_pos`:
{propext, Quot.sound} — meets this package's standard. Omitted
fields, recorded: proof bodies are not decomposed into the
fixture's ctx/goal/proof schema (tactic proofs do not map onto
it); docstrings and comments are not exported; the census records
declaration kind, name, and file bytes only.

### 10.2 How many observations does a global obstruction need? (addendum, 2026-12-26)

A finite control, self-contained. It is **not** a tensor result and
no bridge to §§6–9 is claimed (the A-33 fence applies unchanged).
Its question is the one the DTA controls keep meeting in miniature:
two occurrences can agree on every observed row without any
equality being forced. What, exactly, can be omitted — and how many
further observations can a global obstruction hide behind?

**Model (all assumptions shared and explicit).** `n ≥ 1` aligned
occurrences. Each complete observation (row) supplies one of
`q ≥ 2` values at each occurrence. The past rows give each
occurrence a column history; occurrences with equal histories form
`c` past classes of sizes `s_1, …, s_c` (empty history: one class,
`c = 1`). The model permits a single latent partition of at most
`K` blocks, fixed across all rows, refining the past classes; a row
assigns an arbitrary symbol to each block, and separate blocks may
take equal values in a row. Assume `c ≤ K ≤ n`; if `c > K` no
latent partition extends the past at all (the past itself is the
obstruction). The budget `K` and the cross-row alignment are
**shared assumptions**: observations certify the lower bound
`c ≤ K` and can never certify the upper bound `K`. A future batch
is an ordered sequence of `r` further complete rows (repetition
allowed); its *joint class count* is
the number of distinct joint columns (past history concatenated
with the batch's values at that occurrence). Outputs are tables of
columns; two latent partitions giving the same table are one
output, counted once.

**Theorem 1 (extension criterion) — PROVED (paper; necessity also
Lean, sufficiency by the grouping construction).** A future batch
is feasible — realized by some latent partition of at most `K`
blocks — iff its joint class count is at most `K`. Necessity: a
row is constant on each latent block, so a column is constant on
each block, so distinct joint columns inject into blocks
(Lean: `columns_constant_on_blocks`). Sufficiency: group
occurrences by equal joint columns; that is a partition into
(joint class count) blocks, it refines the past classes because
joint histories extend past histories, and reading each block's
symbol off any of its columns realizes the batch. This is the
fiber-constancy pattern of A-23 / `FiberDescent` at the level of
columns: feasibility is constancy of the demand (the table) over
the fibers of the joint-history map, with the partition read off
the fibers.

**Theorem 2 (pairwise boundary) — PROVED (paper; witness in
Lean).** If `K = c`, no past class can ever split: every feasible
future keeps each past class in one block. If `K > c`, any named
pair of occurrences inside one past class can be separated by a
single future row (split one occurrence off; the joint count rises
by one, to at most `c + 1 ≤ K`). Pairs in different past classes
are already separated by the past. Nevertheless a strict global
restriction can survive when every pair is separable: at
`n = 4, c = 1, K = 2, q = 2`, all 16 single rows are feasible and
all 6 pairs can differ, yet the two rows `0011`, `0101` jointly
produce 4 distinct columns and fail (Lean: `w1_singles_feasible`,
`w1_pairs_separable`, `w1_pair_fails`). Pairwise separability is a
local test; the obstruction is global.

**Theorem 3 (earliest obstruction depth) — PROVED (paper;
witnesses Lean + brute force).** At depth `r` the maximum joint
class count is `Σᵢ min(sᵢ, q^r)`: inside past class `i` the batch
columns are length-`r` words, at most `q^r` of them and at most
`sᵢ`; classes are independent, and the bound is attained by
assigning distinct words greedily in each class. The earliest
possible obstruction is therefore the first `r` with
`Σᵢ min(sᵢ, q^r) > K`. If `K = n` this never happens (the sum is at
most `Σᵢ sᵢ = n`). A failed batch at the earliest depth has every
proper sub-batch feasible: deleting a row merges columns, and at
the earliest depth the depth-`r−1` maximum is already `≤ K`.
*Correction to the commissioning note:* at `n = 5, c = 1, K = 4,
q = 2` the counts by depth are `1, 2, 4, 5, 5`, so the separation
is between depths **2 and 3**, not 3 and 4 — depth 3 is the
earliest obstruction, and depth 4 adds nothing (the count is
already capped by `n`). Lean: `w2_depth2_max`, `w2_depth3_max`,
`w2_depth3_witness` (an explicit 3-row batch with 5 distinct
columns), `w2_depth3_subbatches`. Brute force agrees: no failed
batch at depths 1–2; 6,720 of 32,768 batches fail at depth 3.

**Theorem 4 (largest inclusion-minimal failed batch) — PROVED
(paper; sharpness witness in Lean).** Fix the past and
`c ≤ K < n`. An inclusion-minimal failed batch has at most
`K − c + 1` rows, and `K − c + 1` is attained. Order a minimal
failed batch's rows arbitrarily; each row must strictly refine
the running partition of occurrences into joint classes — a row
that does not refine is redundant, and a redundant row stays
redundant under further refinement (refinement only merges
fewer columns later; formally, if a row does not change the
column partition, deleting it from any super-batch leaves the
final partition unchanged). So if the batch has `m` rows, the
class count climbs from `c` by at least 1 per row; the penultimate
count is at most `K` (every proper sub-batch is feasible), the
final count is at least `K + 1`, hence `c + (m − 1) ≤ K`, i.e.
`m ≤ K − c + 1`. Sharpness: reserve one occurrence in each past
class; pick `K − c + 1` of the remaining `n − c` occurrences
(possible since `K < n`); for each picked occurrence add the
binary row with a `1` there and `0` elsewhere. The batch has
`K + 1` classes; deleting any one row merges exactly the picked
occurrence's column into the reserved all-zero column and leaves
`K`. At `n = 5, c = 1, K = 4`: 4 rows (Lean: `w2_minimal_batch`).
The earliest failure (Theorem 3: 3 rows at depth 3 in this
instance; 2 rows in the four-position witness) and the largest
minimal witness (4 rows) are different quantities. The earliest
failure depth is always at most the largest minimal-witness size:
an earliest failed batch is itself inclusion-minimal. The inequality
can be strict, as this 3-versus-4 example shows.

**Theorem 5 (residual count) — PROVED (paper; witness scale in
Lean; formula verified against brute force on 1,360 cases).** Put
`M = q^r`. The number of distinct future tables is

`N = Σ_{Σ jᵢ ≤ K} Πᵢ S(sᵢ, jᵢ) · (M)_{jᵢ}`,

`1 ≤ jᵢ ≤ min(sᵢ, M)`, `S` Stirling numbers of the second kind,
`(M)_j` the falling factorial. Reason: inside class `i` a table is
a partition of its `sᵢ` occurrences into `jᵢ` nonempty subblocks
(`S(sᵢ, jᵢ)` ways) together with an injective assignment of the
`M` future words to the subblocks (`(M)_{jᵢ}` ways); word labels
may repeat across different past classes, whose past histories
already keep their columns distinct; the global cap is
`Σ jᵢ ≤ K`. This is a count of **tables**, not of latent
partitions. Conditional on the shared past, alignment, `K`, `q`,
`r` and the enumeration, the batch costs `⌈log₂ N⌉` fixed bits
(the A-24 fiber-width bound applied to this fiber; codebook and
shared data charged separately, never inside the bound). At the
four-position witness (`s = [4]`, `K = 2`, `r = 2`, `M = 4`):
`N = S(4,1)(4)₁ + S(4,2)(4)₂ = 4 + 84 = 88`; 7 bits suffice, 6 do
not (`64 < 88 ≤ 128`); removing the cap — equivalently, allowing
an unrelated 2-block partition per row — gives `256` outputs and
8 bits (Lean: `count1_witness`, `w1_bits`,
`w1_feasible_pairs_count`, `w1_uncapped_count`; encode/decode
round trip over all 88 outputs in the Python checks). Growth at
the same class: `N = 16, 88, 1696, 457216` at `r = 1, 2, 4, 8`
(Lean: `count1_depth1`, `count1_depth4`). The formula and the
brute-force enumeration of distinct tables agree on the full grid
of labeled past partitions for `n = 1..5`, `K = 1..n`, `M = 1..4`
— 1,360 cases, no mismatch (`code/obstruction_checks.py`, C1);
the max-joint formula of Theorem 3 agrees on its grid (C2). The
counting is classical (Stirling / falling-factorial enumeration);
the same formula and grid were already present in the DTA-3
review archive's `count.py` (see A-39). No novelty is claimed for
the enumeration; the Aleph framing — obstruction depth and
minimal-witness size as separate quantities, charged against a
shared-assumption budget — is the author's, and is labelled
framing, not established novelty.

**Partial rows: the exact step that fails — CHECKED (finite
countermodel, Lean + Python).** Allow missing entries. Two partial
histories may share a block only if they agree wherever both are
observed. In this paragraph the archive's "partial rows" are written
horizontally but denote occurrence histories (columns in the model);
their coordinates index observations, not latent blocks. That relation
is **not transitive** — `(1,0)` agrees with
`(1,*)`, `(1,*)` agrees with `(*,1)`, but `(1,0)` and `(*,1)`
disagree (Lean: `pcompat_not_transitive`) — so the sufficiency
step of Theorem 1, "group equal combined histories", has no
equivalence classes to group by, and both the partition step and
the counting formula break; feasibility for partial rows is a
constraint problem, not a class count. The archive-variant rows
`01*`, `*01`, `1*0` pairwise conflict, admit no 2-block
assignment, and every proper subset admits one (Lean:
`prows_pairwise_conflict`, `prows_no_two_block`; subset direction
by exhaustive search in the Python checks, W3). *Discrepancy,
recorded:* the commissioning note prints the rows as `01*`, `01`,
`10`; under the same compatibility relation that literal triple
does **not** obstruct 2 blocks (the first two rows agree wherever
both are observed, so they share a block and the third takes the
other). The obstructing triple is the archive variant; both
readings are machine-checked in W3.

**Relation to the DTA-3 engineering evidence — SUPPLIED (A-41).**
The review archive (`008_DTA3_review.zip`, now supplied) confirms
the narrative the §10.1 addendum had to leave open: the submission
failed as uploaded (`children`, `instantiate`, and the
binder-environment check), a reviewer repaired it, and on 13
synthetic JSONL declarations (5,639 bytes) the repaired counts are
TIED 5,969 with one exception, independent holes 6,056, shared DAG
(HSC) 2,656 — matching Jeremy's supplied figures. Six of eleven
held-out proofs repeat training. The positive C case carries a
wrapper and two unused binders; removing them makes its normalized
proof equal to A's while its context and goal still differ — one
more instance of this section's point: observed agreement does not
force a persistent tie. These are fixture results, not a corpus
estimate, and nothing here is a measured compression of Lean.

## 11. Computational results

- Lean (4.35.0, core only, five files): all theorems compile;
  `#print axioms` receipts show dependencies ⊆ {propext, Quot.sound}
  for every result, several at [propext] or none; no `sorryAx`, no
  `Classical.choice` (one near-miss — core's `BEq (Fin n)` routes
  through it — was found by the audit and removed, A-04 note).
- Python (stdlib, exact arithmetic): `code/checks.py` — 11 checks on
  the source post (all pass). `code/finite_checks.py` — §7 Gram
  (pass), §8 flattenings and the 125 > 108 comparison (pass), §11
  numbers and small-`m` enumerations (pass), §13 𝔽₂ discovery
  experiment (pass; findings in A-19). `code/dta_controls.py` —
  §10.1 controls (36/36 pass). `code/obstruction_checks.py` —
  §10.2 witnesses and counting grids (35 checks, all pass,
  including the 1,360-case formula-vs-brute-force grid). Full
  outputs: `docs/verification.md`.

## 12. Relationship to existing Aleph mathematics

Full crosswalk: `docs/aleph_crosswalk.md`. Summary: the obstruction
rule and Boolean completeness are the order-theoretic shadows of
ANA-000's functional obstruction kernel and of
`AlephIR/DemandCheck`'s demand witnesses — the repo already
*practices* the restriction that A-03 proves necessary. The
single-scalar counterexample is the minimal form of GS-000's
unweighted-score caveat. The §12 example is the two-element shadow
of projection obstruction (fiber non-constancy). The §8 example is
not an LGGR theorem (O-3). The §9 layer does not touch
`src/alephir`. Candidates for canonical Aleph, and what must remain
experimental, are listed in the change log and in the report to the
commissioner.

## 13. Independent adversarial review

`docs/adversarial_review.md` gives all sixteen commissioned attacks
a disposition: strongest form, smallest counterexample or repair,
the failed premise, the resulting obligation. Headlines: attacks 1,
3, 5, 8, 14 are REFUTED by finite counterexamples in this package;
attack 2 is refuted on the §13 corpus; attacks 9, 12, 13 are fenced
with the exact missing premise named; attack 15 (a checker
authorizing itself) is the circularity fence A-03 applied to this
package itself — hence `AuthorityEffect: None` throughout, and
verification by two independent implementations (Lean kernel;
Python) of claims neither of which the other produced.

## 14. Negative results

1. No complete, independently evaluable, *general* certificate
   family exists at the level of §19's unrestricted target: the
   complete family is circular (A-03), single scalars fail (A-04),
   and a reasonable five-family union is already incomplete on an
   8-tensor corpus (A-19(iii)).
2. The source post does not establish `ω = 9/4`, the sunflower
   conjecture, VP vs VNP, or the Riemann hypothesis (C-15–C-22).
3. The §8 candidate does not, in this pass, yield an asymptotic
   obstruction by any route whose premises are all established
   (A-15).
4. Within the §13 corpus, slice rank never separated anything that
   flattenings + rank did not — at this size the "stronger joint
   certificate" that succeeded was tensor rank (on `(PAR, D)`), not
   slice rank. Bounded result; the search space is stated in
   `finite_checks.py`.

## 15. Remaining research obligations

- **O-1.** Prove or refute the tripod inequality and the
  geometrization statement from the fetched OpenAI sources
  themselves (assessment in `docs/openai_math_assessment.md`);
  until then C-15/C-17 stay UNRESOLVED.
- **O-2.** Slice rank under tensor powers: a correct proof (or
  counterexample) of the needed submultiplicativity, and the
  `D(r_m)` factor bound, to settle A-15.
- **O-3.** A bridge theorem (or a proof that none exists) between
  the §8 example and the repo's LGGR witness classes.
- **O-4.** Any bridge from a tensor invariant to a §9 cost
  quantity. None is currently available; the default is refusal.
- **O-5.** The sharp finite lower bound `R(M(2)) ≥ 7`
  (Hopcroft–Kerr/Winograd) formalized, to replace the ASSUMED part
  of C-03.
- **O-6.** Reconcile §11 terminology with ANA-007-FIN-OBS-CALC
  before either side cites the other.
- **O-7.** §14 reflexive descent, beyond this pass's scope note:
  which of this package's own primitives (Bool-valued `R`, linear
  orders, the counting measure) can themselves be eliminated or
  reconstructed, and the second-order obstructions met on the way.
  Not attempted here beyond the commitment ledger (§4); recorded
  honestly as untouched, not as failed.

## 16. Reproduction instructions

```
# Lean (pinned toolchain, not on PATH)
cd experiments/tensor_geometry/lean4
~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean TensorGeometry.lean
~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean FiniteObstruction.lean
~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean LggrSlice.lean
~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean DtaReconstruction.lean
~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean GlobalObstruction.lean

# Python (stdlib only, exact arithmetic; continuing from lean4 above)
cd ../code
python3 checks.py          # the Maaz-post checks
python3 finite_checks.py   # sections 7, 8, 9, 11, 13
python3 dta_controls.py    # section 10.1 controls
python3 obstruction_checks.py  # section 10.2 (W1-W3, C1-C3; D1
                           # runs when DTA3_RESULTS points at the
                           # review archive's results.txt)
python3 -m unittest test_obstruction_checks.py  # archive-input regressions
```

Expected: five clean Lean compiles whose only output is the
`#print axioms` lines recorded in `docs/verification.md`, and
Python runs ending in `ALL CHECKS PASSED` with exit code 0.

## 17. Claim ledger

`paper_claim_ledger.md`: C-01–C-24 (the source assessment) and
A-01–A-41 (this commission and its addenda), each classified
PROVED / CHECKED / ASSUMED / CONJECTURE / REFUTED / UNRESOLVED with
evidence class and `holds_on` terms. Where this paper's prose and
the ledger disagree, the ledger governs.
