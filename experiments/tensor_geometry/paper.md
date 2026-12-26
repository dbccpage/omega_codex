# ALEPH: Geometry, Obstruction, and the Cost of Reconstruction

**Author:** Jeremy H. Carroll
**Date:** 2026-12-26
**Version:** v0.2.0 (v0.1.0 was the assessment of the Maaz post alone;
this edition extends it to the ALEPH commission)
**AuthorityEffect: None.**
**Companion files:** `paper_claim_ledger.md` (every claim classified
PROVED / CHECKED / ASSUMED / CONJECTURE / REFUTED / UNRESOLVED, with
`holds_on` terms), `paper_change_log.md`, `docs/review.md` (full
review of the source post), `docs/source_transcription.md`,
`docs/aleph_crosswalk.md`, `docs/adversarial_review.md`,
`docs/openai_math_assessment.md`, `docs/verification.md`,
`lean4/TensorGeometry.lean`, `lean4/FiniteObstruction.lean`,
`lean4/LggrSlice.lean`, `code/checks.py`, `code/finite_checks.py`.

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

## 11. Computational results

- Lean (4.35.0, core only, three files): all theorems compile;
  `#print axioms` receipts show dependencies ⊆ {propext, Quot.sound}
  for every result, several at [propext] or none; no `sorryAx`, no
  `Classical.choice` (one near-miss — core's `BEq (Fin n)` routes
  through it — was found by the audit and removed, A-04 note).
- Python (stdlib, exact arithmetic): `code/checks.py` — 11 checks on
  the source post (all pass). `code/finite_checks.py` — §7 Gram
  (pass), §8 flattenings and the 125 > 108 comparison (pass), §11
  numbers and small-`m` enumerations (pass), §13 𝔽₂ discovery
  experiment (pass; findings in A-19). Full outputs:
  `docs/verification.md`.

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

# Python (stdlib only, exact arithmetic)
cd experiments/tensor_geometry/code
python3 checks.py          # the Maaz-post checks
python3 finite_checks.py   # sections 7, 8, 9, 11, 13
```

Expected: three clean Lean compiles whose only output is the
`#print axioms` lines recorded in `docs/verification.md`, and two
`ALL CHECKS PASSED` runs with exit code 0.

## 17. Claim ledger

`paper_claim_ledger.md`: C-01–C-24 (the source assessment) and
A-01–A-22 (this commission), each classified
PROVED / CHECKED / ASSUMED / CONJECTURE / REFUTED / UNRESOLVED with
evidence class and `holds_on` terms. Where this paper's prose and
the ledger disagree, the ledger governs.
