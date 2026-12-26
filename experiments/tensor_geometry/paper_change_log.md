# Change log — tensor_geometry

## v0.1.0 — 2026-12-26 (the Maaz assessment)

**Provenance.** Commissioned by Jeremy Carroll: develop a COGOPS-style
assessment of Muhammad Maaz, "An optimization view on tensor geometry"
(blog post, December 25, 2026), inside `experiments/tensor_geometry/`,
one branch (`arlo/tensor-geometry`), one PR, no merge. Base:
`5167740bbe1049fcd33866fd06650e0ba16cfd7f` (origin/main at build time;
main was `ba857ce6` earlier that morning and had moved).

**Source.** Fetched 2026-12-26: `page.html` 77,213 bytes, sha256
`0035b6dbfa432996cb72a07239400a0a3b899363654c82eb046c2a087d131ee2`;
extracted text ~8,816 words. Used from the saved copies, not refetched.

**Built.**
- `docs/source_transcription.md` — full transcription with provenance
  header; the one image (Williams implication diagram) and four inline
  SVG figures described, not reproduced; references [1]–[17] listed
  with the page's own link targets (the eight "OpenAI Math Release
  preprints" are PDFs under `github.com/openai/math/preprints/…`;
  [13]–[15] carry real DOIs).
- `docs/review.md` — the critical review: standard mathematics
  (§1), correct local arithmetic (§2), gaps G1–G7 (§3), summary (§4).
- `lean4/TensorGeometry.lean` — `Tensor3`, `RankLE`, `M2` (formula
  form), Strassen's decomposition (`strassen_eq`, `M2_rank_le_7`),
  rank-1/rank-0 impossibility by entry arguments, `D3 2` both
  directions, Kronecker product on product index types with general
  submultiplicativity (`RankLE_kron`, instance 49), and the wire
  product: `wire_product_ne_M2` (witness `(2,2,0)`) and the repair
  `wire_perm`. Core only; axioms ⊆ {propext, Quot.sound} throughout.
  Two compile iterations were needed: core lemma names are the
  `Int.*`/`Nat.*` forms (generic algebra names are not in root
  scope), and the `prod3` reassociation direction and the
  `sumList_map_combine` unfolding needed correction.
- `code/checks.py` — 11 exact checks, all PASS (recorded in
  `docs/verification.md`), including the S/T flattening ranks
  (64/129 on all axes, exact rational elimination) and the wire
  census (12/64 entries differ; exactly 1 of 8 bit-swap repairs;
  exactly 8 of 13,824 within-axis permutations repair, identity not
  among them).
- `paper.md` (v0.1.0), `paper_claim_ledger.md` (Part I),
  `docs/verification.md`.

**Verification.** Lean 4.35.0 standalone compiles, exit 0, no errors;
`#print axioms` as recorded. Python 3.12.3, `checks.py` exit 0.

## v0.2.0 — 2026-12-26 (the ALEPH extension)

**Commission.** Jeremy's long-horizon ALEPH commission (§§0–20),
extending v0.1.0 in the same directory and branch. Priorities executed
in the commissioned order; §14 (reflexive descent) is recorded as
obligation O-7, untouched beyond the commitment ledger, rather than
performed superficially.

**Built.**
- `lean4/FiniteObstruction.lean` (§§5, 6, 7, 11, 12): obstruction
  rule; Boolean-witness monotonicity, separation values, and the
  circularity fence; the V-poset with `no_single_scalar_monotone_V`;
  the two-atom sharing model (subadditivity, additivity iff
  disjoint, multiplicativity failures); the 4-cycle metric with all
  metric axioms and the ×4-scaled Gram witness `vᵀ(4B)v = −16`; the
  directed two-point distance; `presSwap_injective` and
  `presBits_injective_at` for all `m`; the Slot false-identification
  example. Compile iterations of note: (i) `Rat` `decide` is
  kernel-stuck (well-founded `Nat.gcd` inside rational arithmetic) —
  the Gram argument was moved to the ×4 integer scaling in Lean and
  the rational form checked in Python instead; (ii) the first
  `boolWitness_mono` and `presBits` proofs needed restructuring
  around `let`-bound indices; (iii) the axiom audit caught core's
  `BEq (Fin n)` routing through `Classical.choice` — `RV` now
  compares `.val`s, and every result in the file is
  `Classical.choice`-free.
- `lean4/LggrSlice.lean` (§8): `SliceRankLE`, `T5_sliceRank_le_3`
  (three exhibited slices, 125 entries), `S5_sliceRank_le_5`.
  **Construction catch:** the first block formula for `T` disagreed
  with the iterated `direct_sum` construction on 4 entries — under
  the post's placement the `AC` wire sits at `C ∈ [1,3)` with
  `a = c + 1`, not at `C ∈ [2,4)` with `a = c`. The Lean file and
  the Python check were both corrected to the `direct_sum`
  construction, and check (B1) now pins the agreement at 125/125.
- `code/finite_checks.py`: (§7) C4 Gram over ℚ with the PSD contrast
  case; (§8) flattening ranks 5/5 for `S` and `T` on all axes, and
  the `125 > 108` cubing comparison; (§11) the `m = 500,000` numbers
  (19 bits / 500,000 probes / 500,000 bits) plus small-`m`
  enumeration of both presentation families; (§9) the `U = L = 19`
  instance with the four costs printed separately; (§13) the 𝔽₂
  discovery experiment: 8-tensor corpus, exhaustive restriction truth
  table (4,096 map triples per pair), five candidate monotone
  families validated against the table — findings: flattenings fail
  and tensor rank separates on `(PAR, D)`; no family separates
  `(D, PAR)`. All checks PASS; output in `docs/verification.md`.
- `docs/aleph_crosswalk.md` (§§4, 9, 12, 16): owners inspected at
  the pinned base via the git tree (`src/alephir`,
  `fm/lean/AlephIR`, ANA-000, ProjectionObstruction, LGGR modules);
  statement-by-statement mapping, including the two refusals: the
  §8 example is not labelled an LGGR theorem (no bridge), and the
  §9 layer does not touch `src/alephir` (whose crate header states
  it does not score an MDL proxy).
- `docs/adversarial_review.md` (§18): all sixteen attacks with
  dispositions.
- `docs/openai_math_assessment.md`: inventory and assessment of the
  fetched `openai/math` repository (companion to ledger A-21).
- `paper.md` restructured to "ALEPH: Geometry, Obstruction, and the
  Cost of Reconstruction" with the seventeen required components;
  the Maaz review remains as the provenance section and in full in
  `docs/review.md`. `paper_claim_ledger.md` extended (Part II,
  A-01–A-22), not replaced.

**Verification.** All three Lean files compile clean at Lean 4.35.0
(exit 0); axiom receipts in `docs/verification.md` — every result
depends only on `propext`/`Quot.sound` or fewer; no `sorryAx`, no
`Classical.choice`. Both Python runners exit 0 with ALL CHECKS
PASSED. No repository files outside `experiments/tensor_geometry/`
were modified; the two pre-existing unpushed branches in this clone
(`arlo/rsi-005-cogops-paper`, `arlo/sciences-tree-reduction`) were
not touched.

**Open obligations carried forward** (paper §15): O-1 geometrization/
tripod from the primary sources; O-2 slice rank under tensor powers;
O-3 LGGR bridge; O-4 rank-to-cost bridge (default: refusal); O-5
`R(M(2)) ≥ 7` formalized; O-6 ANA-007 terminology reconciliation;
O-7 reflexive descent.
