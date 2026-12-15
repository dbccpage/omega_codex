# GLM package — developed solutions

The combined handoff is [`aleph_developed.md`](aleph_developed.md), §§7–12, and §14 for the reply `responses_glm.md`. This file remains the GLM-only pass on the vendored package. Section 13 of that note is the criterion algebra, which this file does not contain. Section 14 of that note is the reply, proved there.

The package is a vendored Init-only slice of Aleph at `dbccpage/omega_codex` revision `44c8016b6aeeeac6b95c7d5e09e56a1899dc4950`, plus `archive/archive_glm/src-20261213-g15-wit-synthesis.lean`. This note writes the theorems that file adds, at the level of the proofs. It does not repeat the ten-vocabulary catalogue in the synthesis.

**Excerpt** means the declaration is in `archive/archive_glm/src-20261213-g15-wit-synthesis.lean` or in a vendored module named below. **Receipt** means the claim is the text of `archive/archive_glm/src-20261213-g19-rct-build-receipt.txt`. That build was not rerun. **Argument** means the proof is the one written here. **Cited** means the synthesis names an owner that is not in the package. **Open** means unproved here.

Toolchain recorded in the package: `leanprover/lean4:v4.33.0`.

---

## 1. The descent boundary

Let `π : X → R` and `ν : X → Q`.

**Fibre constancy** is `π a = π b → ν a = ν b`.

**Factors** means there exists `d : R → Q` with `d (π x) = ν x` for every `x`.

An **obstruction pair** is `π a = π b` and `ν a ≠ ν b`. The vendored name is `Aleph.Obstruction.O`.

**Theorem (Excerpt, `fiberConstant_of_factors`).** If `π` and `ν` factor, then `ν` is fibre-constant.

**Proof.** From `d ∘ π = ν` and `π a = π b`, conclude `ν a = d (π a) = d (π b) = ν b`. The proof uses the decoder and congruence. The receipt class for this direction is the axiom-free class. The file does not call `Classical.choice`.

**Theorem (Excerpt, `factors_of_fiberConstant`).** Assume `Nonempty Q`. If `ν` is fibre-constant, then `π` and `ν` factor.

**Proof as written.** The decoder on a report value `r` is `ν` of a chosen preimage when a preimage exists, and a chosen default element of `Q` otherwise. On an actual `π a`, a preimage exists, namely `a`. Fibre constancy says `ν` of the chosen preimage equals `ν a`.

The default is why `Nonempty Q` is a hypothesis. The choice of preimage is why this direction is the classical one. The synthesis cites `Aleph.Discovery.FiberDescent.fiberConstant_not_factors_empty_demand` for the empty-demand counterexample. That file is not in this package. The shape of the gap is: fibre constancy does not build a function `R → Q` when `Q` has no element to use off the image.

**Theorem (Excerpt, `factors_iff_fiberConstant`).** With `Nonempty Q`, factoring and fibre constancy are equivalent.

**Theorem (Excerpt, `no_O_iff_fiberConstant`).** There is no obstruction pair if and only if `ν` is fibre-constant.

The file's comment calls this direction constructive. The proof does not match that comment. The forward half takes `π a = π b` and branches with `by_cases` on `ν a = ν b`. The crosswalk records the footprint `propext`, `Classical.choice`, `Quot.sound` for this declaration. What is axiom-free in the descent block is the decoder-to-constancy direction, and the direct blocking argument already in the vendored `O_blocks_factors`: an exhibited pair is incompatible with every decoder.

**Theorem (Argument).** No obstruction pair means: equal reports imply `¬¬ (ν a = ν b)` as soon as one refuses to case-split on equality. With stable equality, that is fibre constancy. A total decoder is a further step, and it is the step that spends `Nonempty Q`.

---

## 2. The kernel pattern

**Kernel relation** of `π`: `π a = π b`.

**Kernel pattern**, when equality on `R` is decidable: the Boolean function `(a, b) ↦ decide (π a = π b)`.

**Theorem (Excerpt, `kernelPattern_eq_iff`).** Two reports have the same kernel pattern if and only if they identify the same pairs.

**Proof.** Equal Boolean functions agree at each pair, and `decide` recovers the proposition. Conversely, if the relations agree, both `decide` calls are `true` together or `false` together, so the Boolean functions are equal.

The pattern is a normal form for the kernel relation. It is not a normal form for the report values. Two reports can identify the same pairs and take different values. Section 3 is the witness.

**Theorem (Excerpt, `factors_congr_kernel`).** Assume `Nonempty Q`. If `π` and `π'` identify the same pairs, then `ν` factors through `π` if and only if `ν` factors through `π'`.

**Proof.** Fibre constancy mentions the report only through equality of values. The two constancy statements are equivalent. Each is equivalent to factoring by §1, and that equivalence spends `Nonempty Q`.

**Refines** `p` refines `q` when `p a = p b` implies `q a = q b`. A finer report has a smaller kernel.

**Theorem (Excerpt, `postprocess_coarsens`).** `π` refines `g ∘ π`.

**Theorem (Excerpt, `obstruction_persists_coarsening`).** An obstruction pair for a finer report remains an obstruction pair for a coarser report, with the same demand.

**Theorem (Excerpt, `joint_repair`, `joint_coarsest`).** The joint `⟨π, ν⟩` factors the demand, by the vendored `joint_adequate`. Any report that refines both `π` and `ν` refines the joint.

Postprocessing cannot repair a collision. Refinement can. The joint is the coarsest report that still carries both.

The synthesis says the pattern matches `Aleph.FiniteReport.canonicalLabels`. **Cited, open as a bridge.** That owner was read by the investigator and is not in this package. `kernelPattern_eq_iff` does not by itself prove the match.

---

## 3. The separating witness

Let vertices and edges be `Fin 3`. The cycle is `0 → 1 → 2 → 0`. Source of edge `e` is `e`. Target of edge `0` is `1`, of `1` is `2`, of `2` is `0`.

`C0` and `C1` are `Fin 3 → ℤ`.

\[
(d_0 f)(e) = f(\mathrm{tgt}\, e) - f(\mathrm{src}\, e),
\qquad
(d_0^{\times 2} f)(e) = 2 \cdot (d_0 f)(e).
\]

**Theorem (Excerpt, `d0_d0twice_same_kernel`).** `d0 f = d0 g` if and only if `d0×2 f = d0×2 g`.

**Proof.** Forward: multiply by `2`. Backward: `2x = 2y` in `ℤ` implies `x = y`, edgewise.

**Theorem (Excerpt, `d0_d0twice_same_demand_content`).** For every demand `C0 → ℤ`, factoring through `d0` and factoring through `d0×2` are equivalent.

This is `factors_congr_kernel` applied to the kernel theorem. `ℤ` is nonempty, so the hypothesis of §2 holds. Every decoding question about these two reports has the same answer.

**The cochain.** Let `liftF` send vertex `v` to its integer value `v.val`. Let `witnessG = d0 liftF`.

**Theorem (Argument).** The three edge values of `witnessG` are `1`, `1`, and `−2`.

**Proof.** Edge `0`: `liftF 1 − liftF 0 = 1`. Edge `1`: `2 − 1 = 1`. Edge `2`: `0 − 2 = −2`.

**Theorem (Excerpt, `witnessG_lifts_through_d0`).** `d0 liftF = witnessG`.

**Theorem (Excerpt, `witnessG_not_through_d0twice`).** No potential `f` has `d0×2 f = witnessG`.

**Proof.** Edge `0` of any doubled difference is even. Edge `0` of `witnessG` is `1`.

**Theorem (Excerpt, `ir1_does_not_determine_ir2`).** The two reports pose the same decoding problems for every demand `C0 → ℤ`, and there exists a cochain in the image of `d0` and outside the image of `d0×2`.

Decoding sees the kernel. Lifting sees the image. The kernel can agree while the image does not. Doubling is invisible to every demand-side question and visible to the question "is this cochain a difference?".

The same arithmetic is the division obstruction the synthesis cites from the ladder: there is no `x : ℤ` with `2x = 1`. That ladder file is not vendored. The 3-cycle proof above does not depend on it. The mechanism is the same one: multiplication by `2` on `ℤ` is injective and not surjective.

---

## 4. Exactness and the anchor

**Period** of a cochain is the sum of its three edge values.

**Theorem (Excerpt, `period_comp_d0_zero`, vendored `CyclePeriod`).** `period (d0 f) = 0` for every potential `f`.

**Proof.** The sum `(f1 − f0) + (f2 − f1) + (f0 − f2)` cancels.

**Theorem (Excerpt, `exact_iff_period_zero`).** There exists `f` with `d0 f = g` if and only if `period g = 0`.

**Proof.** Forward: the previous theorem. Backward: anchor vertex `0` at `0`, set vertex `1` to `g(0)`, and set vertex `2` to `g(0) + g(1)`. The edge out of `2` closes because the three edges sum to zero, so `g(2) = −g(0) − g(1)`, which is `0 − (g(0) + g(1))`.

**Theorem (Excerpt, `nonzero_period_not_exact`).** The cochain that is `1` on edge `0` and `0` on the other edges has period `1` and is not exact.

**Theorem (Excerpt, `certifyGluing_authority_none`).** The gluing receipt stores the period, stores whether the period is zero, and stores authority `none`.

A green loop sum is an exactness bit. It is not an authorization.

**Theorem (Excerpt, `d0_eq_iff_const_shift`).** `d0 f = d0 g` if and only if there is an integer `c` with `f v = g v + c` at every vertex.

**Proof.** If the differences agree, take `c = f(0) − g(0)`. The two paths around the triangle transport that difference to vertices `1` and `2`. Conversely, a constant shift cancels in every edge difference.

**Theorem (Excerpt, `unanchored_nonunique`).** The zero potential and the constant potential `1` have the same differences and are not equal.

**Theorem (Excerpt, `anchor_unique`).** If `d0 f = d0 g` and `f(0) = g(0)`, then `f = g`.

**Proof.** The constant in the previous theorem is `f(0) − g(0) = 0`.

Equal differences determine the potential once one vertex is fixed. The anchor is that vertex. Without it, the kernel of `d0` is the constant potentials.

The synthesis cites `0.4.1.12.5.AnchoredCycle` as the general owner. **Cited.** The theorem proved in this package is the 3-cycle case.

---

## 5. The two round trips

An **observer** is a difference `δ : X → X → A`, a zero predicate `z : A → Prop`, and three laws: `z(δ x x)`, symmetry, and transitivity. The zero relation is `z(δ a b)`. It is an equivalence, so it has a quotient. The **class report** sends each point to its class.

**Theorem (Excerpt, `classReport_decode_iff`).** A demand factors through the class report if and only if it is constant on zero-related pairs.

**Proof.** A decoder of the class report pulls back along the quotient map, and quotient soundness turns a zero relation into equal classes. In the other direction, constancy on classes is the hypothesis of `Quotient.lift`, which builds the decoder without a default value. The codomain of the class report is the quotient, so this direction does not spend `Nonempty Q`. It spends `Quot.sound`.

**L** sends a report `π` to the observer whose difference is the pair `(π a, π b)` and whose zero predicate is equality of the two components.

**Theorem (Excerpt, `ofReport_zeroRel`).** The zero relation of `L(π)` is the kernel relation of `π`.

**Theorem (Excerpt, `UL_factors`).** Assume `Nonempty Q`. A demand factors through `π` if and only if it factors through the class report of `L(π)`.

Decoding survives the round trip. The report values do not: the class report remembers which pairs `π` identified, and it does not remember the elements of `R`.

**Theorem (Excerpt, `LU_same_decode`).** Two observers with the same zero relation pose the same class-report decoding problems, for every demand.

**The Boolean pair.** `obsId` has difference `0` when the Booleans agree and `1` when they differ, with zero predicate `z = 0`. `obsDouble` has difference `0` or `2` on the same split, with the same zero predicate.

**Theorem (Excerpt, `obsId_obsDouble_same_ZeroRel`).** The two observers have the same zero relation. Both say "zero exactly on the diagonal".

**Theorem (Excerpt, `LU_not_injective`).** The zero relations agree and the difference functions do not. At `(false, true)` the values are `1` and `2`.

`L ∘ U` keeps the quotient and drops the scale of the difference. That is the same split as §3, written for observers instead of cochains.

No adjunction is stated. The proved relationship is the pair of round trips plus the separating witness.

---

## 6. Bridges, and the unpriced split

Each of the following is an excerpt in `archive/archive_glm/src-20261213-g15-wit-synthesis.lean`. Each one says that a vendored predicate is `O`, fibre constancy, or the absence of `O`.

| Declaration | What it identifies |
|---|---|
| `auth_adequate_is_fiberConstant` | `Adequate` is fibre constancy, by `Iff.rfl` |
| `auth_incompleteness_is_DOC` | an `O` pair blocks every `FactorsThrough` authorizer, by `O_blocks_factors` |
| `resolves_is_fiberConstant` | `Resolves` is fibre constancy of the stage report, by `Iff.rfl` |
| `capacity_obstruction_is_O` | a capacity obstruction stores `sameRep` and `diffNeed` |
| `ch03_counting_gives_O` | at glyph count `n` on `Fin (n+1)`, with the capacity hypothesis, the stage report against `id` has an `ExistsPair` |
| `teaching_obstruction_is_O` | the teaching equality obstruction is `O` |
| `quotient_welldefined_iff_no_O` | the pushed need-apartness is irreflexive if and only if there is no `O` pair |
| `woland_depthCert_is_O` | a depth certificate's `obstructs` field is an `O` pair |

`ch03_counting_gives_O` extracts the pair from `ch03_counting_obstruction_at_stage`. It does not recompute the pigeonhole. The vendored module also contains `ch03_counting_forces_minimal_lift`. The receipt includes that module in the successful build. This note does not restate the lift-cost proof.

**Theorem (Excerpt, `free_or_paid`).** Assume `Nonempty Q`. Either `π` and `ν` factor, or an obstruction pair exists.

The proof assumes there is no decoder, assumes there is no pair, invokes `no_O_iff_fiberConstant`, and then invokes `factors_of_fiberConstant`, contradicting the first assumption. It uses `Classical.byContradiction`. This is the classical unpriced split. It is not the vendored trichotomy `eliminate | minimalLift | stuck`. That trichotomy is an inductive type of steps, carrying a minimality field on `minimalLift`. **Open:** a theorem that those three constructors exhaust a declared admissibility class and a declared cost. The synthesis lists this as obligation 6.

**Replacement identity (Excerpt, `aggregate_replaceFirst`).** On a list that contains `old`, replacing the first occurrence by `fresh` changes the sum of a contribution by `contribution fresh − contribution old`.

That is a bookkeeping identity for one edit. It does not select which edit to make, and it does not certify a minimum.

---

## 7. What this package does not compress

The synthesis measures a statement layer and then lists families it did not compress. The separating witness is the reason the refusal is a theorem rather than a guess: a kernel normal form cannot answer an image question about `d0` versus `2 · d0`.

The following stay outside the proved spine of this package.

- Rung universality. The synthesis describes tally, signed difference, and ratio as correct constructions it read elsewhere. No universal property of those constructions is proved in `archive/archive_glm/src-20261213-g15-wit-synthesis.lean`.
- Exactness past the triangle. Proved here for `Fin 3` and `ℤ`.
- A price computed from the kernel. `FiberWidth.exists_side_fin_recoverable_iff` is cited. It is not vendored and not re-proved.
- Quantum substance. `z_obstruction` is cited from a module this package did not vendor. The obstruction pattern is an `O` pair. Matrices and a trace formula are not in the package.
- The Monster. The synthesis reports that listed algebra constraints leave an `S_n` rival. The paper it points to is not in this folder. The report stands as the investigator's citation, not as a proof replayed here.
- The mark. Vendored emptiness theorems remain what they were. Nothing in the descent block builds a carrier from the mark.

**Receipt, not replayed.** The build receipt says 104 audited declarations, 78 axiom-free, 26 on `propext`, `Quot.sound`, and `Classical.choice` only, `sorry` count 0, Lean 4.33.0, clean `lake build`, exit 0. Per-declaration footprints in the crosswalk are the investigator's audit of that build. This pass did not repeat it.

The two statement-preserving vendor edits recorded in the synthesis are a `simp` target in `ReportCapacity` and restored universe binders on `depthReport_depth_add`. `DirectedSystem` was left out. Treat the vendored files as this package's copies, with those three exceptions to a byte copy of the pinned revision.

---

## 8. The reply to the seven prompts

`responses_glm.md` answers the seven GLM assignments. The proofs are in [`aleph_developed.md`](aleph_developed.md) §14. This package's excerpts in §§1–7 are unchanged.

The reply did not replay the receipt. The label-word owner, the Grothendieck existence half, the localization property, and `AnchoredCycle` stay unopened.

What §14 adds, as arguments: kernel agreement is injectivity on the image; a missed value survives every composite; `id` and `not` on `Bool` share a kernel and differ at `true`; a finite list with decidable fibre-constancy is stuck or has a cheapest factoring member; an oriented cycle of every length is exact exactly at period zero; a homomorphism that agrees on a generating image is unique; `ℤ[1/2]` is initial among commutative unital rings in which `2` is a unit; equal authority values agree under every function of that field.

Two wordings in the reply are wider than those proofs. The finite-list induction decides whether the head factors, so decidability of fibre-constancy is a hypothesis, and finiteness of the list does not remove it. Period zero on this cycle is sufficient for exactness here, even though the cycle's first cohomology is nonzero. The vendored constructors `eliminate`, `minimalLift`, and `stuck` are not the finite-list dichotomy. The probe at the end of the reply was not compiled.
