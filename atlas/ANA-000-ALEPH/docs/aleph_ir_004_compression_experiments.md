# ALEPH-IR-004 compression experiments

<!-- markdownlint-disable MD013 -->

AuthorityEffect: None. These are three proposed experiments. They are not results, and they are not a request to edit the Lean sources they name.

Parent of this note: `9240345667bece267785b6fa34d9657fed1ff45a`. The architectural review (`aleph_ir_004_architectural_review.md`, historical path, not in current tree) records what the pipeline already does. The roadmap (`aleph_ir_004_implementation_roadmap.md`, historical path, not in current tree) puts experiment C's substitutions into `SameProfile` on slice 6, and puts one certificate, for A, B, or C, on slice 7. Slice 6 does not add a generalization procedure. This note does not run the experiments.

A result has force only on terms. Each proposed equivalence below has to name its scope. A shared generator plus a certificate is not a claim of proof minimality. Cost, when a later slice computes it, counts the generator, the parameters, the certificates, and the residuals, not the generator alone.

Original files stay unchanged. A failed `rfl` is `unresolved`, not inequivalence (`omega_engine/alephir/aleph_ir/verify.py` lines 54-56). An axiom audit that contains `sorryAx` demotes that survivor (`verify.py` lines 58-59 and 1806-1809). The docstring at lines 63-65 says the checks in this package run under Lean 4.35.0 and that no cross-toolchain claim is made. `schemas.CLASS_TO_EVIDENCE` (`omega_engine/alephir/aleph_ir/schemas.py` lines 95-113) maps fine classes onto coarse evidence. It maps `conditional` and `proved-propositional` to `UNRESOLVED`. It does not contain a hash-match rule. Dropping a hypothesis is not a promotion rule in those lines. The controls at the end of this note refuse a certificate that drops one.

## Experiment A - Report and fiber compression

**Proposal.** Take a bounded set of already-proved descent declarations and ask whether one parameterised statement can be instantiated to each of them. Keep total, realized-image, and quotient decoders distinct, and keep the transformation-descent declarations below as their own rows. `Descends` does not erase the quotient formulation or the image formulation. Do not replace the declarations with the parameterised statement.

**Why these and not one definition.** The opened declarations do not say the same thing.

| Declaration | Domain of the decoder | File and lines | What the statement relates |
| --- | --- | --- | --- |
| `Aleph.Obstruction.Factors` | `R → Q`, a function on the whole report type | `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean` 91-93 | `∃ d : R → Q, ∀ a, d (pi a) = need a` |
| `Anomalon.Reports.Factors` | the `Aleph.Obstruction.Factors` decoder, a function `R → Q` | `fm/lean/Aleph/0.2.1.3.0.FiniteReportWidth.lean` 18-19 | a `def` whose right-hand side is `Aleph.Obstruction.Factors rep need`. The `abbrev` keyword is on `Aleph.Obstruction.Factors` at `Obstruction.lean` lines 92-93 |
| `Anomalon.Reports.Decodes` | a supplied `P → Y` | same file, 14-16 | `∀ x, decode (rep x) = need x` |
| `ReportFiberDescent.Image` | the subtype `{r : R // ∃ x, report x = r}` | `fm/lean/Math/InformationTheory/ReportFiberDescent.lean` 4 | realized reports |
| `ReportFiberDescent.unique_decoder_iff` | `Image report → D` | same file, 9-13 | existence and uniqueness of a realized-image decoder iff `ConstantOnFibers` |
| `WitnessedDifference.ProposalAdmissionBridge.FactorsOnImage` | `decoder : ReportImage report → D`. `ReportImage` is the subtype at lines 16-17 of the same file | `fm/lean/Aleph/1.1.0.0.141.ProposalAdmissionBridge.lean` 26-28 | `∃ decoder : ReportImage report → D, ∀ x, decoder (imageReport report x) = decision x`. `imageReport` is lines 19-20 and `FiberConstant` is lines 22-24. `factorization_iff_fiber_constancy` at lines 30-34 also takes a representative section |
| `GleasonContinuumShadow.FactorsThroughOnRange` | `Set.range p → Val` | `fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean` 96-99 | the comment says the realized observation image. This file is not under InformationTheory |
| `GleasonContinuumShadow.FactorsThroughTotal` | `Obs → Val` | same file, 101-104 | the comment says a total decoder on the ambient observation type |
| `InstitutionalReasoning.Image` | `Quot (fun x x' => C x = C x')` | `fm/lean/Aleph/0.2.4.9.0.InstitutionRecovery.lean` 8-13 | the comment says the source modulo equal summaries, and that `toAttained` maps that quotient onto the subtype |
| `InstitutionalReasoning.Recoverable` | `Image C → Z` with that quotient `Image` | same file, 51-53 | `∃ d, ∀ x, d (compress C x) = q x` |
| `recoverable_iff_fiber_constant` | that quotient decoder | same file, 64-71 | `Recoverable` iff `FiberConstant`, with `Quot.lift` in the reverse direction |
| `Aleph.Obstruction.RealizedReportFiber` | `Quotient (ReportKernel pi)` | `Obstruction.lean` 104-115 | classes of sources with equal `pi`, not a subtype of `R` |
| `realized_fiber_decode_iff` | a function on that quotient | `Obstruction.lean` 129-142 | a quotient decoder exists iff `pi a = pi b` implies `need a = need b` |
| `Anomalon.Reports.quotient_decoder_iff` | `Factors` applied to `fibreMk` | `FiniteReportWidth.lean` 44-47 | `FibreConstant rep need ↔ Factors (fibreMk rep) need`, by the institutional `iff` reversed |
| `Aleph.Discovery.TransformationDescent.Descends` | a total decoder `R → R` for the demand `p ∘ t`. The comment at line 16 says `∃ tbar : R → R, ∀ x, tbar (p x) = p (t x)` | `fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean` 27-28 | `abbrev Descends := Aleph.Obstruction.Factors p (p ∘ t)`. This row does not replace a quotient decoder or an image decoder |
| `Aleph.Discovery.TransformationDescent.Adequate` | fiber constancy of `p` and `p ∘ t`. The comment at line 17 says `∀ x y, p x = p y → p (t x) = p (t y)`. Not itself a decoder function | same file, 29-30 | `abbrev Adequate := FiberConstant p (p ∘ t)`. `open InstitutionalReasoning` makes that `InstitutionalReasoning.FiberConstant` (`InstitutionRecovery.lean` lines 47-49) |
| `quotientStep` | `Image p → Image p`. `Image` is `Quot (fun x x' => C x = C x')` (`InstitutionRecovery.lean` lines 12-13). Not a total function on `R` and not a subtype of `R` | `TransformationDescent.lean` 98-100 | `Quot.lift (fun x => compress p (t x))` given `Adequate p t`. `compress` is `Quot.mk` (`InstitutionRecovery.lean` lines 44-45) |
| `adequate_iff_quotient` | existence of an endomorphism of `Image p` | same file, 111-118 | `Adequate p t ↔ ∃ f : Image p → Image p, ∀ x, f (compress p x) = compress p (t x)`. The statement is lines 111-112; the opened proof runs through line 118 and reads the quotient back with `Quot.lift` |
| `profile_recoverable_from_adequate` | `Recoverable q (behavioralProfile p family)`, so a decoder whose domain is `Image q` (`InstitutionRecovery.lean` lines 51-53). Not `Image p`, and not `Descends` | `TransformationDescent.lean` 85-90 | from `FiberConstant q p` and `FamilyAdequate q family`. Reconstruction of the behavioral profile, not `Factors` of `p` and `p ∘ t` |
| `profile_recovers_base` | a total decoder from the profile codomain `({t // family t} → R)` to `R`, by evaluation at the identity | same file, 92-95 | `Aleph.Obstruction.Factors (behavioralProfile p family) p` when `family id`. Not the quotient endomorphism of `Image p` |

`toAttained_injective` and `toAttained_surjective` (InstitutionRecovery.lean lines 24-42) say the quotient presentation and the subtype presentation correspond for that `C`. They do not say that `Factors` on `R` is the same proposition as `Recoverable`. `decoder_iff_of_section` (FiniteReportWidth.lean lines 49-56) gives `FibreConstant ↔ Factors` only when a right inverse `select : P → X` is supplied. Without that section, the file does not state the biconditional.

The header of `fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean` (lines 8-9) says that file restates `fm/lean/Aleph/Discovery/TransformationDescent.lean` at `a2c2f1b4a79d8e17366a97be9cce8bcc37ae1ebd`, with AuthorityEffect: None. The six rows from `Descends` through `profile_recovers_base` are the declarations in that file: `Descends` and `Adequate` at lines 27-30, `profile_recoverable_from_adequate` at 85-90, `profile_recovers_base` at 92-95, `quotientStep` at 98-100, and `adequate_iff_quotient` at 111-118. The earlier rows are the declarations in the other files the table names. Comment lines 12-20 of `TransformationDescent.lean` state the interface; lines 16-17 are the prose for `Descends` and `Adequate`, and lines 27-30 are the `abbrev`s. Also in that file, and kept out of the table so they are not folded into those rows: `FamilyAdequate` (lines 32-33), `BehavioralEquiv` (lines 35-36), `obstruction_blocks_descent` (lines 38-40), `descends_implies_adequate` (lines 42-46), `behavioralProfile` (lines 70-71), and `profile_eq_iff` (lines 73-76). `descends_implies_adequate` is the direction from `Descends` to `Adequate`. It is not the converse, and it is not `FactorsOnImage` or `realized_fiber_decode_iff`.

`unique_decoder_iff` concludes uniqueness of the realized-image decoder as well as existence, and its reverse direction uses `Classical.choose` (ReportFiberDescent.lean lines 18-27). `realized_fiber_decode_iff` and `recoverable_iff_fiber_constant` do not state uniqueness. A generator that drops uniqueness, or that hides `Classical.choice`, is a different statement. The design note already says to record the proof actually used (`Aleph_IR_NF.md` lines 44-45). That sentence is about `Probe.transport` and `Probe.quotientIff` in the pilot, which are not these theorems.

**What a compression may preserve.** The fiber-constancy hypothesis and the named decoder domain.

**What it must not erase.** The difference between a total function on `R`, a function on the realized image, and a function on the quotient of the source. `Descends` is `Factors` of `p` and `p ∘ t` on the report type `R`, and that statement leaves the quotient formulation and the image formulation in place. The section hypothesis in `decoder_iff_of_section` and in `factorization_iff_fiber_constancy`. The uniqueness conjunct in `unique_decoder_iff`. The separation between `Descends`, `Adequate`, `quotientStep`, `adequate_iff_quotient`, `profile_recoverable_from_adequate`, and `profile_recovers_base`.

**Admissible readings after compression.** Instantiate the generator only at the domain the certificate names. A total decoder remains a further obligation when the certificate only built a quotient decoder. The design note's sentence that a total executable operation on an arbitrary report codomain is a further obligation (`omega_engine/alephir/pilot/Aleph_IR_NF.md` lines 62-63) is about `Probe.transportCriterion`. That sentence says the probe combines classification with `adequate_iff_quotient`. It is not a theorem of `realized_fiber_decode_iff`. The opened `adequate_iff_quotient` (`TransformationDescent.lean` lines 111-118) says `Adequate p t` holds exactly when some endomorphism of `Image p` satisfies `f (compress p x) = compress p (t x)`. A certificate may cite that statement. Replacing `Descends` with it fails.

**Refuting witness.** Any of the negative controls in the last section, kept by name. In particular `empty_source_no_factors` refuses `Factors` because no function `Unit → Empty` exists, while the comment says this is not a recovery equation at a source element (Obstruction.lean lines 250-257). A quotient of an empty source is not that refusal.

**PR #1274 is one evaluation, not a corpus fact.** `omega_engine/alephir/pr1274_evaluation.md` lines 9-16 classify six extracted pairs. `Factors` / `Recoverable` is conditional, with hypothesis `Nonempty R → Nonempty Q`, and the unconditional attempt failed. `FiberConstant` / `ReconRefines` is `exact-structural`. Those two rows are not one result. The note says this does not establish detector recall on the Discovery corpus.

**Cost.** Export the type trees of the declarations in the table and count nodes with the existing interner. Put the generator, the substitutions, and any `Classical.choose` residual in the denominator. Do not compare those counts to a proof-length minimum.

## Experiment B - Finite cochain compression

**Proposal.** Start from the integer triangle already in the tree. Build one IR for local differences, residuals, exactness, and reconstruction only as far as the opened theorems state it. Preserve orientation and the domain of each map.

Three presentations were opened. They are not one complex.

**`FiniteCochain`** (`fm/lean/Math/AlgebraicTopology/FiniteCochain.lean`).

- `Cochain0` is three integers `v0, v1, v2` (lines 5-9). `Cochain1` is `e01, e12, e20` (lines 11-15). `Cochain2` is one integer `f0` (lines 17-19).
- `d0` is `⟨v1 - v0, v2 - v1, v0 - v2⟩` (lines 21-22). `d1` is the sum of the three edge fields (lines 24-25).
- `d1_d0_zero` says `d1 (d0 a) = ⟨0⟩` (lines 30-33).
- `isCoboundary` is `∃ a, d0 a = b`. `isCocycle` is `d1 b = ⟨0⟩` (lines 35-39).
- `coboundary_is_cocycle` says a coboundary is a cocycle (lines 41-43). The converse on this triangle is a different theorem: `triangle_cocycle_is_coboundary` (lines 70-80), which picks the potential `⟨0, b.e01, b.e01 + b.e12⟩`.
- `non_trivial_circulation_not_coboundary` says `¬ isCoboundary ⟨1, 1, 1⟩` (lines 57-62). That is one cochain, not a classification of every non-coboundary.

After `end FiniteCochain` (line 89), `l5aProvenance` (line 92) is a string that says this file does not claim unproved continuum physics and does not inherit authority beyond its proved statements.

**`Aleph.CyclePeriod`** (`fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean`).

- `src` is the identity on `Fin 3`. `tgt` sends `0→1`, `1→2`, `2→0` (lines 23-29). That is the orientation.
- `C0` and `C1` are both `Fin 3 → Int` (lines 31-32), not `Cochain0` and `Cochain1`.
- `d0 f e = f (tgt e) - f (src e)` (line 34). `period` adds the three edge values (lines 37-38).
- `exact_iff_period_zero` says `IsExact g ↔ period g = 0` for these maps (lines 46-47). The reverse direction builds a potential that is `0` at vertex `0`, `g` at edge `0` at vertex `1`, and the sum of the first two edge values at vertex `2` (lines 52-57).
- `twistedOneCochain` is `1` on edge `0` and `0` on the other two (lines 64-65). `nonzero_period_not_exact` says that cochain has nonzero period and is not exact (lines 67-76). It is not `FiniteCochain`'s `⟨1, 1, 1⟩`.
- `certifyGluing` sets `authority` to `AuthorityEffect.none` (lines 90-94). `certifyGluing_authority_none` is `rfl` (lines 96-97). `globallyGreen_iff_exact` (lines 100-102) states `(certifyGluing g).globallyGreen = true ↔ IsExact g`. The doc comment at line 99 says the computed global verdict recognizes precisely the exact integer cochains on this cycle. The module comment at line 5 says this file does not state an H¹ class. Line 6 is the separate sentence about `nonzero_period_not_exact`.

**`Aleph.AnchoredCycle`** (`fm/lean/Aleph/0.4.1.12.5.AnchoredCycle.lean`).

- The parameter is `n : Nat`. `anchored tail` for `tail : Fin n → Int` is a function `Fin (n + 1) → Int` whose closing edge is the negative of `finSum tail` (lines 29-30). The comment says index `0` is the closing edge (lines 9-10).
- `zero_circulation_iff_anchored` is the biconditional for that family (lines 52-67).
- `finSum_eq_period` says `finSum g = Aleph.CyclePeriod.period g` when `g : Aleph.CyclePeriod.C1` (lines 92-97). The proof is the associativity of adding the three values with a trailing `0`. It does not mention `FiniteCochain`.
- `cyclePeriod_isExact_iff_anchored` rewrites `IsExact` through `exact_iff_period_zero`, `finSum_eq_period`, and `zero_circulation_iff_anchored` (lines 99-103). The tail length is `Fin 2`, which is this `Fin 3` case, not arbitrary `n`.
- `cyclePeriod_d0_is_anchored` instantiates that result at `d0 f` (lines 105-108).

**Proposed common IR, limited to these theorems.** A record with: domain (`Cochain*` structures, or `Fin 3 → Int`, or `Fin (n+1) → Int`); orientation (field order `e01, e12, e20`, or `src`/`tgt`, or closing index `0`); the difference map; the circulation map; the exactness predicate; the residual witness when exactness fails. Lifting for this triangle is `localLift` in `omega_engine/alephir/lean/FiniteLiftObstruction.lean` line 8, the pair `(0, edge)`. `circulation_has_no_global_potential` (lines 21-22) says no single vertex potential reproduces edges `1, 1, 1`. The file header (lines 1-4) limits that witness to this triangle and to the integer reading of `FiniteCochain.non_trivial_circulation_not_coboundary`. The proposed record names that local pair as the lifting field for this triangle only. `lift_forget`'s finite-check status is not that field, and this experiment adds no lifting constructor for `CyclePeriod` or `AnchoredCycle`. Instantiating the record at `FiniteCochain` does not instantiate it at `CyclePeriod`. The only opened bridge between `CyclePeriod` and `AnchoredCycle` is the `Fin 3` block above.

**Preserve.** Signs in `d0`. The cycle orientation. The distinction between "coboundary implies cocycle" and the converse, which `FiniteCochain` proves separately. The `authority = none` field on `GluingReceipt`.

**Erase only with a certificate.** The choice of potential (`⟨0, e01, e01+e12⟩` versus the `CyclePeriod` vertex function) is a reconstruction, not an identity to drop. `n` is a parameter of `AnchoredCycle`, not a parameter of `FiniteCochain`.

**Refuting witnesses.** `non_trivial_circulation_not_coboundary` and `nonzero_period_not_exact`, each on its own cochain. A certificate that maps `⟨1,1,1⟩` to `twistedOneCochain`, or `Cochain1` to `C1`, is refused. `PrimitiveDifference.diff_cocycle` (LGGRPrimitiveDifference.lean lines 1029-1032) is `diff x y + diff y z = diff x z` for `Int`. It is not `d1_d0_zero` and not `period_comp_d0_zero`.

**Cost.** Node counts of the three files' exported theorems against one generator parameterized by domain and orientation, plus the two residual witnesses. No proof-length minimum.

## Experiment C - One proof family, with hypotheses kept

**Proposal.** Use `WeightProfile` (`fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean`) as the bounded family. The header at lines 8-9 says the file restates `fm/lean/AnomalonCosmos/Genesis/19L57G1/WeightProfile.lean` and that each declaration keeps that source statement and that source name. That restated path is not in this worktree, so it was not opened. This experiment does not edit it and does not identify it with Integer Ray Normal Form. The contract gap is in the roadmap: `SameProfile` is not the contract's gcd-1 criterion.

**Shared schema that is already one definition.** `SameProfile l w v` is `∀ p ∈ l, w p * total l v = v p * total l w` (lines 142-145). The comment says this is stated without division. Slice 6 records substitutions into this definition and the hypotheses in the table below. A new generalization procedure is not part of the experiment: the schema is already this definition, and nothing opened shows a caller that needs a procedure for arbitrary type trees.

**Substitutions and hypotheses that differ.**

| Declaration | Lines | Extra hypothesis the others do not all share |
| --- | --- | --- |
| `profile_refl` | 147-148 | none beyond `SameProfile l w w` |
| `profile_symm` | 150-152 | the `SameProfile` premise, reversed in the conclusion |
| `profile_trans` | 154-172 | `0 < total l v` on the middle assignment |
| `profile_equivalence_positive` | 193-203 | positive totals on the assignments it quantifies; it packages refl, symm, and trans |
| `profile_scale_raw` | 176-181 | none in the theorem. The doc comment at lines 174-175 says this theorem alone is not a positive-ray statement |
| `profile_scale_positive` | 185-191 | `0 < a` and `0 < total l w` |
| `zero_scale_boundary` | 207-217 | positive source total; conclusion includes `¬ 0 < total` of the zero assignment |
| `profile_iff_ray` | 221-246 | positive totals on both assignments; the statement at lines 221-224 is a common positive scale `a, b` on the list. The doc comment at lines 219-220 is a gloss of that biconditional |
| `profile_support` | 251-268 | positive totals and `SameProfile`; conclusion is agreement of zero support at `p ∈ l` |
| `profile_order` | 271-295 | positive totals and `SameProfile`; conclusion is agreement of order at two positions |
| `profile_forgets_total` | 297-305 | none of the above. One list `[0, 1]` and two concrete assignments. The comment says doubling leaves the profile fixed and changes the total |

A generator that produces `profile_refl` by substituting `v := w` in `SameProfile` does not produce `profile_trans`. The middle positivity hypothesis is part of the statement. `profile_equivalence_positive` already records that the three laws hold on the positive-total domain. That package is not `profile_iff_ray`, which adds the common-scale witness, and it is not `profile_forgets_total`, which is one example.

**Independent proofs versus a generator.** The proposed comparison is: exported node count of these declarations as separate theorems, against node count of `SameProfile` plus a certificate that lists each substitution and each extra hypothesis, plus the residual `profile_forgets_total` and `zero_scale_boundary` if the generator does not emit them. The certificate that omits `0 < total l v` from the transitivity instance is rejected. The comparison is not a proof that either presentation is minimal.

**Refuting witness for erasing the total.** `profile_forgets_total` exhibits two assignments with the same profile and unequal totals. It does not say every pair of profile-equivalent assignments has unequal totals. `profile_scale_raw` at scale `2` is the step the proof uses (line 305). A compression that stores only the profile and then reads the total back is refused by this example.

**Refuting witness for treating zero scale as a positive ray.** `zero_scale_boundary` says the raw equations hold and the zero assignment is not in the positive-total domain, under a positive source total. `profile_iff_ray` requires both totals positive. Those hypotheses are the scope.

## Negative controls already in the tree

Use these as refusals. Do not summarize them as one obstruction.

**LLR append.** `Aleph.FiniteReport.IR.partition_append_obstruction` says `O partitionWord (fun w => partitionWord (w ++ [7])) [7] [8]` (`fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean` lines 88-89). `no_partition_append_decoder` says `¬ Descends partitionWord (· ++ [7])` (lines 94-96). The Python record `llr_append_example` documents the same labels on a finite enumeration and says the general injectivity statement is the Aleph theorem, not the enumeration (`obstruction.py` lines 388-395 and 438-440). `combine_normalizeColumn` is a different theorem: it equates normal forms of concatenated lists under the LLR combination operation (`fm/lean/Aleph/0.8.1.0.7.LastLiteralAppend.lean` line 44, as named in `llr/README.md` lines 101-106). A compression that treats the append obstruction as a reason to delete `combine_normalizeColumn`, or the converse, is refused. `adequate_partition_refinement_injective` (PartitionAppendObstruction.lean lines 81-86) quantifies over every singleton append of a `Nat`. The Python example does not.

**Fiber-decoder counterexamples.**

- `empty_source_no_factors` (Obstruction.lean lines 254-257): `¬ Factors emptyReport emptyAnswer`. Separate from `empty_source_no_pair` (lines 246-248), which says no pair stands in `O`.
- `lost_bit_obstruction` (ReportFiberDescent.lean lines 39-40): `¬ ConstantOnFibers (fun _ : Bool => ()) (fun b : Bool => b)`.
- `constant_receipt_fails` (FiniteReportWidth.lean lines 64-65): `¬ Factors (fun _ : Bool => ()) id`.
- `equal_report_opposite_decision_no_decoder` (ProposalAdmissionBridge.lean lines 47-59): refuses `FactorsOnImage`, which is the image decoder, not `Factors` on the whole codomain.
- `lift_forget` keeps a multiple fiber's obstruction and a refused forget's word (`lift_forget.py` lines 110-127). That is a finite-check status `FINITELY CHECKED`, not one of the Lean theorems above.

**Finite cochain residuals.** `non_trivial_circulation_not_coboundary` and `nonzero_period_not_exact`, on the carriers named in experiment B. `certifyGluing` does not remove the nonzero-period residual; it records `globallyGreen` from `period g = 0` and sets `authority` to `none`.

**Pilot separation, one pair.** The design note's separated row is one of 29 candidate pairs, not a universal decoder theorem (`Aleph_IR_NF.md` lines 21-27 and 40-42). The empty-type story there (`X=∅`, `R={★}`, `D=∅`) is that note's reading of `Anomalon.Reports.Factors` against a total decoder. It is not `empty_source_no_factors`, whose report codomain is `Unit` and whose demand codomain is the empty carrier.

## Controls on every experiment

- A failed `rfl` on a generated comparison is `unresolved`. It does not choose a residual.
- Two declarations with the same `exact_key` still need `structural_agreement` before a C1 claim, and a kernel replay before a C2 claim.
- Rows stamped with another toolchain stay unpromoted. The status note's repository-reported evaluation already records 12 pilot rows flagged `toolchain_mismatch_not_promoted` under a 4.35.0 check of 4.33.0-stamped records (`implementation_status.md` lines 92-95). That is that evaluation, not a new run.
- Hypotheses stay in the certificate. `pr1274_evaluation.md` lines 13-15 are the local example of an unconditional attempt that failed and was not merged.
- `sorryAx` demotes. The PR note also records `obstructionIn_sound` `sorryAx` in an audit of a staged module that did not compile (lines 3-5). That audit is not a promotion.
- Every rejected compression in these experiments keeps the declaration name of the separating witness in the certificate. The witness is not a hash of the witness.
