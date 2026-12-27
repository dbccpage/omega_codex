> **HISTORICAL — generated research merge, retained verbatim.** Paths named inside (including the former `src/aleph/ir`) are as-was at generation time. The Rust crate moved to `src/alephir` on 2026-12-25; see `../cleanup_ledger_2026_12_25.md`.

# Reconstruction Experiment 001 — Dual-Vertical Convergence Report

AuthorityEffect: None. Revision base: `507f8c641d` (`main`).
Status labels: `PROVED` (Lean kernel-checked with `#print axioms` census), `CHECKED` (executed finite/implementation test), `ASSUMED` (explicitly stated terms), `CONJECTURE` (unestablished claim), `REFUTED` (concrete counterexample supplied), `OPEN` (unresolved obligation).

A result holds only on its stated **terms**. No forbidden promotional claims are used.

---

## 1. Executive Measurements (Separate Vertical Scoreboards)

| Vertical A — Corpus & Structural Discovery | Measured Result | Status |
|---|---|---|
| Live vs orphan `.olean` partition (`fm/lean` + `AlephCore/`) | `Aleph`: `662` live, **`141` stale orphans**, `445` uncompiled; `One`: `36` live, **`17` stale orphans** | `CHECKED` |
| `C01-proofs` (`v4.33.0`, `--include-proofs --max-body-nodes 50000`) | `23` modules, `2,152` decls, **`737` theorem bodies** (`1,845/1,845` def+thm bodies), `24,397` dep edges, `85,500` unique DAG nodes / `509,248` visits (`5.96×`), **`25.28 MB` Peak RSS**, `7,985.78 ms`, `qc=ok`, `0` FK errors, `0` dropped lines, **`5/5` `inspect` round-trips OK** | `CHECKED` |
| `C03-clean` (`v4.33.0`, proof bodies omitted, orphans excluded) | `698` live `.olean`s (`662` Aleph + `36` One), **`63,619` decls**, **`597,437` dep edges**, `1,291,215` unique DAG nodes / `7,547,614` visits (`5.85×`), **`77.91 MB` Peak RSS** (`< 300 MB`), `254,875.85 ms`, `814,911,488 B` DB, `qc=ok`, `0` FK errors, `0` dropped lines, `0` failed batches | `CHECKED` |
| `C03-clean` `pi`-peeling head coverage | `head_constant`: `9,642 / 56,083` (`17.2%`) → `conclusion_head`: **`40,190 / 56,083` (`71.7%`, `4.17×`)** | `CHECKED` |
| `M01-Mathlib` (`v4.36.0`, `.olean.private` merge) | `275` requested / **`154` receipts emitted** (`3` batches hit Lean `0xC0000005` stack overflow; `2` truncated lines dropped cleanly), **`16,962` decls** (`12,750` `theorem`, `3,587` `def`, `213` `ctor`, `206` `recursor`, `206` `inductive`, **`0` misclassified `axiom`s**; `module_private_checked=true` on all `16,962`), **`206,702` dep edges**, `498,860` unique nodes / `4,388,634` visits (`8.80×`), **`54.85 MB` Peak RSS**, `114,202.65 ms`, `qc=ok`, `0` FK errors | `CHECKED` |
| `M01-Mathlib` `pi`-peeling & coercion depth | `head_constant`: `189 / 16,337` (`1.16%`) → `conclusion_head`: **`15,356 / 16,337` (`94.00%`, `81.25×`)**; **`max_coercion_depth = 13`** (`3,838 / 16,962` = `22.6%` at depth `≥ 4`) | `CHECKED` |
| `I04-Math-10k` (`v4.34.1`, read-only source inventory) | **`11,582` `.lean` files** across 8 subject roots (`ok: 11,582`), `25,188` resolved import edges, `8,362` external, `35` missing (`WitnessedDifference`), `0` ambiguous, `0` duplicate module identities, `121` complete closure certificates, `49,841.89 ms` (`232.4 files/s`), `24,092,672 B` across 8 per-root DBs. Status: `source_inventory_only` | `CHECKED` |

| Vertical B — Mathematical Reconstruction & Elimination | Measured Result | Status |
|---|---|---|
| Flat root `fm/lean/Aleph/0.0.0.0.0.MinusAlephCore.lean` | Compiled (`exit 0`, `.olean` written); `9/11` theorems zero axioms; `2` `bitConfrontation` bridge lemmas depend only on `[propext]` | `PROVED` (core) |
| Flat `fm/lean/Aleph/0.0.0.0.8.GenerativeReconstruction.lean` | **`20/20` constructions (`R01`–`R20`)** across all 14 Section B5 subjects; **exit `0`, zero warnings, zero `sorry`, zero `admit`, zero `Classical.choice`, zero custom axioms**; `36/45` audited theorems zero axioms, `9/45` depend strictly on `[propext]` and/or `[Quot.sound]` (`2` `[Quot.sound]`, `2` `[propext]`, `5` `[propext, Quot.sound]`) | `PROVED` (bounded models) |
| `Group`/`AddGroup` & `Monoid`/`AddMonoid` dual clustering | Confirmed on live `M01-Mathlib` `v4.36.0` declarations (`mul_inv_cancel_right` ↔ `add_neg_cancel_right` key `666126f11997e8d9`; `inv_mul_cancel_right` ↔ `neg_add_cancel_right` key `3304bd2ab0729565`; `inv_one`/`neg_zero` 6-way; `inv_inv`/`neg_neg` 6-way) | `CHECKED` |
| Generic `PairQuotient` Lift unification | Unifies additive `SignedBalance` (`R14`) and multiplicative `PosRatio` (`R16`) into one cancellative commutative-monoid construction | `PROVED` |
| Live `C03-clean` orphan / duplicate audit | `141` Aleph + `17` One stale orphan `.olean`s excluded; `181`-decl and `142`-decl exact-type clusters surfaced | `CHECKED` |

---

## 2. The 20 Seven-Field Reconstruction Records (`R01`–`R20`)

All Lean theorems below live flat in `fm/lean/Aleph/0.0.0.0.0.MinusAlephCore.lean` (historical path, retired/not in current tree) and [`fm/lean/Aleph/0.0.0.0.8.GenerativeReconstruction.lean`](../../../fm/lean/Aleph/0.0.0.0.8.GenerativeReconstruction.lean) (Lean `4.33.0`, zero `sorry`, zero custom axioms).

### R01 — Equality and Distinction
- **Original mathematical construction:** `Eq`/`Ne`, `Aleph.Relation.Witnessed`, `Aleph.MinusOne.Coherent` separation.
- **Necessary assumptions:** `Coherent S` (outcome-determinacy on glued port pairs) + shared demanded locus `LocusEq S.Glue ⟨t₁,.dem⟩ ⟨t₂,.dem⟩` + opposite verdicts.
- **Existing foundational representation:** `Aleph.MinusOne.Confrontation`, `LocusEq`.
- **Eliminated structure:** Ambient global equality carrier and unpriced transitivity of bare non-separation.
- **Reconstruction:** `r01_distinction_from_coherent` derives `¬ LocusEq S.Glue ⟨t₁,.adm⟩ ⟨t₂,.adm⟩` from `coherent_opposite_verdict_separates_adm`.
- **Verification:** `PROVED` — `r01_distinction_from_coherent` (no axioms), `r01_nonhit_not_transitive` (no axioms).
- **Remaining obstruction:** `g3_not_transitive` shows bare non-hit fails transitivity without an explicit wiring/report equivalence term (`OPEN` to characterize minimal transitivity terms beyond `Coherent`).

### R02 — `PreMark` / `Mark` Boundary
- **Original mathematical construction:** `Aleph.PreMark.Read`, `Aleph.PreMark.Natural`, `Aleph.Mark.Presentation`.
- **Necessary assumptions:** Polymorphic host-type reading `(X : Type) → (S → X) → X` with naturality; `Unit` carrier for `Mark`.
- **Existing foundational representation:** `Aleph.PreMark`, `Aleph.Mark`, `Aleph.MinusOne.singleWitness`.
- **Eliminated structure:** Separate proof of `only_read` duplicating `PreMark.representation` + `Mark.token_unique`.
- **Reconstruction:** `r02_mark_collapses_reader` specializes natural reading on `Mark.Presentation` to evaluation at `Mark.token`.
- **Verification:** `PROVED` — `r02_mark_collapses_reader`, `r02_mark_no_witnessed`, `r02_no_anonymous_choice` (all no axioms).
- **Remaining obstruction:** **Ordering boundary (`OPEN`):** `PreMark.Read` requires polymorphic host-type quantification (`(X : Type) → (S → X) → X`), which is not derived from bare `MinusOne.Confrontation`; `noAnonymousChoice` blocks swap-invariant natural choice even on `Bool`.

### R03 — Relations & Pointed Initiality
- **Original mathematical construction:** `Aleph.Relation.{ofComparison,SameAt}`, `One.PreGenesis.PtdRel`, `d2`.
- **Necessary assumptions:** One exhibited directed witness `r a b`.
- **Existing foundational representation:** `singleWitness` / `PtdRel` / `d2`.
- **Eliminated structure:** `funext`-dependent `hom_ext` replaced by extensional `HomEq`.
- **Reconstruction:** `r03_d2_initial` establishes initiality of `d2` among all `PtdRel.{0}` objects up to `HomEq`.
- **Verification:** `PROVED` — `r03_d2_initial`, `r03_asymmetry_blocks_symmetry` (no axioms).
- **Remaining obstruction:** `symmetric_apartness_refuted_by_single_witness` shows symmetry is an independent term refuted by the single oriented witness.

### R04 — Functions (Injectivity as Zero Obstructions)
- **Original mathematical construction:** `Function.Injective`, `Aleph.Obstruction.O`.
- **Necessary assumptions:** `[DecidableEq X]` for the constructive converse (or double-negation form without it).
- **Existing foundational representation:** `Aleph.Obstruction.O f id`.
- **Eliminated structure:** Separate injectivity predicate duplicating the empty-fiber-collision condition.
- **Reconstruction:** `r04_injective_iff_no_obstruction_dec` and `r04_no_obstruction_implies_dneg_injective`.
- **Verification:** `PROVED` — both theorems depend on no axioms.
- **Remaining obstruction:** Dropping `[DecidableEq X]` leaves constructive elimination from `¬(a ≠ b)` to `a = b` `OPEN` (double-negation gap).

### R05 — Functions (Partiality & Refusal Sections)
- **Original mathematical construction:** `One.AlephIR.SymbolGame.PartialSection`, `Option` partial transitions.
- **Necessary assumptions:** Explicit exact-image biconditional `down b = some a ↔ up a = b`.
- **Existing foundational representation:** Open-world `MinusOne` (unconfronted = absent) + `Option`.
- **Eliminated structure:** `SymbolGame`-specific namespace wrapper around generic `PartialSection`.
- **Reconstruction:** `r05_partial_section_cancel`, `r05_partial_section_refuses_iff`, `r05_refusal_blocks_decoder`.
- **Verification:** `PROVED` — all three theorems depend on no axioms.
- **Remaining obstruction:** Totalizing a partial action by merging `none` with a defined result triggers an immediate `Obstruction.O` collision.

### R06 — Composition
- **Original mathematical construction:** `Function.comp`, `DRE.run_append`, `AlephCore.Kernel.postprocess_preserves_O`.
- **Necessary assumptions:** Cross-role port chaining (`dem ↔ adm`, Tier 2) for multi-step action composition.
- **Existing foundational representation:** `LocusEq`, `runAct`, `Aleph.Obstruction.O`.
- **Eliminated structure:** Parallel trace-append lemmas across `DRE` and `TraceAlgebra`.
- **Reconstruction:** `r06_run_append` and `r06_postprocess_preserves_O`.
- **Verification:** `PROVED` — `r06_run_append`, `r06_postprocess_preserves_O`, `r06_chaining_breaks_rolePreserving` (no axioms).
- **Remaining obstruction:** `g3_not_rolePreserving` shows chaining requires leaving Tier-1 `RolePreserving` bipartite separation.

### R07 — Equivalence & Quotient
- **Original mathematical construction:** `ReportKernel`, `RealizedReportFiber`, `QuotientDescent`, `FiberDescent`, `Mathlib.Data.Quot`.
- **Necessary assumptions:** Fiber constancy `∀ a b, pi a = pi b → need a = need b` + Lean's `Quot.sound`.
- **Existing foundational representation:** `Aleph.Obstruction.realized_fiber_decode_iff`.
- **Eliminated structure:** Duplicate `QuotientDescent` / `FiberDescent` restatements of the same quotient universal property.
- **Reconstruction:** `r07_realized_fiber_decode_iff`.
- **Verification:** `PROVED` — `[Quot.sound]` only.
- **Remaining obstruction:** Quotient decoders do not automatically supply total decoders on the whole ambient report type `R` without a section (`empty_source_no_factors` and `unique_decoder_iff` `Classical.choose` distinction remain separate per `aleph_ir_004_compression_experiments.md`).

### R08 — Behavioral Equivalence
- **Original mathematical construction:** `AlephCore.Future`, `DRE.obsEq`, `ClosureContinuation`.
- **Necessary assumptions:** Quantifying agreement over all future action words `w : List C`.
- **Existing foundational representation:** `obsEq` over `runAct`.
- **Eliminated structure:** Ad-hoc single-step invariance checks conflating pointwise and contextual equality.
- **Reconstruction:** `r08_obsEq_step`.
- **Verification:** `PROVED` — `r08_obsEq_step`, `r08_pointwise_eq_not_congruence` (no axioms).
- **Remaining obstruction:** `r08_pointwise_eq_not_congruence` witnesses a 3-state model where pointwise demand equality fails one-step contextual congruence.

### R09 — Involution
- **Original mathematical construction:** `Polarity.flip`, `0.4.4.0.67.InvolutionPrimitiveTrial.Invol`, parity normal form.
- **Necessary assumptions:** `s (s x) = x`; fixed-point-freeness `s x ≠ x` is a separate term.
- **Existing foundational representation:** `Aleph.MinusOne.Polarity.flip`, `Invol`, `parityNF`.
- **Eliminated structure:** Duplicate `Bool.not` / `Polarity.flip` / parity double-cross cancellations.
- **Reconstruction:** `r09_polarity_fpf`, `r09_parity_double_cancel`.
- **Verification:** `PROVED` — `r09_polarity_fpf`, `r09_invol_allows_fixed_point`, `r09_parity_double_cancel` (no axioms).
- **Remaining obstruction:** `r09_invol_allows_fixed_point` (`unitInvol`) shows `free` cannot be derived from involutivity alone.

### R10 — Order
- **Original mathematical construction:** `Aleph.Relation.CriterionRefines`, `Aleph.Refinement.Joint`, `Mathlib.Order.Defs`.
- **Necessary assumptions:** Preorder reflexivity/transitivity; antisymmetry requires quotienting by `CriterionEquivalent`.
- **Existing foundational representation:** `CriterionRefines`, `Joint`.
- **Eliminated structure:** Separate preorder/meet wrappers for report refinement and criterion refinement.
- **Reconstruction:** `r10_refines_preorder`, `r10_joint_idempotent`.
- **Verification:** `PROVED` — all three theorems depend on no axioms.
- **Remaining obstruction:** `r10_refines_not_antisymmetric` witnesses two distinct criteria (`false`, `true`) that mutually refine each other, obstructing a partial order without quotienting.

### R11 — Closure
- **Original mathematical construction:** `LocusEq`, `Erasure.Cl`, `DRE.Retraction`, `0.4.4.0.115.ResidualClosure`, `Mathlib.Order.Closure`.
- **Necessary assumptions:** Extensivity, monotonicity, idempotence; attainment requires a separate finiteness/stopping term.
- **Existing foundational representation:** `ClosureOp`, `locusClosure`, `Aleph.Relation.no_attainable_common_lower_bound`.
- **Eliminated structure:** Domain-specific closure definitions repeated across `LocusEq`, `Erasure`, and `ResidualClosure`.
- **Reconstruction:** `locusClosure` instantiates `ClosureOp` directly from `LocusEq`.
- **Verification:** `PROVED` — `r11_no_attainable_common_lower_bound` (no axioms).
- **Remaining obstruction:** Infinite/unbounded families may lack an attainable common lower bound without a finiteness term.

### R12 — Counting
- **Original mathematical construction:** `0.1.1.0.0.GeneratedCounting.Tally`, `AlephCore/5.0.Counting`, `Capacity.fin_pigeonhole`.
- **Necessary assumptions:** Injective successor extension (`Tally.extend`) and strictly increasing measure `mu`.
- **Existing foundational representation:** `Tally`, `r12_step_oneway`, constructive `fin_pigeonhole`.
- **Eliminated structure:** Separate `Classical.choice`-based pigeonhole proofs replaced by constructive `List.find?` search.
- **Reconstruction:** `r12_tally_extend_inj`, `r12_step_oneway`, `r12_pigeonhole_obstruction`.
- **Verification:** `PROVED` — `r12_tally_extend_inj` and `r12_step_oneway` (no axioms); `r12_pigeonhole_obstruction` (`[propext, Quot.sound]`, zero `Classical.choice`).
- **Remaining obstruction:** Finite pigeonhole forces an `Obstruction.O` collision whenever a codomain has strictly smaller cardinality (`n < n + 1`).

### R13 — Algebraic Operations (Monoid)
- **Original mathematical construction:** `tAdd`, `TraceAlgebra`, `DRE` words, `Mathlib.Algebra.Group.Defs` (`Monoid`/`AddMonoid`).
- **Necessary assumptions:** Associative binary operation `op` with left/right unit `e`.
- **Existing foundational representation:** `MonoidPresentation` (`listMonoid`, `natAddMonoid`, `boolAndMonoid`).
- **Eliminated structure:** Lean `to_additive` duplication between multiplicative `Monoid` and additive `AddMonoid`.
- **Reconstruction:** Single 5-field `MonoidPresentation` covering list, additive, and Boolean instances.
- **Verification:** `PROVED` — `r13_list_monoid_not_comm` (`[propext]`), `r13_bool_and_not_cancellative` (no axioms).
- **Remaining obstruction:** Commutativity and cancellation are independent terms refuted by `listMonoid Bool` and `boolAndMonoid`.

### R14 — Algebraic Operations (Signed Balance via `PairQuotient` Lift)
- **Original mathematical construction:** `0.1.1.2.0.SignedDifference`, `0.1.5.2.0.BalanceCompletion`, `AlephCore/5.1.Integers`.
- **Necessary assumptions:** `CancellativeCommMonoid M` + Lean `Quot.sound`.
- **Existing foundational representation:** Generic `PairQuotient` `(a,b) ~ (c,d) ↔ op a d = op b c`.
- **Eliminated structure:** Parallel ad-hoc signed-difference constructions (`SignedDifference` and `BalanceCompletion`).
- **Reconstruction:** `SignedBalance := PairQuotient natAddCCM`, `r14_pair_quotient_inv_cancel`.
- **Verification:** `PROVED` — `r14_pair_quotient_inv_cancel` (`[Quot.sound]`), `r14_nat_has_no_add_inverse` (`[propext, Quot.sound]`).
- **Remaining obstruction:** Without the quotient lift, `Nat` lacks additive inverses (`¬ ∃ x, 1 + x = 0`).

### R15 — Groups
- **Original mathematical construction:** `Mathlib.Algebra.Group.Defs` (`Group`, `AddGroup`, `mul_inv_cancel_right`, `add_neg_cancel_right`), `Z3`.
- **Necessary assumptions:** `MonoidPresentation` + unary `inv` + right-inverse cancellation `op a (inv a) = e`.
- **Existing foundational representation:** 4-field-over-monoid `GroupPresentation` + `z3Group`.
- **Eliminated structure:** Mathlib's **6-deep typeclass projection chain** (`Group.toDivInvMonoid → DivInvMonoid.toMonoid → Monoid.toMulOneClass → MulOneClass.toMulOne → MulOne.toMul → instHMul`) and `Group`/`AddGroup` duplication.
- **Reconstruction:** `r15_group_mul_inv_cancel_right` (`op (op a b) (inv b) = a`).
- **Verification:** `PROVED` — `r15_group_mul_inv_cancel_right`, `r15_absorbing_monoid_no_inverse` (no axioms).
- **Remaining obstruction:** Absorbing elements (`false` in `boolAndMonoid`) obstruct inverses; `M01-Mathlib` shows `coercion_depth` reaches `13` across larger Mathlib hierarchies.

### R16 — Groups / Localization (Ratio via the Same `PairQuotient` Lift)
- **Original mathematical construction:** `0.1.1.3.0.RatioResidual`, `0.1.5.4.0.GaussianLocalization`, `AlephCore/5.3.GaussianRationals`.
- **Necessary assumptions:** Restriction to `PosNat = { n : Nat // 0 < n }` (multiplicatively cancellative).
- **Existing foundational representation:** Exact same `PairQuotient` from `R14`, instantiated at `posNatMulCCM`.
- **Eliminated structure:** Entire duplicate fraction-equivalence proof duplicated between additive integers and multiplicative ratios.
- **Reconstruction:** `PosRatio := PairQuotient posNatMulCCM`, `r16_pos_ratio_inv_cancel` (reuses `r14_pair_quotient_inv_cancel` verbatim!).
- **Verification:** `PROVED` — `r16_pos_ratio_inv_cancel` (`[propext, Quot.sound]`), `r16_zero_den_collapses_cross_mul` (no axioms).
- **Remaining obstruction:** Allowing `den = 0` collapses cross-multiplication (`1 * 0 = 2 * 0` with `1 ≠ 2`).

### R17 — Linear Structures
- **Original mathematical construction:** `Vec3`, `CoupledSection`, `1.1.0.0.203.AdditiveTensorCompletion`, `Mathlib.LinearAlgebra`.
- **Necessary assumptions:** Abelian group / integer coefficient ring for `Int.mul_add` distributivity.
- **Existing foundational representation:** `CoordVec n := Fin n → Int`, `d0Z3`/`d1Z3`.
- **Eliminated structure:** Support-only incidence representations conflating exact and non-exact cochains.
- **Reconstruction:** `r17_scale_distrib`, `r17_c3_d1_d0_zero`.
- **Verification:** `PROVED` — `r17_scale_distrib` (`[propext]`), `r17_c3_d1_d0_zero`, `r17_equal_support_separates_exact_and_nonexact` (no axioms).
- **Remaining obstruction:** Equal nonzero support `{i0, i1}` on `C3` hosts both exact `(1, 2, 0)` and non-exact `(1, 1, 0)` over `Z3` (`r17_equal_support_separates_exact_and_nonexact`). Infinite Hilbert-space structure remains `OPEN` outside finite coordinate models.

### R18 — Boundary & Coboundary (`IR-1` vs `IR-2`)
- **Original mathematical construction:** `AlephCore/1.2.AlephIR` (`Cycle.d0` vs `Cycle.d0twice`), `0.4.1.13.10.CochainBoundary`.
- **Necessary assumptions:** Additive integer codomain (`Int`) distinguishing `2 * d0` image from `d0` image.
- **Existing foundational representation:** `d0Int`, `d0TwiceInt`.
- **Eliminated structure:** None — this item is a **non-elimination barrier**.
- **Reconstruction:** `r18_same_kernel_diff_image`.
- **Verification:** `PROVED` — `[propext, Quot.sound]`.
- **Remaining obstruction:** `d0Int` and `d0TwiceInt` share the exact same kernel (`IR-1`), yet `(1, 1, -2)` lies in `Im d0Int \ Im d0TwiceInt`, preventing elimination of `IR-2` additive/coboundary structure into `IR-1` report kernels.

### R19 — Local-to-Global Gluing (LGGR)
- **Original mathematical construction:** `1.1.0.0.100–112.Lggr*` (24 `Lggr*` files total in `fm/lean/Aleph`), `0.4.1.13.9.PairwiseGlobalObstruction`.
- **Necessary assumptions:** Local-to-global observer coupling (`j1`, `j2` jointly trivial kernel) for soundness.
- **Existing foundational representation:** 3-patch `Edge6` / `Vec3` defect model and 2-edge coupled section.
- **Eliminated structure:** Repetitive per-case LGGR dashboard examples reducible to one cover-vs-defect schema.
- **Reconstruction:** `r19_lggr_all_green_global_red` and `r19_coupled_two_edge_sound`.
- **Verification:** `PROVED` — `r19_lggr_all_green_global_red` (no axioms), `r19_coupled_two_edge_sound` (`[propext, Quot.sound]`).
- **Remaining obstruction:** Without coupled fiber coverage, All-Green local tallies coexist with global defect `I = 6`.

### R20 — Observation, Descent, & Lift/Forget Normal Form
- **Original mathematical construction:** `0.0.0.0.3.Obstruction`, `0.0.0.0.4.Refinement`, `0.0.0.0.7.CriterionRetention`, `FiniteLiftObstruction`, `AlephCore/1.6.DRE`.
- **Necessary assumptions:** Explicit cost order / criterion choice for unique minimal repair.
- **Existing foundational representation:** `lfEval`, `Aleph.Relation.criterion_bounds_need_not_be_represented`.
- **Eliminated structure:** Assuming `L` and `F` commute or that every finite family of criteria contains its meet/join.
- **Reconstruction:** `r20_forget_cancels_lift`, `r20_lift_forget_loss`, `r20_criterion_bounds_not_represented`.
- **Verification:** `PROVED` — all three theorems depend on no axioms.
- **Remaining obstruction:** Non-uniqueness of minimal repair without an explicit cost order; `L (F y) ≠ y` records irreversible loss.

---

## 3. Section B6 Elimination & Absorption Audit Ledger (No Destructive Deletions)

Grounded in live disk census (`1,108` `.lean` files under `fm/lean/Aleph/`: `807` flat root, `212` `AlephExternal`, `62` `Sciences`, `14` `Discovery`, `12` `Woland`, `1` `Education`) and `aleph_orphan_oleans.json`. **Zero tracked files were deleted in this slice.**

| Category / Namespace | Observed Count | Earliest Justified Flat Address | Action Recommended for Authorized Cleanup PR |
|---|---:|---|---|
| Stale pre-rename `Aleph` orphan `.olean`s (`Aleph/ANA001/*` `30`, `Aleph/Discovery/*` `29`, `Aleph/ANA002/*` `10`, `Aleph/SN/*` `10`, `Aleph/ANA000/*` `5`, `Aleph/ANA006/*` `5`, `Aleph/CogOps/*` `5`, `Aleph/Ladder/*` `4`, `Aleph/Learner/*` `4`, `Aleph/Memory/*` `3`, `000_000_Mark`..`000_040_Refinement` `5`, others `31`) | **`141` `.olean`s** | Already replaced by flat numeric `Aleph/*.lean` | Delete stale build artifacts in `.lake/build/lib/lean/Aleph/` (no source impact) |
| Stale pre-rename `AlephCore/` orphan `.olean`s (`AlephCore/Core`, `AlephCore/Aleph`, `AlephCore/AlephIR`, `AlephCore/Future`, etc.) | **`17` `.olean`s** | Replaced by numbered `AlephCore/0.0.*`–`7.5.*` | Delete stale build artifacts in `ANA-000-ALEPH/lean4/.lake/build/lib/lean/AlephCore/` (historical path, retired 2026-12-27; canonical target: `fm/lean/Aleph/Core/`) |
| `PREGEN` (`AlephExternal/1.0.0.0.20.PregenesisLiftChecklist.lean`, `1.0.0.0.21.PregenesisPresentationLift.lean`) | `2` files | `0.0.0.0.0` (`MinusOne`/`PreMark`/`Mark`) | Audit & absorb surviving unique checks flat, then retire subfolder files |
| `SN` (`0.4.4.0.123–125.Sn*.lean`, `AlephExternal/1.0.0.0.27.SnCarrierPfp.lean`) | `4` files | `0.4.4.0.*` | Consolidate into single flat `Sn` owner after diff check |
| `GEN` (`0.4.2.0.0`, `0.4.4.0.58`, `1.0.0.0.7–9`, etc.) | `20` files | `0.0.0.0.0`–`0.4.*` | Map unique theorems to `MinusOne`/`Obstruction`/`Refinement`; retire duplicates |
| `Woland` (`1.1.0.0.191–196`, `Woland/` `12` files) | `18` files | `0.0.0.0.3` / `1.1.0.0.*` | Retain only contract-verified checks; move out of subfolder once authorized |
| `LGGR` (`1.1.0.0.100–112.LggrI*` and related) | `24` files | `0.0.0.0.8` (`R19` unified schema) | Consolidate duplicate dashboard/residual examples against `r19_lggr_all_green_global_red` |
| `SignedDifference` + `BalanceCompletion` | `2` files | `0.0.0.0.8` (`R14` `PairQuotient`) | Keep as compatibility aliases or retire into `PairQuotient natAddCCM` |
| `RatioResidual` + `GaussianLocalization` | `2` files | `0.0.0.0.8` (`R16` `PairQuotient`) | Keep as compatibility aliases or retire into `PairQuotient posNatMulCCM` |
| Duplicate `S2`/`D2` definitions (`C01-proofs` exact-type cluster: `7` decls across `5` modules) | `7` decls | `0.0.1.0.0` / `0.0.0.0.8` (`R03`) | Point all 5 modules at one shared `D2`/`S2` |
| Duplicate `Report`/`Demand`/`Admission` aliases (`C01-proofs` cluster: `6` decls across `3` modules) | `6` decls | `0.0.0.0.2` (`Reports`) | Keep `Aleph.Report.{Report,Demand}` as canonical; retire duplicates |
| `MSS-N`, `SymbolGame`, `Eschaton` | `0` files in `fm/lean/Aleph` | Already absent from `fm/lean/Aleph` | Verify no re-introduction during future PRs |

---

## 4. Combined Vertical A ↔ Vertical B Convergence Assessment

### 4.1 What Vertical A discovered that Vertical B exploited
1. **Orphan `.olean` contamination:** Vertical A's live-vs-orphan partition caught **`141` stale `Aleph` + `17` stale `One` orphan `.olean`s** inside `.lake/build/lib/lean`, explaining the duplicate inflation in the earlier C03 run.
2. **Real-world Lean typeclass coercion bloat:** `M01-Mathlib` (`v4.36.0`) quantified **`max_coercion_depth = 13`** with **`22.6%` (`3,838/16,962`)** of Mathlib declarations at depth `≥ 4`, directly motivating `R15`'s 4-field `GroupPresentation` collapse and showing in this shard that `to_additive` duplication is a dominant source of structural repetition.
3. **Indexed exact-type & dependency hubs:** `C03-clean` exposed `181`-decl and `142`-decl exact-type clusters and `597,437` queryable dependency edges (`rev(Aleph.Obstruction.O)` returned `100+` live dependents across `BeliefTransport`, `BilateralRecordChecker`, `ContextualRepair`, and `CoordinateWiseGauge`).
4. **Module-split `.olean.private` reclassification:** Fixing `ExportIR.lean` converted all `12,750` Mathlib theorems in `M01-Mathlib` from misclassified `"axiom"` stubs back to true `"theorem"` records (`0` misclassified axioms).

### 4.2 What Vertical B discovered that Vertical A must represent (Measured Feedback Impact)
1. **Conclusion-head peeling (`pi` telescopes):** Peeling leading `pi` binders raised non-null head coverage from:
   - `C01-proofs`: `334 → 1,176` of `1,845` (`18.1% → 63.7%`, **`3.52×`**)
   - `C03-clean`: `9,642 → 40,190` of `56,083` (`17.2% → 71.7%`, **`4.17×`**)
   - `M01-Mathlib`: `189 → 15,356` of `16,337` (`1.16% → 94.00%`, **`81.25×`**)
2. **Coercion-stripped abstract operator signatures (`coercion_stripped_key`):** Stripping `BinderInfo = 3` typeclass binders (with de Bruijn remapping), collapsing `proj`/`inst*`/`to[A-Z]*` chains to `["tc_slot"]`, and unifying dual operators (`HMul`/`HAdd`, `Inv`/`Neg`, `HDiv`/`HSub`, `One`/`Zero`) clustered exact Mathlib `to_additive` dual pairs **with zero hardcoded names**:
   - `mul_inv_cancel_right` ↔ `add_neg_cancel_right` (`666126f11997e8d9`)
   - `inv_mul_cancel_right` ↔ `neg_add_cancel_right` (`3304bd2ab0729565`)
   - `DivInvOneMonoid.inv_one` / `InvOneClass.inv_one` / `NegZeroClass.neg_zero` / `SubNegZeroMonoid.neg_zero` (`6`-way cluster)
   - `DivisionMonoid.inv_inv` / `InvolutiveInv.inv_inv` / `InvolutiveNeg.neg_neg` / `SubtractionMonoid.neg_neg` (`6`-way cluster)
   - `CategoryTheory.{IsCodetector,IsCoseparator,IsDetector,IsSeparator}` (`9`-way cluster)
3. **4-tier basis hint (`basis_hint`):** Tagged all `63,619` `C03-clean` decls (`tier0_minus_one`: `65`, `tier1_mark_relation`: `21,333`, `tier2_algebraic`: `374`, `tier3_corpus`: `41,847`) and all `16,962` `M01-Mathlib` decls (`tier1_mark_relation`: `9,345`, `tier2_algebraic`: `1,482`, `tier3_corpus`: `6,135`). All clusters are tagged `structural-lead-only-not-equivalence`.

### 4.3 What existing machinery can be eliminated (after human authorization)
- The `141` stale `Aleph` and `17` stale `One` orphan `.olean` build artifacts.
- Duplicate `D2`/`S2` definitions across 5 modules and duplicate `Report`/`Demand`/`Admission` aliases across 3 modules.
- Redundant `SignedDifference`/`BalanceCompletion` and `RatioResidual`/`GaussianLocalization` proof scaffolds (replaced by one generic `PairQuotient` Lift).
- Duplicate `Monoid`/`AddMonoid` and `Group`/`AddGroup` statement machinery when viewed through `MonoidPresentation` / `GroupPresentation` and `coercion_stripped_key`.

### 4.4 What genuinely necessary mathematical structure remains missing (`OPEN`)
1. **`ExportIR.lean` Windows stack depth on very large Mathlib `.olean`s:** `3 / 6` Mathlib batches hit `0xC0000005` (`154 / 275` `.olean`s recovered). Making `tree`, `deps`, and `binders` tail-recursive/iterative in `ExportIR.lean` (or running `chunk_size=1` isolated retries) is the next bounded Vertical A fix.
2. **Constructive `PreMark.Read` vs `MinusOne` boundary:** Polymorphic host-type reading `(X : Type) → (S → X) → X` is not derived from bare `MinusOne.Confrontation` (`R02`).
3. **Non-eliminable `IR-2` additive/coboundary structure:** `r18_same_kernel_diff_image` prevents collapsing additive coboundaries into `IR-1` report kernels.
4. **Full proof-body replay & anti-unification for `coercion_stripped_key` clusters:** Clustering produces structural leads only (`structural-lead-only-not-equivalence`); promoting any `Group`/`AddGroup` pair to a verified abstraction requires a replayable transport/equivalence proof in Lean.
5. **Infinite/continuum & Hilbert-space terms:** Not reconstructed from the finite 2-end floor (`OPEN` outside finite `CoordVec`).

---

## 5. Claim Hygiene Summary

1. **What this report supports:** In bounded experiments across `C01-proofs` (`2,152` decls), `C03-clean` (`63,619` decls), `M01-Mathlib` (`16,962` decls), and `I04-Math-10k` (`11,582` source files), `ExportIR.lean` merges `.olean.private` shards cleanly on `v4.36.0`, Rust indexes `decl_dep` + `decl_structural_sig` within `77.91 MB` Peak RSS, `pi`-peeling raises conclusion-head coverage up to `81.25×` on Mathlib, `coercion_stripped_key` clusters dual `Group`/`AddGroup` theorems as structural leads, and 20 representative constructions (`R01`–`R20`) are kernel-checked in flat `fm/lean/Aleph/` with zero `sorry` and zero `Classical.choice`.
2. **What this report does not support:** It does not establish full 201k-file elaboration, general foundational minimality, equivalence of clustered Mathlib pairs without Lean proof replay, elimination of `IR-2` coboundary structure, or derivation of `PreMark.Read` / infinite Hilbert spaces from `MinusOne`.
3. **Narrowest defensible claim:** Combining live-filtered multi-toolchain ingestion, `pi`-peeled / coercion-stripped structural signatures, and kernel-checked `MinusOne`-rooted reconstructions yields measurable structural compression leads and bounded-memory dependency indexing across `Aleph`, `One`, and a `154`-module Mathlib shard.
4. **Next test needed:** Make `ExportIR.lean` iterative to eliminate the `3` Mathlib `0xC0000005` stack overflows, run `M01-Mathlib` to `275/275` modules, and test automated Lean proof-replay promotion on a sampled `coercion_stripped_key` `Group`/`AddGroup` cluster.

---

## 6. PR #1559 Review Repairs & DV-03 External Family Compression Metrics (2026-12-19)

**Architecture note:** `fm/lean/Aleph/0.0.0.0.8.GenerativeReconstruction.lean` is retained strictly as a **reconstruction benchmark artifact** (`20/20` constructions, `45` audited theorems), not as a permanent foundational layer in the Aleph DAG.

### 6.1 A01–A07 Repair Summary

| ID | Fix | Verification |
|---|---|---|
| **A01 / A02** | Reproduced `0xC0000005` on `Mathlib/Logic/Equiv/Multiset.olean` (68 KB): cross-region compacted-pointer access from calling `readModuleData` separately on `.olean` and `.olean.private` (NOT a stack overflow). Replaced with `Lean.readModuleDataParts` in `lean/ExportIR.lean` (works identically on `v4.33.0` and `v4.36.0`). | `M01-Mathlib-fixed`: **`272/272`** receipts, **`0`** failed batches, **`16,199`** decls (`0` misclassified `axiom`s), `export_complete=true` |
| **A03** | Added explicit `completeness` block to `aleph_ir/corpus_pipeline.py` (`modules_requested`, `receipts_seen`, `modules_missing_receipt`, `records_emitted_valid`, `malformed_lines_dropped`, `records_unaccounted_from_failed_batches`, `export_complete`). | Verified `0` missing / `0` dropped / `export_complete=true` on `M01-Mathlib-fixed` |
| **A04** | Added idempotent `backfill_deps_and_sigs` in `src/aleph/ir/src/store.rs` for legacy `user_version=4` DBs missing `decl_dep`/`decl_structural_sig`. | `store::tests::legacy_v4_db_migration_and_backfill_is_idempotent` (`OK`) |
| **A05** | Added `node_statuses` (`resolved`, `stale`, `external_or_missing`) and `status_counts` to `DepQueryReport` in `store.rs`. | `store::tests::query_deps_distinguishes_resolved_stale_and_external_missing` (`OK`) |
| **A06** | Added adversarial tests for de Bruijn capture/shifting under dropped `BinderInfo=3` binders, `Group` vs `CommGroup` intentional collision (`structural-lead-only-not-equivalence`), under-applied ops, and `mdata`/curried `coercion_depth`. | `cargo test --offline`: **`24/24` OK** |
| **A07** | Split RSS reporting into `rust_ingest_peak_rss_mb` (`77.38 MB`), `export_max_batch_peak_rss_mb` (`12.1 MB`, `elan` shim), and `python_orchestrator_peak_rss_mb` (`null` via Win32 pseudo-handle) with explicit `pipeline_peak_rss_scope`. | Verified in `m01_mathlib_v436_fixed_summary.json` |

### 6.2 DV-03 — Mechanical Anti-Unification on External `Mathlib.Algebra.Group.*` Theorems

| Metric | Value | Note |
|---|---:|---|
| `N` (original declarations examined) | `4,026` | Active `theorem`s in `Mathlib.Algebra.Group.*` (`M01-Mathlib-fixed`) |
| `K` (retained cluster templates) | `340` | Multi-member `coercion_stripped_key` clusters (`276` cross-`stripped_type_key`) |
| `P` (parameter slots / bytes) | `5,372` slots (`618,998 B` template + `188,754 B` params) | Full parameter + template cost counted |
| `R` (structurally reconstructed) | `742` | `0` round-trip failures (`instantiate(template, sub) == type_tree`) |
| `U` (unresolved / singleton) | `3,284` | Not clustered at `coercion_stripped_key` |
| `E` (eliminated structural candidates / Lean-verified) | `402` / **`0`** | `E_eliminated_lean_verified = 0` pending proof replay |
| `C_R = R / N` (reconstruction coverage) | `0.1843` (`18.43%`) | Structural template coverage over `N=4,026` |
| `C_F = R / K` (family reduction) | `2.1824×` | Mean members per retained template |
| Net byte ratio (clustered only) | **`1.911×`** | `1,543,837 B` original vs `807,752 B` (`template + params`) |

Top mechanically discovered cross-`stripped_type_key` families (zero hardcoded names):
- `52bff63e6aee95af` (`n=6`, `holes=8`, `2.201×`): `AddMonoid.zero_add`, `AddZeroClass.zero_add`, `Monoid.one_mul`, `MulOneClass.one_mul`, ...
- `7d86d21def7f8e8f` (`n=6`, `holes=8`, `2.303×`): `DivInvOneMonoid.inv_one`, `InvOneClass.inv_one`, `NegZeroClass.neg_zero`, `SubNegZeroMonoid.neg_zero`, ...
- `92d25940b1d5332a` (`n=6`, `holes=4`, `2.693×`): `DivisionMonoid.inv_inv`, `InvolutiveInv.inv_inv`, `InvolutiveNeg.neg_neg`, `SubtractionMonoid.neg_neg`, ...
- `fb3eee2d874373bb` (`n=6`, `holes=6`, `2.763×`): `AddCommGroup.add_comm`, `AddCommMonoid.add_comm`, `CommGroup.mul_comm`, `CommMonoid.mul_comm`, ...
- `fd2c85e40514fe41` (`n=6`, `holes=8`, `2.201×`): `AddMonoid.add_zero`, `AddZeroClass.add_zero`, `Monoid.mul_one`, `MulOneClass.mul_one`, ...

## Autonomous replay controls

**Terms.** The demand is recovery of the elaborated proposition and a kernel-checked inhabitant, allowing different proof syntax. These controls use the existing IR and the local terms in One's `1.5.FaithfulNormalization` and `1.6.DemandRelativeElimination` as boundaries. The experiments do not establish preservation of all future observations, costs or actions. No normative definition named “Bolin form” was located in the inspected material. Sufficiency for these finite tests remains separate from the general conjecture.

**CHECKED on Lean 4.33.0.** Use the opt-in ReleaseTest in `tests/test_worker.py`. The five official Init artifacts were sealed with their matching release sources. Proof extraction had a 10,000-node budget per body. The Rust store received 4,011 declarations, including 1,271 theorems and 1,270 theorem bodies, and interned 117,598 expression nodes. No theorem names direct the search. The search budgets apply independently per shard.

| Replay order and modules | Theorems | Checked | Attempted without proof | Residual including unattempted |
|---|---:|---:|---:|---:|
| Init.Data.Nat.Basic | 316 | 8 | 19 | 308 |
| Init.Data.Bool | 208 | 5 | 23 | 203 |
| Init.Core, Init.Data.List.Basic, Init.Prelude | 747 | 17 | 24 | 730 |
| Total | 1,271 | 30 | 66 | 1,241 |

Eight of the 30 regenerate both statement and proof. The remaining 22 retain the statement via `type_of%`. The data-driven choice of construction operates within a supplied rule library. Bool was held out of the Nat replay, but the Bool operator spelling was corrected during development. This is a transfer regression, not a blind evaluation.

| Regenerated target | Generator and retained terms |
|---|---|
| Nat.add_left_comm, Nat.add_right_comm | Left and right exchange from Nat.add_assoc and Nat.add_comm |
| Nat.mul_left_comm | Left exchange from Nat.mul_assoc and Nat.mul_comm |
| Bool.xor_left_comm, Bool.xor_right_comm | Reuse the exchange mechanisms with Bool.xor_assoc and Bool.xor_comm |
| Function.comp_id, Function.id_comp | Identity on either side of composition, reduction by reflexivity |
| Quot.liftBeta | Lift on a representative, retaining the local proof that the function respects the relation |

The exchange laws are `a ⋆ (b ⋆ c) = b ⋆ (a ⋆ c)` and `(a ⋆ b) ⋆ c = (a ⋆ c) ⋆ b`. The composition laws are `f ∘ id = f` and `id ∘ f = f`. The quotient computation is `Quot.lift f c (Quot.mk r a) = f a`. The only nonempty generated axiom lists among all 30 were `[propext]` for Nat.mul_left_comm and `[Quot.sound]` for Quotient.sound. Replay rejects cyclic support, extra axioms and mismatched owners. Imported Nat, Bool, functions, quotient operations and supporting laws remain priced terms. No reconstruction from bare MinusOne is claimed.

**Cost control.** For the staged run, eight original canonical JSON type trees took 5,676 bytes. The eight compact generator selectors took 401 bytes. These exclude the reconstruction procedure, name bindings and supporting laws. Across all 30 successes the recorded parameter maps used 539 bytes and the observed proof trees 81,129 bytes. Keeping the original IR as required leaves all 6,957,728 theorem record bytes in place, including 6,831,266 bytes of residual records. Count the full selector and substitution evidence once inside 50,414 bytes of compact checked job receipts, plus 20,704 bytes of checked Lean sources and 30,753 bytes of Python reconstruction code for this measurement. That accounting totals 7,059,599 bytes before SQLite indexes, failed attempts, Lean runtime and imported libraries. Paths and identifiers affect receipt size. No net storage compression or corpus deletion was demonstrated.

**Finite obstruction to a minimum claim.** For demands x and y, let generators A and B each cover one distinct demand for unit cost, and C and D each cover both for costs four and five. Coverage is union. The three deletion-irredundant sufficient sets are {A,B}, {C} and {D}. The first has lowest cost. The other two tie for minimum cardinality. Their intersection is empty, so there is no least sufficient set under inclusion. Even exhaustively testing single deletions under this monotone demand cannot establish a unique least generator family.
