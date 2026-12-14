# Migration / retirement ledger — AlephMonster (PR #1285 remediation)

AuthorityEffect: None. Legacy modules `LiftForget.lean`, `RoundTrip.lean`,
`Scalars.lean` remained in the repo tree at reviewed head `9743babd` while
the aggregate imports dropped them. They are now restored into the project
with retirement banners, imported by the root, compiled in the retained
estate, and included in the complete axiom audit. Deleting them from the
repo is Jeremy's change (the push path cannot delete); until then this
ledger is the ownership record. No valid earlier theorem was dropped:
each declaration below is preserved verbatim in its legacy module and,
where a successor exists, mapped to it.

Status key: PRESERVED (compiled in legacy module) · REPLACED (successor
owner named) · SUPERSEDED (successor strictly stronger / old form
defective, do not use) · NO SUCCESSOR (legacy module is sole owner).

## LiftForget.lean (7 theorems) → Engine.lean

| Declaration | Status | Successor |
|---|---|---|
| `IsSection` | REPLACED | `Engine.SectionRetraction` (structure form) |
| `IsBijective` | REPLACED | `Engine.IsBijective` (same definition) |
| `injective_of_section` | REPLACED | `Engine.injective_of_section` |
| `surjective_of_retraction` | REPLACED | `Engine.surjective_of_retraction` |
| `bijective_of_mutual_inverse` | REPLACED | `Engine.bijective_of_mutual_inverse` |
| `liftUnitBool`, `forgetBoolUnit` | REPLACED | `Engine.liftUnitBool`, `Engine.forgetBoolUnit` |
| `forget_after_lift_id` | REPLACED | `Engine.forgetBoolUnit_section` |
| `lift_after_forget_not_id` | REPLACED | `Engine.lift_after_forget_not_id` |
| `forgetBoolUnit_nonunique_lifts` | REPLACED | `Engine.forgetBoolUnit_residual` (Residual packaging) |
| `fst_nonunique_lifts` | PRESERVED | related: `Engine.snd_not_factors_fst` (factoring form, not identical statement) |

## RoundTrip.lean (12 theorems) → Engine.lean / MetaSynthesis.lean

Orientation note: `Edge A B` has `F : B → A` (forget, Upper→Base) and
`U : A → B` (lift); `notOnto : Edge Bool Unit` is the flipped-orientation
example flagged in Pass 1. Engine fixes `forget : Upper → Base`,
`lift : Base → Upper` in signatures.

| Declaration | Status | Successor |
|---|---|---|
| `Edge`, `FU`, `UF`, `compose` | NO SUCCESSOR | packaged pair; Engine uses bare maps + `SectionRetraction` |
| `fu_compose`, `uf_compose` | PRESERVED | no direct Engine owner |
| `uf_compose_iff` | REPLACED | `Engine.uf_compose_iff` (residual form) |
| `uf_iff_injective` | PRESERVED | related: `Engine.injective_iff_no_residual` |
| `FiberConstant`, `Factors` | REPLACED | `Engine.FiberConstant`, `Engine.Factors` |
| `factors_iff_fiberConstant` | REPLACED | `Engine.factors_of_fiberConstant_of_section`, `factors_iff_fiberConstant_of_surjective/nonempty` |
| `collision_blocks_factors` | REPLACED | `Engine.collision_blocks_factors` |
| `collision_blocks_uf` | REPLACED | `MetaSynthesis.collision_no_unique_inverse` (same statement; absent from Engine, proved in MetaSynthesis) |
| `HasLift`, `UniqueLift`, `uniqueLift_of_inverse` | PRESERVED | no direct Engine owner |
| `Residual` (Sigma fibre type), `pack`, `unpack`, `unpack_pack`, `pack_unpack` | NO SUCCESSOR | fibre-type repair; distinct from `Engine.Residual` (relation) — same name, different namespace and notion |
| `notOnto`, `notOnto_uf`, `notOnto_not_fu` | PRESERVED | substance in `Engine.forgetBoolUnit` countermodel |

## Scalars.lean (10 theorems) → Unit / Arithmetic / EulerCore

| Declaration | Status | Successor |
|---|---|---|
| `neg_one_ne_one_rat` | REPLACED | `Arithmetic.rat_neg_one_ne_one` |
| `neg_one_mul_neg_one_rat` | REPLACED | `Arithmetic.rat_neg_one_mul_neg_one` |
| `add_inv_unique_rat` | REPLACED | `Arithmetic.rat_add_inv_unique` |
| `rat_mul_ne_zero` | REPLACED | `Arithmetic.rat_mul_ne_zero` |
| `scalar_line_mul/add/mul_comm/mul_assoc/smul` | REPLACED | `Unit.UnitalAlgebra.scalar_line_*` (no ambient `mul_assoc`; scalar image, embedding iff `zero ≠ one`) |
| `EulerTerm` (only `expS iPi = -1`) | SUPERSEDED | `EulerCore.EulerTerm` (`exp_zero`, `exp_add`, `exp_iPi`, `neg_one_ne_one`); old form vacuously inhabited by constant `-1` |
| `euler_transport` | SUPERSEDED | `EulerCore.EulerTerm.euler_transport` (stronger hypotheses) |

## Report copies

Canonical report: `../ALEPH_LIFT_FORGET_REPORT.md` (big_thing root).
The copy inside `AlephMonster/` is replaced by a pointer banner;
deleting it from the repo is Jeremy's change.
