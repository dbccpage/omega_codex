import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.SeriesContinuity
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth
noncomputable section
namespace ArtinAllFields.EF.Sh.Kunneth₂
open _root_.ArtinAllFields.Cx
open RankInduction₂.Purity₃.FaceLemmas.SeriesContinuity (HasStages hasStages)
variable {p N M n : ℕ} [hp : Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {K : Type} [Field K] [CharZero K]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {x : StageRingProduct R →+* K} (ae : FactorsThroughGerm x) (y : Datum N (StageRingProduct R) S) (z : Datum n (StageRingProduct R) S)
  (ι : Fin n ↪ Fin N) (e : ∀ k, y.δ (ι k) = z.δ k) (ok : z.Ok) (nb : z.Numbered) (ne : p * x y.disc ≠ 0)
include ae e ok nb ne
attribute [local irreducible] patchingFunctor tot HasStages

theorem hasStages_ord : HasStages (R := R) (M := fun i => Oper n (R i.1) D.X (D.lev S i.2)) x (D.patchedFlagComplex x ⊥ z) (D.patchedOperatorEnd x ⊥ · z) := by
  have := ok.ring
  have := hasStages (R := R) (M := fun i => Oper n (R i.1) D.X (D.lev S i.2)) (isPerf_ord (R := R) (y := y) D ι e ok nb)
    (fun i => PatchedKunneth.Row.projective_functionChainComplex_flagged D.X (D.isChar ok i) PatchedKunneth.Row.supp_empty) ae (by rwa [map_mul, map_natCast])
    (fun i T => T.on (D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ z i)) ∅) fun _ => PatchedKunneth.Row.on_linear PatchedKunneth.Row.supp_empty
  exact this

theorem hasStages_blk (B : Blk n M D.K) (le : B.V ⊆ wild p _) (π : Tower M D.K R) (h : IsTower B.V π) {c : ℕ} (sl : IsSlope p B.V (p ^ c) π) :
    HasStages (R := R) (M := fun i => Oper n (R i.1) D.X (D.lev S i.2)) x ((D.bcx x ⊥ z B).obj π) fun T => (D.blockPatchedOperator x ⊥ T z B).app π := by
  have := ok.ring
  have := hasStages (R := R) (M := fun i => Oper n (R i.1) D.X (D.lev S i.2)) (isPerf_blk (R := R) (y := y) D ι e ok nb rfl le h sl)
    (fun i => PatchedKunneth.Row.proj_tot D.X (D.isChar ok i) (le.trans (D.isLev S _).wild) (h.mod i) ∅) ae (by rwa [map_mul, map_natCast])
    (fun i T => (totMap (T.nat (parRel D.X (D.lev S i.2) (D.stageCharacter₂ z i) B) ∅)).app (π i)) fun _ => PatchedKunneth.Row.nat_linear _ _ _ _
  exact this

end ArtinAllFields.EF.Sh.Kunneth₂
