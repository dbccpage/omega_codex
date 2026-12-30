import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.Tower
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.SheetModuleAgreement
open ArtinAllFields ArtinAllFields.CyclicPatchedModules CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {k : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] {Pa : Patched E O} {z : List (S.LevelClassGroup → S.𝔸 O (k + 1))}

theorem movedIdeal_eq_lowestIdeal (H : Pa.Imports) {e : ℕ → Bool} [IsCNL R] {δ : S.Tor (k + 1) →ₜ* Γ} {y : (ℕ → Iwasawa O Γ) →+* R}
    (h : Pa.IsGoodPt z e δ y) : Pa.movedModuleIdeal z e δ y = MovedPoints.lowestRankIdeal Pa z δ e y := by
  have u : MovedPoints.IsUltraMove Pa z δ y := ⟨H, h.large, by simpa only [MovedPoints.head_self] using h.ultra⟩
  have hw : Pa.IsMoveWord z e δ y (sandwich (MovedPoints.pz δ z) []) := by
    refine ⟨MovedPoints.ls_sandwich_of_ls (MovedPoints.ls_pz_of_ls δ u.ls) (by simp [MovedPoints.AllLetters]), fun _ i hi => absurd i.2 (by omega), [], by simp, fun m => ?_⟩
    rw [MovedPoints.down_top (MovedPoints.ls_sandwich_of_ls (MovedPoints.ls_pz_of_ls δ u.ls) (by simp [MovedPoints.AllLetters]) m), MovedPoints.head_self]
    exact List.forall₂_same.2 fun l _ g => by simp [MovedPoints.pz]
  obtain ⟨v, d⟩ := Patched.IsGoodPt.defines H h hw
  have hs : Pa.onSeq δ e (sandwich (MovedPoints.pz δ z) []) = Pa.onSeq δ e (MovedPoints.rep (MovedPoints.pz δ z)) ^ 2 := by
    rw [MovedPoints.onSeq_sandwich]; rfl
  rw [hs, MovedPoints.defines_sq] at d
  have c := (u.cuts e).1
  choose v' hv' using c.exists_val
  exact (d.unique (I' := MovedPoints.lowestRankIdeal Pa z δ e y) (v' := v') (maximalIdeal_le_jacobson _)
    fun T _ g _ => ⟨c.map g, c.ideal_map g, fun f => c.val_map g (hv' f)⟩).1


end ArtinAllFieldsProofs.SheetModuleAgreement
