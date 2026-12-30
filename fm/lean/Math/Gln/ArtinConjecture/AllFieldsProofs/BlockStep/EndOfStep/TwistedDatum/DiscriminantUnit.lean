import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiscComplexOpenFace.EndsBettiX
open CategoryTheory Limits ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [ArtinAllFields.IsCoef p W]
  {C : Ctx F W} {𝔯 : Rings p W} {𝔒 : Type} [CommRing 𝔒]

theorem origin_chr (𝔡 : Disc C 𝔯 𝔒) (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S) (k : Fin (n + 1)) (h : C.S.H) :
    MvPowerSeries.constantCoeff (𝔡.g (𝔡.w.rings.x ((𝔡.w.datum y).δ k h : StageRingProduct 𝔡.w.rings.R))) = 𝔡.f (𝔯.x (y.δ k h : StageRingProduct 𝔯.R)) := by
  have base (a : StageRingProduct 𝔯.R) : MvPowerSeries.constantCoeff (𝔡.g (𝔡.w.rings.x (𝔡.w.hom.sq a))) = 𝔡.f (𝔯.x a) := by
    have e : 𝔡.w.rings.x (𝔡.w.hom.sq a) = algebraMap 𝔯.Λ (Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S)) (𝔯.x a) := (𝔡.w.const a).symm
    rw [e, 𝔡.const, MvPowerSeries.constantCoeff_C]
  induction k using Fin.lastCases with
  | cast k =>
    simp only [Rings.IwasawaLimitData.datum, Fin.snoc_castSucc, Fin.init, Datum.map]
    exact base _
  | last =>
    let q : (StageRingProduct 𝔡.w.rings.R)ˣ := (𝔯.of (ClassGroupModTorsion C.S)).toHomUnits (ClassGroupModTorsion.mk C.S (C.S.art h))
    let b : (StageRingProduct 𝔡.w.rings.R)ˣ := Units.map 𝔡.w.hom.sq.toMonoidHom (y.δ (Fin.last n) h)
    have e : ((𝔡.w.datum y).δ (Fin.last n) h : StageRingProduct 𝔡.w.rings.R) = b.val * (q⁻¹).val := by
      simp only [Rings.IwasawaLimitData.datum, Fin.snoc_last, Datum.map, div_eq_mul_inv]
      rfl
    have hq : MvPowerSeries.constantCoeff (𝔡.g (𝔡.w.rings.x q.val)) = 1 := by
      show MvPowerSeries.constantCoeff (𝔡.g (𝔡.w.x (𝔯.of (ClassGroupModTorsion C.S) (ClassGroupModTorsion.mk C.S (C.S.art h))))) = 1
      rw [𝔡.w.of, 𝔡.origin]
    have hq' : MvPowerSeries.constantCoeff (𝔡.g (𝔡.w.rings.x (q⁻¹).val)) = 1 := by
      have m := congrArg (fun a => MvPowerSeries.constantCoeff (𝔡.g (𝔡.w.rings.x a))) q.mul_inv
      simp only [map_mul, map_one, hq, one_mul] at m
      exact m
    rw [e, map_mul, map_mul, map_mul, hq', mul_one]
    exact base _

theorem disc_unit (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) (disc : IsUnit (P.at_ 𝔡.f).disc) :
    IsUnit (𝔡.g (𝔡.w.rings.x (𝔡.w.datum P.y).disc)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  have e : MvPowerSeries.constantCoeff (𝔡.g (𝔡.w.rings.x (𝔡.w.datum P.y).disc)) = (P.at_ 𝔡.f).disc := by
    show (MvPowerSeries.constantCoeff.comp (𝔡.g.comp 𝔡.w.rings.x)) (ArtinAllFields.EF.Sh.disc _) = _
    simp only [ArtinAllFields.EF.Sh.disc, map_prod, map_sub]
    simp only [RingHom.comp_apply]
    simp only [show ∀ k h, MvPowerSeries.constantCoeff (𝔡.g (𝔡.w.x ((𝔡.w.datum P.y).δ k h : StageRingProduct 𝔡.w.rings.R))) = 𝔡.f (𝔯.x (P.y.δ k h : StageRingProduct 𝔯.R)) from origin_chr 𝔡 P.y]
    rfl
  rw [e]
  exact disc

end ArtinAllFieldsProofs.DiscComplexOpenFace.EndsBettiX
