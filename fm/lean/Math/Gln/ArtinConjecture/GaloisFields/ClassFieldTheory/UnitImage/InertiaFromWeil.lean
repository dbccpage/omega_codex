import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.FrobeniusMatching
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OpenImage.EmbeddingsAndInertia
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.InertiaWeilLift
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ine)

section
variable {F : Fld} [NumberField F]

theorem loc_lift (P : Ideal Zb) (hP : P.IsMaximal) (v : RamanujanSelberg.Pl F) (hv : v.asIdeal = P.under (𝓞 F)) :
    ∃ i : Qb →+* (LocalCorrespondence.lf v).Kb, RegularReciprocity.St.Over v i ∧
      (∀ z : Zb, z ∈ P ↔ spectralNorm (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb (i z) < 1) ∧
      ∀ h ∈ Ine P ⊓ Gal F, ∃ w : (LocalCorrespondence.lf v).W, LocalCorrespondence.LF.deg w = 0 ∧ RegularReciprocity.St.IsWeilGroupImage i w h := by
  have hv' : (WeilDeligneTheory.ptP F inferInstance P hP).v = v := HeightOneSpectrum.ext hv.symm
  obtain ⟨⟨pt', c', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, h, hc⟩ :=
    LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf v) (WeilDeligneTheory.ptP F inferInstance P hP) (RegularReciprocity.WeilDeligneComparison₂.adicCompletionEquivOfEq hv') (RegularReciprocity.WeilDeligneComparison₂.transport_of_place_eq hv')
  dsimp only at h
  subst h
  dsimp only at hc
  subst hc
  refine ⟨ι', fun a => (alg' a).trans (congrArg _ (RegularReciprocity.WeilDeligneComparison₂.cEq_alg hv' a)), ind', fun g hg => ?_⟩
  have hW : g ∈ WeilDeligneTheory.WW F P := SolubleTowers.FrobeniusMatching.II_le_WW_of_isMaximal P hP hg
  refine ⟨θ'.symm ⟨g, hW⟩, ?_, fun z => ?_⟩
  · have d := deg' (θ'.symm ⟨g, hW⟩)
    rw [MulEquiv.apply_symm_apply] at d
    rw [← d]
    exact SolubleTowers.FrobeniusMatching.deg_eq_zero_of_mem_inertia P hP hg
  · have e := eq' (θ'.symm ⟨g, hW⟩) z
    rw [MulEquiv.apply_symm_apply] at e
    exact e

theorem unit_of_norm {v : RamanujanSelberg.Pl F} (a : (LocalCorrespondence.lf v).Kˣ) (h : ‖(a : (LocalCorrespondence.lf v).K)‖ = 1) :
    ∃ x : (v.adicCompletionIntegers F)ˣ, (a : (LocalCorrespondence.lf v).K) = (x : v.adicCompletionIntegers F) := by
  have h1 : ‖((a⁻¹ : (LocalCorrespondence.lf v).Kˣ) : (LocalCorrespondence.lf v).K)‖ = 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv, h, inv_one]
  let y : v.adicCompletionIntegers F := ⟨(a : (LocalCorrespondence.lf v).K), Valued.toNormedField.norm_le_one_iff.1 h.le⟩
  let z : v.adicCompletionIntegers F := ⟨((a⁻¹ : (LocalCorrespondence.lf v).Kˣ) : (LocalCorrespondence.lf v).K), Valued.toNormedField.norm_le_one_iff.1 h1.le⟩
  refine ⟨⟨y, z, Subtype.ext a.mul_inv, Subtype.ext a.inv_mul⟩, rfl⟩

theorem exists_unit_eq_artin_of_deg_zero {ar : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt ar) {v : RamanujanSelberg.Pl F} (w : (LocalCorrespondence.lf v).W) (hw : LocalCorrespondence.LF.deg w = 0) :
    ∃ x : (v.adicCompletionIntegers F)ˣ,
      ((ar (LocalCorrespondence.lf v) w : (LocalCorrespondence.lf v).Kˣ) : (LocalCorrespondence.lf v).K) = (x : v.adicCompletionIntegers F) := by
  apply unit_of_norm
  rw [(ha (LocalCorrespondence.lf v)).2.1 w, hw, zpow_zero]

end
end ArtinGaloisProofs.InertiaWeilLift
