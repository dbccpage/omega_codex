import Gln.ArtinConjecture.GaloisFields.LocalFields.KrasnerGlobalization.NumberFieldModel
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.KrasnerLocalFields
open LocalCorrespondence

theorem krasnerGlobalisation_of_finSub (hL : LocalCorrespondence.LLC) (hFS : ArtinGalois.WeilRepBoundedConductorFiniteness.FinSub) : ArtinGalois.LocalGlobalisation.KrasnerGlobalisation := by
  intro F _ v H hO hI
  obtain ⟨y, e0, hdeg0, hH⟩ := (hFS (lf v) 0).2 H hO hI
  obtain ⟨a0, ha0⟩ := gen e0 (by rw [hdeg0]; exact hI)
  obtain ⟨K, nfK, hle, σ, k0, hOv, hfix, hfr⟩ := field_of F v a0
  letI := ArtinGalois.Top.alg hle
  obtain ⟨u, e, hu, hO', hD, hfix'⟩ := (ArtinGalois.InducedFamilyCharacter.nIndTr_holds hL F K v).1 σ hOv
  refine ⟨K, nfK, hle, u, e, ⟨hu, hO', ?_⟩, fun w => ?_, fun S hS => im_open hL e S hS⟩
  · subst hu
    exact uniq hL e hO' (hfr.trans (deg_ge e σ hD k0 (deg_pos' hL e hO')))
  · exact (hH w).trans ((im_iff_fix e0 w).trans ((ha0 w).trans ((hfix w).trans (hfix' w))))

end ArtinGaloisProofs.KrasnerLocalFields

theorem ArtinGalois.LocalGlobalisation.krasnerOfLocalLanglands_holds : ArtinGalois.LocalGlobalisation.KrasnerOfLocalLanglands := by
  unfold ArtinGalois.LocalGlobalisation.KrasnerOfLocalLanglands
  exact fun hL _ hFS => ArtinGaloisProofs.KrasnerLocalFields.krasnerGlobalisation_of_finSub hL hFS
