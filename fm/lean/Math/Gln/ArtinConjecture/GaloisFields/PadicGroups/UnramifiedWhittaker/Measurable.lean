import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedWhittaker.IwasawaDecomposition
set_option autoImplicit false
open MeasureTheory
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.uMeasSt_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.UMeasSt := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.UMeasSt
  intro k _ _ w D N _ ψ t ht Ω _ e he W hW g
  obtain ⟨u, ν, h, hu1, hu2, hh, rfl⟩ := ArtinGaloisProofs.CasselmanShalikaMeasurability.decomp D t ht.1 g
  have key : ∀ o, W o (u * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.cocharacterDiagonal D ν * (t * h * t⁻¹)) =
      (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.casselmanShalikaValue₂ w ν (e o) := by
    intro o
    rw [mul_assoc, (hW o).1.1 u _ hu1 hu2, (hW o).1.2.1 _ h hh, (hW o).2 ν]
  simp_rw [key]
  exact measurable_const.mul (ArtinGaloisProofs.CasselmanShalikaMeasurability.measurable_casselmanShalika he w ν)
