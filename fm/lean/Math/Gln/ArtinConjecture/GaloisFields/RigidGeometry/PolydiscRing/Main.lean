import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.GenericFlatness
set_option autoImplicit false

theorem ArtinGalois.DeformationLinkStatements.ptRing_holds : ArtinGalois.DeformationLinkStatements.PtRing := by
  intro p _ E d fd
  refine ⟨fun t => ArtinGaloisProofs.PointPowerSeriesRing.exists_pt E fd t, fun t A₀ ι₀ A ι ht h₀ h => ?_⟩
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.PointPowerSeriesRing.j_ex h₀ h
  exact ⟨j, hj, ArtinGaloisProofs.PointPowerSeriesRing.flat_part fd ht h₀ h j hj, ArtinGaloisProofs.PointPowerSeriesRing.nil_ex fd ht h₀ h j hj,
    fun x hx => ArtinGaloisProofs.PointPowerSeriesRing.pts fd ht h₀ h j hj x hx⟩
