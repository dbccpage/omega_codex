import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.CapelliEigenvalueBorel
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.L4.xCapMeas_holds : ArtinGalois.AutomorphicHeckeAnalysis.L4.XCapMeas := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L4.XCapMeas ArtinGalois.AutomorphicHeckeAnalysis.L4.CapMeas
  intro _ hT hnp _ _ k _ _ r Sg pl cj u
  exact ⟨ArtinGaloisProofs.CapelliEigenvalueMeasurable.E Sg r pl cj u, ArtinGaloisProofs.CapelliEigenvalueMeasurable.E_meas hT hnp Sg r pl cj u,
    fun S x h => ArtinGaloisProofs.CapelliEigenvalueMeasurable.E_eq hT hnp h pl cj u⟩
