import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.SphericalCuspForm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.SphericalForms
set_option autoImplicit false

theorem ArtinGalois.AutomorphyLiftingGlobalData.sphericalCuspFormOfToCusp_holds : ArtinGalois.AutomorphyLiftingGlobalData.SphericalCuspFormOfToCusp := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.SphericalCuspFormOfToCusp
  intro _ F _ _ n φ v a _ _ _ hsat
  obtain ⟨ψ, hψ, h0, hv⟩ := hsat
  obtain ⟨χ, hc, hs, hu⟩ := ArtinGaloisProofs.b1_b91.exists_spherical_cuspForm_of_mem_span hψ h0 hv
  exact ⟨χ, hc, hu, hs⟩
