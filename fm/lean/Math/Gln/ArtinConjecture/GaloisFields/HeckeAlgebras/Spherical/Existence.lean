import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.SphericalExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.PrincipalLevel
set_option autoImplicit false
open NumberField
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace ArtinGalois.CuspidalCohomologyInputs
theorem sphEx2_holds : ArtinGalois.CuspidalCohomologyInputs.SphEx2 := by
  unfold ArtinGalois.CuspidalCohomologyInputs.SphEx2 ArtinGalois.CuspidalCohomologyInputs.SphEx'
  intro E _ _ N L S h
  refine ⟨ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.sph_act L S ⟨h.prod, h.ker⟩, ?_⟩
  obtain ⟨m, hm, hl, hr⟩ := ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.sph_lev L S ⟨h.prod, h.ker⟩
  exact ⟨m, hm, ⟨hl.prod, hl.ker⟩, hr⟩
end ArtinGalois.CuspidalCohomologyInputs
