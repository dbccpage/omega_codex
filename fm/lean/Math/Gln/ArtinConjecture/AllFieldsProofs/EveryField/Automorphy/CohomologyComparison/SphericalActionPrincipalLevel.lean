import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.ArithmeticHypotheses.Statements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.InductiveStep
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto.SphExistP
open scoped Classical

theorem sphExist_holds' : ArtinAllFieldsProofs.EfAuto.CohomologyComparison.SphExist := by
  intro E _ _ N m Sj hm
  exact ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.sph_act (AutomorphicCohomology.principalLevel₂ N m) Sj (ArtinGaloisProofs.t5_step.principalLevel_isLevel_all_ranks m Sj hm N)

end ArtinAllFieldsProofs.EfAuto.SphExistP

namespace ArtinAllFieldsProofs.EfAuto

theorem sphExist_holds : ArtinAllFieldsProofs.EfAuto.CohomologyComparison.SphExist := ArtinAllFieldsProofs.EfAuto.SphExistP.sphExist_holds'

end ArtinAllFieldsProofs.EfAuto
