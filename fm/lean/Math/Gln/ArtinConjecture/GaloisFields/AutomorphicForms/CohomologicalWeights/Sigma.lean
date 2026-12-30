import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.WeightComparison
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.CoefficientWeight
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.CuspidalCohomologyInputs.coefficientModuleIsAlgebraic_holds : ArtinGalois.CuspidalCohomologyInputs.CoefficientModuleIsAlgebraic := by
  unfold ArtinGalois.CuspidalCohomologyInputs.CoefficientModuleIsAlgebraic
  intro B D lam V _ _ σ hσ
  exact ⟨_, ArtinGaloisProofs.WeightConventionPairing.isWt hσ⟩
