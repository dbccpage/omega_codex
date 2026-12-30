import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.RegularAlgebraicWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BasicWeight.RegularAlgebraicSphericalVector
set_option autoImplicit false
open Filter
noncomputable section

theorem ArtinGalois.CuspidalCohomologyInputs.regularAlgebraicModelOfHasWeight_holds : ArtinGalois.CuspidalCohomologyInputs.RegularAlgebraicModelOfHasWeight := by
  unfold ArtinGalois.CuspidalCohomologyInputs.RegularAlgebraicModelOfHasWeight
  intro B D lam f hn hs hw
  obtain ⟨f', hn', h1, h2, h3, h4⟩ := ArtinGalois.Fam.regularAlgebraicVectorSameSatake_holds D lam f hn hs hw
  exact ⟨f', hn', h1, h2, Eventually.of_forall h3, h4⟩
