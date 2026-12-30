import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.BottomDegree
set_option autoImplicit false
theorem ArtinGalois.HarmonicCochainModel.harmonicDegreeOfParts_holds : ArtinGalois.HarmonicCochainModel.HarmonicDegreeOfParts := by
  unfold ArtinGalois.HarmonicCochainModel.HarmonicDegreeOfParts
  intro h1 h2 h3 hp B D U Uw S A M f hn hS hex hL hsph hsat
  exact ⟨h1 hp D Uw S A M, h2 hp D Uw S A M, h3 hp D U Uw S A M f hn hS hex hL hsph hsat⟩
