import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalStatements.InducedFunctionalEquation
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.Reduction
set_option autoImplicit false

theorem ArtinGalois.ConditionalReductions.nIndFE_holds : ArtinGalois.ConditionalReductions.NIndFE := by
  unfold ArtinGalois.ConditionalReductions.NIndFE ArtinGalois.ComparisonReductions.NIndFE ArtinGalois.LocalConstantReductions.NIndFE
  intro hStd _hL2 hOE hOF _hOP hBr hW hP hLent
  exact ArtinGaloisProofs.InductionFunctionalEquation.induced_functionalEquation_of_localConstants hStd hLent hBr hOE hOF hW hP
