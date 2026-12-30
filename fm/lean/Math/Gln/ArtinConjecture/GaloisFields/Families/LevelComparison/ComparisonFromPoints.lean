import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam

theorem complexHeckeComparisonOfPoint_holds : ArtinGalois.Fam.ComplexHeckeComparisonOfPoint := by
  intro H B D c W0 hyp226 hLevelSupportedAwayFromP n χ f φ hfin hm hlev _ _ hE
  exact H B D c W0 hyp226 hLevelSupportedAwayFromP n χ f hfin hm hlev hE.1

end ArtinGalois.Fam
