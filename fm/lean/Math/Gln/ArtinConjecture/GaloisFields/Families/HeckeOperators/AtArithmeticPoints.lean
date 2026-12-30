import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountFiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.FiniteOrderPoint
set_option autoImplicit false
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.opsPMF2_holds : ArtinGalois.Fam.OpsPMF2 := by
  unfold ArtinGalois.Fam.OpsPMF2
  intro B D c W0 n χ f hfin hE
  exact ArtinGaloisProofs.opspmf.ops_fin W0 χ hfin hE
