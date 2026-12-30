import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DegreeDecomposition.TransferFromDecomposition
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.Fam.degTrN_holds : ArtinGalois.Fam.DegTrN := by
  unfold ArtinGalois.Fam.DegTrN
  intro hD h2
  exact ArtinGaloisProofs.DoubleCosetDisjointPlaces.degTr_of hD h2
