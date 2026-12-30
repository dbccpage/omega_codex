import Gln.ArtinConjecture.GaloisFields.Families.LocalModels.HomotopyTransfer
set_option autoImplicit false
theorem ArtinGalois.Fam.localMinimalModelOfReduction_holds : ArtinGalois.Fam.LocalMinimalModelOfReduction := by
  unfold ArtinGalois.Fam.LocalMinimalModelOfReduction
  exact fun hF hS hC hM => ArtinGaloisProofs.ChainMapMatrix.localMinimalModelExists_of (ArtinGaloisProofs.ChainMapMatrix.localFiniteModelExists_of hF hS hC) hM
