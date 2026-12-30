import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TensorDecomposition.TwoHalves
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.CuspidalOccurrence.cuspidalDescriptionOfOccurrence_holds : ArtinGalois.CuspidalOccurrence.CuspidalDescriptionOfOccurrence := by
  intro hC hO hWc hF hSL hLI hLE hBu hHE hBS hBW hIn B D
  exact ⟨ArtinGaloisProofs.p2.p2c_of hC hSL hLI hLE hBu hHE hIn D, ArtinGaloisProofs.p2.p2e_of hC hO hWc hF hSL hBS hBW hIn D⟩
