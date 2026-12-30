import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEulerProduct.Reduction
set_option autoImplicit false
theorem ArtinGalois.HeckeEigenStandardLevel.s4J_holds : ArtinGalois.HeckeEigenStandardLevel.S4J := by
  unfold ArtinGalois.HeckeEigenStandardLevel.S4J
  intro hD hE hC hU hT
  exact ArtinGaloisProofs.EulerProductReduction.red hD hE ArtinGaloisProofs.EulerProductReduction.lvl hC hU hT
