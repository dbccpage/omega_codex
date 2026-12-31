import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ArithmeticFiniteness.FiniteTest
set_option autoImplicit false
theorem ArtinGalois.ArithmeticCohomologyFiniteness.arithJ_holds : ArtinGalois.ArithmeticCohomologyFiniteness.ArithJ := by
  unfold ArtinGalois.ArithmeticCohomologyFiniteness.ArithJ
  exact fun h => ArtinGaloisProofs.FiniteTestDetection.finDimH_of (ArtinGaloisProofs.FiniteTestDetection.finTest_of h)
