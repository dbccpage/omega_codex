import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.StabilisersShapiro
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.FiniteDoubleCosets
set_option autoImplicit false

theorem ArtinGalois.Fam.double_coset_decomposition_holds : ArtinGalois.Fam.DoubleCosetSpaceFinite := by
  unfold ArtinGalois.Fam.DoubleCosetSpaceFinite
  intro B D U hU _
  exact ArtinGaloisProofs.FiniteDoubleCosetDecomposition.exists_finite_double_coset_representatives (K := D.K) (n := D.N) U hU
