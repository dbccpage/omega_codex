import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.RankEquality
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.FibreComparison
set_option autoImplicit false
theorem ArtinGalois.Fam.cmpInN3_holds : ArtinGalois.Fam.CmpInN3 := fun hQ => ArtinGaloisProofs.cmpin.cmpIn_of_cmpQ hQ
