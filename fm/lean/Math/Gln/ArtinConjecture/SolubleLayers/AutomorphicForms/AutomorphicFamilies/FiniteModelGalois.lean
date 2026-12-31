import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.GaloisModel
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.CohomologyIsomorphism
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.Operators
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.Naturality
import Gln.ArtinConjecture.GaloisFields.Families.OperatorsBaseChange.Main
open ArtinGalois.Fam ArtinGalois.Fam.FiniteModelHeckeGalois

theorem ArtinSoluble.X.Fr.FinModelHG_of (h : LevMatch) : FinModelHG := finiteModelOfLevelMatch_holds h (naturalFiniteModelOfOperators_holds (modelOperatorsOfBaseChange_holds hecke_galois_model_naturality_holds operators_baseChange_holds))
