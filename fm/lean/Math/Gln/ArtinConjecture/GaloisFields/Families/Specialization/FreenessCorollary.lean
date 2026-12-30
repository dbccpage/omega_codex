import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.Conclusion
import Gln.ArtinConjecture.GaloisFields.Families.Specialization.Freeness
import Gln.ArtinConjecture.GaloisFields.Families.CochainModel.Main
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.DoubleCosetDecomposition
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.StabilizerResolution
import Gln.ArtinConjecture.GaloisFields.Families.Specialization.Openness
import Gln.ArtinConjecture.GaloisFields.Families.Matching.HeckeMatching
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.RetractData.RetractOfMatching
import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.TwistLimit
import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.RetractData
import Gln.ArtinConjecture.GaloisFields.Families.KonigLemma.RetractData
import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.RetractData
import Gln.ArtinConjecture.GaloisFields.Families.KonigLemma.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.TopExistence
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.LevelStability02
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientRings.GroupRingAugmentation
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.OpenIdeals
import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.KrullIntersection
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.UniformLevel
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientRings.Openness
import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.CoefficientRing
import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.Cochains
import Gln.ArtinConjecture.GaloisFields.Families.Cochains.UniformiserScalarRelation
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.RetractData.Finiteness
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.RetractData.Reduction
import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.HeckeReductionAtPlace
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.CommutingOperators.AuxiliaryPlace
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.RetractData.ReductionSurjective
import Gln.ArtinConjecture.GaloisFields.Families.HeckeActionOnComplexes.HomotopyReduction
set_option autoImplicit false

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.specFreeTC_holds : ArtinGalois.Fam.SpecFreeTC := by
  unfold ArtinGalois.Fam.SpecFreeTC
  intro hO hL hN
  exact freeSpecializationOfFiniteModel_holds (ccModelInN_holds hO double_coset_decomposition_holds levelStabiliserTypeFPInfinity_holds)
    (retractsAtLargeLevelsOfMatching_holds (heckeMatchingOfLevelLowering_holds hL opUnif_holds aKOpen_holds hO galStabIn_holds iwasawaCompleteForOpenIdeals_holds openFin_holds)
      (retractOfHeckeMatchingCriterion_holds hO hN iwasawaCompleteForOpenIdeals_holds openFin_holds galStabIn_holds uOperatorUniformizerChange_holds rnComm_holds)
      opUnif_holds aKOpen_holds)
    hO opUnif_holds (twLimN_holds limInter_holds limRing_holds) toFin_holds
    (konigRetN_holds retFFin_holds retFRed_holds homotopyReducesModIdeal_holds redSurj_holds limTopW_holds aKOpen_holds openFin_holds)
    (limitRetractOfLimitRing_holds limRing_holds)
    (konigTopN_holds retFFin_holds homotopyReducesModIdeal_holds limTopW_holds limRing_holds aKOpen_holds openFin_holds)
    (topExN_holds hO limInter_holds limRing_holds limCc_holds)
