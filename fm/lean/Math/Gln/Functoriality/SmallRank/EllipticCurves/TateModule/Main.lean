import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.PointMapAdditivity
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.FormalGroup
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.KernelBound
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Degree
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ParallelogramLaw
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.GoodReduction
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Determinant
import Gln.Functoriality.SmallRank.NumberFields.Towers.QuadraticSteps
namespace EllipticTateModule.L
theorem pm : T.PointMapAdditive := pointMap_additivity_holds
theorem red : T.ReductionIsHom := t_red fg
theorem deg : T.DegreeIsQuadraticForm := EllipticTateModule.deg pm EllipticTateModule.loc red
theorem n1 : T.N1 := EllipticTateModule.n1 pm fg red kernelBound_places_statement_holds deg
theorem n2 : T.N2 := EllipticTateModule.n2 pm fg red kernelBound_places_statement_holds deg
theorem n3 : T.N3 := EllipticTateModule.n3 pm red kernelBound_places_statement_holds deg n1
theorem ord : T.ORD := EllipticTateModule.ord pm EllipticTateModule.loc fg red kernelBound_places_statement_holds deg n1
theorem existenceProperty : T.TateModuleExistence := EllipticTateModule.existenceProperty pm n1 ta
theorem n2s : T.N2s := EllipticTateModule.n2s pm fg red kernelBound_places_statement_holds deg
theorem goodReductionBasics₂ : T.GoodReductionBasics := EllipticTateModule.goodReductionBasics₂ pm red fg n1 n2 n2s ta existenceProperty
theorem tateModuleGoodReduction₂ : T.TateModuleGoodReduction := EllipticTateModule.tateModuleGoodReduction₂ pm red fg n1 n2 n2s ta
theorem fiveTorsionSplitOrdinary_holds : T.FiveTorsionSplitOrdinary := EllipticTateModule.fiveTorsionSplitOrdinary_of_tateModule pm red fg n1 n2 n2s ta existenceProperty
theorem cheb : CharactersWithLocalConditions.Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
theorem tateDeterminantCyclotomic_holds : T.TateDeterminantCyclotomic := EllipticTateModule.tateDeterminantCyclotomic_of_chebotarev cheb existenceProperty goodReductionBasics₂ tateModuleGoodReduction₂
theorem ordinaryUnramifiedQuotient_holds : T.OrdinaryUnramifiedQuotient := EllipticTateModule.ordinaryUnramifiedQuotient_of_reduction pm red n1 n2 ord ta existenceProperty
end EllipticTateModule.L
