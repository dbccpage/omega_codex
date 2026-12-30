import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Assembly
import Gln.Functoriality.SmallRank.EllipticCurves.OverCMFields.QuadraticOrderIsogeny
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.IsogenyAgreement
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.GoodReductionIsogeny
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ObjectExtension
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.LegsProper
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.LegsFiniteEtale
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.LegsMonomorphism
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.FrobeniusSection
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.LevelSpecialisation
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.CMAlongIsogenies
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.EndomorphismDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.ClopenGenericFibres
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.QuasiFiniteGenericSplitting
section
namespace MiddleDegreeVanishing.HeckeCorrespondence.Done
open MiddleDegreeVanishing.LocDone MiddleDegreeVanishing.SG.Done
theorem cjPts' : HeckeCorrGeometricPoints := cjPts_of dict
theorem cjProp' : HeckeCorrLegsProper := heckeCorrLegsProper_of_goodIso₂ (MiddleDegreeVanishing.SG.good_reduction_of_isogenous₂ MiddleDegreeVanishing.SG.objectExtension_holds₂) objAt'
theorem cjEt' : HeckeCorrLegsFiniteEtale := heckeCorrLegsFiniteEtale_of_proper₂ cjPts' cjProp' dict objAt' localIsogenyCalculus_holds
theorem cjFour' : HeckeCorrTopLegsIso := heckeCorrTopLegsIso_of_proper cjPts' cjProp' objAt' localIsogenyCalculus_holds height
theorem corrOf' : HeckeCorrIntegralPoints := heckeCorrIntegralPoints_of_proper_of_finiteEtale₂ cjProp' cjEt'
theorem rlEx' : ReductionSystemExists := reductionSystemExists_of_heckeCorrespondence objAt' act entry relCalc levelStructureCalculus_holds₃ specializationMapSurjective_holds₄ isogT_holds isogM_holds dict latT cjEx' cjPts' corrOf'
theorem corLoc_of_kernelConditionOpenAtOrdinary (fo : KernelConditionOpenAtOrdinary) : CorLoc :=
  corLoc_of' dict cjProp' cjEt' cjFour' rlEx' (fEx localIsogenyCalculus_holds frobenius_twist_calculus objAt' cjProp') fo ordCM_holds
theorem ordAll' (h₁ : ExistsCMPoint) (h₂ : Orb) (h₃ : LocEnd) (h₄ : UniformisedCompactification.Cmp) (h₅ : AlgebraicValuationRingsAbovePrime) : OrdAll :=
  ordAll_of h₁ h₂ h₃ cmOrb cmDown cmSpread (cmOrd ordCM_holds polOf) (EtaleDuality.clopen 2 Nat.prime_two) h₄ h₅
end MiddleDegreeVanishing.HeckeCorrespondence.Done
end
section
namespace MiddleDegreeVanishing.HeckeCorrespondence.Done
open MiddleDegreeVanishing.LocDone
theorem corLoc : CorLoc := corLoc_of_kernelConditionOpenAtOrdinary (fOpen localIsogenyCalculus_holds nilCalc rkCalc)
end MiddleDegreeVanishing.HeckeCorrespondence.Done
end
