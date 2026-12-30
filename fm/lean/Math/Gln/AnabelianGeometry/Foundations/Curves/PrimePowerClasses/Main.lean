import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.Part05
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.Part01
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.Part07
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.Part06
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.LocalPower
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.Part02
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.Part03
import Gln.AnabelianGeometry.Foundations.Curves.KummerCover.GlobalPower
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.Part04
import Gln.AnabelianGeometry.Foundations.Combinatorics.BipartiteGraphFlows.Main

namespace PadicSections.G.LocalCurveModels

theorem LtL_Top_holds (hGe : X.BoundedDegreeModelStatementA) (hCt : PadicSections.V.PicTorsionCardCharZeroOrAlgOverFinite) (h0 : M0) (h1 : M1) (h2 : M2)
    (h3 : M3) (h4 : M4) (h7 : M7) (hCn : ModelConstantsStatement) : ValuationRingModelStatement :=
  valuationRingModelStatement_of_powerClasses hGe hCt h0 primePowerClasses_lemma2 primePowerClasses_lemma1
    (scaledResidueOrderFibres_of (scaledResidueOrderFlow_of h1 h2 hCn)) LtL_Kc2_KaH_holds componentPicTorsionClass_holds
    (existsRootExponents_of h2) (rootExponentsQuotientSpan_of h2) (powerOfRootExponentsZero_of h0 h2 h4 h7)
    (representativesLeFlows_of_graphFlow bipartiteGraphFlows_holds h2 h3 h4)

end PadicSections.G.LocalCurveModels
