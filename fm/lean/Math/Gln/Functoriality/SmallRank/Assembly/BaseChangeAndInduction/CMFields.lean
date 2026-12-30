import Gln.Functoriality.SmallRank.Assembly.BaseChangeAndInduction.ConverseForInduction
import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.Main
import Gln.Functoriality.SmallRank.Assembly.UnitaryGroups.ConvergenceNonvanishing
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Main
namespace BaseChangeAndInduction.Main
open RankinSelbergTheory.Main
theorem classConverseTheorem_holds : ConverseTheoremClassForm := BaseChangeAndInduction.classConverseTheorem_of_rankinSelberg (UnitaryConverseTheorem.convergence_of_unitaryLift (UnitaryBaseChange.uLift isobaricStrongMultiplicityOne_holds₂ glob ms h2)) sha part ent localFactorsHaveNoPoles_holds fe glob exponentBounds_holds twistComponentsAgree_holds
theorem bcw : BCw := (cm classConverseTheorem_holds).1
theorem automorphic_induction_holds : AIw := (cm classConverseTheorem_holds).2.1
theorem desc : Desc := (cm classConverseTheorem_holds).2.2.1
theorem locS : WeakLiftSplitExactness := (cm classConverseTheorem_holds).2.2.2
theorem locBC2' : LocBC2 := locBC2 classConverseTheorem_holds
end BaseChangeAndInduction.Main
