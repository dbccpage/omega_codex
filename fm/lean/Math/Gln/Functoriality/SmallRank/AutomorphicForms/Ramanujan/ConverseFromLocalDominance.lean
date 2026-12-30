import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.ConverseWithDominance
import Gln.Functoriality.SmallRank.Assembly.BaseChangeAndInduction.CMFields
namespace CyclicBaseChange
open RankinSelbergTheory.Main BaseChangeAndInduction.Main
theorem converse_with_dominance_of_localDominance (h : LocDom) : ConvD :=
  ConverseTheoremDominance.converse_with_dominance_of_converse h (UnitaryConverseTheorem.convergence_of_unitaryLift (UnitaryBaseChange.uLift isobaricStrongMultiplicityOne_holds₂ glob ms h2)) glob exponentBounds_holds
    (BaseChangeAndInduction.padNice glob sha part ent localFactorsHaveNoPoles_holds fe twistComponentsAgree_holds) (BaseChangeAndInduction.epsFin glob sha)
end CyclicBaseChange
