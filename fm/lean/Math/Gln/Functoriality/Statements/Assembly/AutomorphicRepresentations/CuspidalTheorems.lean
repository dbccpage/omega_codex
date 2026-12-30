import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Hypotheses
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.CuspidalityCriteria
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.ScalarSubquotient
import Gln.Functoriality.Statements.Assembly.AdmissibleFields.Clauses
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.Main
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.ParameterUnique
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
namespace AutomorphicRepComparison
open AutomorphicRepresentation
theorem main0G (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : FunctorialityFormalSums := main_of_admissibleModelClauses hG (AdmissibleField.admissibleFieldClauses_hold hG)
theorem cuspidalityCriterion_and_familyLink (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : CuspidalityCriterion ∧ FamLink :=
  have c := TransferCuspidality.cuspidality_main hG
  ⟨cuspidality (automorphicHypotheses_of_assumption hG) c.2.1 (AdmissibleField.admissibleFieldClauses_hold hG) c.2.2.1 c.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.1
    c.2.2.2.2.2.2.2.2.2.2.2.1, (unitarySumCuspidalIffFamily_and_famLink_and_poleCriterion (automorphicHypotheses_of_assumption hG) c.2.1).2.1⟩
theorem checks2G (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ParameterConsistency :=
  checks2 (automorphicHypotheses_of_assumption hG) InducedModule.infinitePlaceParameterUnique_holds (WeilDeligneDictionary.checksS (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)) (ClosedImplications.LowRankResults.StrongMultiplicityOne₄.jac hG) CyclicBaseChange.V.l2_converse_at_infinity
end AutomorphicRepComparison
