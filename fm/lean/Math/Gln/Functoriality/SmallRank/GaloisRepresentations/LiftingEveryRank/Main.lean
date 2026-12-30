import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.LiftingTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.WeightDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.BiquadraticBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.Signs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
section

namespace AutomorphyLifting.E
open AutomorphicTensorProduct.TensorProductFromCohomology
theorem upF_holds : T.UpF := T.upF global_property_holds exponent_finite_place_holds lifting_first_property_holds weakLiftFormalProperties_holds SP_unitaryIsobaricStrongMultiplicityOne BaseChangeAndInduction.Main.archimedeanBaseChange_holds (LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh).bcW
  (LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh).op4.op1.bC4 fieldConstructions_unconditional
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
theorem inp : SpectralCrystallineHypotheses := ⟨s, Crystallinity.CrystallinityAssembly.crystallineEvenRankCM_holds s⟩
theorem descFS : T.BiquadraticDescent := T.biquadraticDescent_of_weakBaseChange (LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh).op4.op1.dn (galoisRepresentationExistsEveryRank_holds (inp s)) at' SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds
  (LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh).bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
theorem automorphy_lifting_step_cm : AutomorphyLiftingStepCM := automorphyLiftingStepCM_of (liftGS (inp s)) (AutomorphyLifting.liftGS s) upF_holds (descFS s) at'
theorem automorphy_lifting_split_cm : AutomorphyLiftingSplitCM := automorphyLiftingSplitCM_of (automorphy_lifting_split (inp s)) upF_holds (descFS s)
end AutomorphyLifting.E
end
section

namespace AutomorphyLifting.LiftingStatements
theorem lift_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : Lift := lift_of (AutomorphyLifting.E.automorphy_lifting_step_cm s) (AutomorphyLifting.E.automorphy_lifting_split_cm s) (UnitaryTraceFormula.SpectralExpansionConsequences.galW s)
end AutomorphyLifting.LiftingStatements
end
