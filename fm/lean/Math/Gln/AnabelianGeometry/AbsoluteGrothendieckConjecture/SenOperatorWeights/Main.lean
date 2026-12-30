import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Assembly.LocalBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.SenMatrixExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Functoriality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Abelianisation.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Abelianisation.OccurringWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Abelianisation.OpenSubgroupModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.RelationModule.AugmentationIdeal
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SemisimpleJets.WeightEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ConjugationAction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.LeafAutomorphism.LeafAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.FiniteIndexMultiplicities.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.GaussPointLeaf
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Collected

namespace AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.T0
variable (p : ℕ) [Fact p.Prime]

theorem senMatrixExistence_holds : SenMatrixExists₂ p := by apply Sen.exists_sen_matrix
theorem senFunctoriality_holds : Fun_Cut p := by apply Sen.sen_functoriality
theorem cocycleTwist_holds : Sec_Cut p := by apply Sec.sc_sec
theorem w90_Ab : Ab_Cut p := by apply OpenSubgroupAbelianisation.ab_main
theorem relationModule_holds : Rel_Cut p := by apply Rel.relation_module_properties
theorem jetLemma_holds : Jet_Cut p := by apply Jet.semisimpleJets_holds
theorem koszulLine_holds : KoszulAnyGenusOfSemisimpleJets p := by apply KoszulLine.exists_eigenbasis_weight_one_line
theorem koszulPlane_holds : KoszulWeightMultiplicityOfSemisimpleJets p := by apply Kos2.exists_eigenbasis_weight_plane
theorem weightOneOccurs_holds₃ : WeightOneOccurs p := by apply OpenSubgroupAbelianisation.ab_pos
theorem w90_Ex : T0.ThickLeafModulesExist p :=
  (by apply OpenSubgroupAbelianisation.exists_openSubgroupModule : ExOf_Cut p) (senMatrixExistence_holds p) (senFunctoriality_holds p) (cocycleTwist_holds p) (w90_Ab p) (relationModule_holds p)
theorem eigenbasisWeightCount_holds₃ : EigenbasisWeightCount p := SenWeightsAssembly.as_locof p (jetLemma_holds p) (koszulLine_holds p) (koszulPlane_holds p) (w90_Ab p) (relationModule_holds p)
theorem conjugationOnCharacterDisc_holds : TwistedDiscActionIdentities p :=
  (by apply ConjugationAction₂.twisted_conj_acts_on_character_disc : TwAOf_Cut p) (senMatrixExistence_holds p) (senFunctoriality_holds p) (cocycleTwist_holds p) (relationModule_holds p)
theorem twistedConjugationAction_holds₄ : TwistedConjugationAction p := LeafAutomorphism₂.twisted_conj_acts_on_leaf p (conjugationOnCharacterDisc_holds p)
theorem separatedSubgroupShrinking_of_classesOnLine₂ (hC : ClassesStatement p) : SeparatedSubgroupShrinking p :=
  (by apply FiniteIndexMultiplicities.sh_main; exact w90_Ex p : ShOf_Cut p) (senFunctoriality_holds p) (relationModule_holds p) (eigenbasisWeightCount_holds₃ p) hC
theorem senOperatorWeights_of_noNegativeWeightWithLift (h : NoNegativeWeightWithLift p) : ThickLeavesTheorem p := SenWeightsAssembly.localBasisOfNoNegativeWeight_holds p h
theorem w90_T_of (hH : WeightOneOccurs p → HolonomyAssembly p) (hS : ThickLeafTheorem p) (hC : ClassesStatement p) (hB : T0.BaseChangeStatement p) (hD : ThickLeafPointLemma p)
    (hK : SimpleObjectsUpToTwist p) : ThickLeavesTheorem p :=
  senOperatorWeights_of_noNegativeWeightWithLift p (hH (weightOneOccurs_holds₃ p) (w90_Ex p) (eigenbasisWeightCount_holds₃ p) (twistedConjugationAction_holds₄ p) (separatedSubgroupShrinking_of_classesOnLine₂ p hC) hS hC hB hD hK)

end AbsoluteGrothendieck.OpenSubgroupModule
