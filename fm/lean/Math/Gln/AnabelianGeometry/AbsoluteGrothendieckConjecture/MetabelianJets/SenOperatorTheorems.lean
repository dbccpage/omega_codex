import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Assembly.LocalData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Assembly.HodgeTateJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Abelianisation.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Abelianisation.OccurringWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Abelianisation.OpenSubgroupModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.AugmentationIdeal
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.TwistedConjugation.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.LeafAutomorphism.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.Main

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule
open AbsoluteGrothendieck.OpenSubgroupModule
variable (p : ℕ) [Fact p.Prime]

theorem abelianisation_statement_holds : Ab_Cut p := by apply Abelianisation.ab_main
theorem relations_statement_holds : Rel_Cut p := by apply Rel.relation_module_properties_hold
theorem jets_statement_holds : Jet_Cut p := LocalDataAssembly₂.as_jet p
theorem weightOneOccurs_holds₂ : WeightOneOccurs p := by apply Abelianisation.ab_pos
theorem metabelianModulesExist_holds : MetabelianModulesExist p :=
  (by apply Abelianisation.openSubgroupModule_existence_reduction : ExOf_Cut p) (senMatrixExistence_holds p) (senFunctoriality_holds p) (cocycleTwist_holds p) (abelianisation_statement_holds p) (relations_statement_holds p)
theorem hasEigenbases_of_semisimpleOnJets (X : SurfaceGroupLiftData p) (h : ∀ M : OpenSubgroupAugmentationModule X, SemisimpleOnJets p M.toDat) : HasEigenbasesAtTorsionPoints X :=
  LocalDataAssembly₂.as_locof p (koszulLine_holds p) (koszulPlane_holds p) (abelianisation_statement_holds p) (relations_statement_holds p) X h
theorem hasEigenbases_of_jetsHodgeTate (X : SurfaceGroupLiftData p) (h : T0.AugmentationJetsHodgeTate p X.ρ ∨ MetabelianJetsHodgeTate p X.ρ) : HasEigenbasesAtTorsionPoints X := hasEigenbases_of_semisimpleOnJets p X (jets_statement_holds p X h)
theorem eigenbasisWeightCount_holds : EigenbasisWeightCount p := fun X M => X.jet M
theorem twistMatrixSenCommutation_holds : TwistMatrixSenCommutation p :=
  (by apply TwistedConjugation₃.twistedConj_acts_on_character_disc : TwAOf_Cut p) (senMatrixExistence_holds p) (senFunctoriality_holds p) (cocycleTwist_holds p) (relations_statement_holds p)
theorem twistedConjugationAction_holds : TwistedConjugationAction p := LeafAutomorphism.twistedConj_acts_on_leaves p (twistMatrixSenCommutation_holds p)
theorem separatedSubgroupShrinking_of_classesOnLine (hC : T0.ClassesStatement p) : SeparatedSubgroupShrinking p :=
  (by apply Multiplicities₂.sh_main; exact metabelianModulesExist_holds p : ShOf_Cut p) (senFunctoriality_holds p) (relations_statement_holds p) (eigenbasisWeightCount_holds p) hC

end AbsoluteGrothendieck.TM.OpenSubgroupModule
