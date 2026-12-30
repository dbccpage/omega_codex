import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TsenUnderdeterminedSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Tsen.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Tsen.NormForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TwoCocycles.CocycleExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TwoCocycles.CentralEmbeddingProblems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Inertia.Generators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Inertia.SemilinearAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Inertia.FiniteRamification
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.ProjectiveLifts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.ConjugateGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.MarkedSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.KummerCharacters.LineGroupPresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.KummerCharacters.MarkedGaloisAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LineGroup.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LineGroup.Quotient

namespace AbsoluteGrothendieck.PuncturedLineInertia

theorem tsen_existsNontrivialSolution_holds : TsenBaseNontrivialSolution := UnderdeterminedSystems.tsen_underdetermined_existsNontrivialSolution
theorem tsenTheorem_holds : TsenTheorem := TsenTheorem₂.tsenTheorem_of_existsNontrivialSolution tsen_existsNontrivialSolution_holds
theorem cuspidalStabilizerNormalizes_holds : NormStatement := TsenTheorem₂.cuspidalStabilizerNormalizes_of_tsenTheorem tsenTheorem_holds

variable (p : ℕ) [Fact p.Prime]

theorem chiOnH2IffWeightCondition_holds₃ : H2ConditionOpenSubgroup p := TwoCocycles.hc_h2 p cuspidalStabilizerNormalizes_holds
theorem riemannRochSpaceReduction_holds₂ : LiftingStatement p := TwoCocycles.hc_lift p (chiOnH2IffWeightCondition_holds₃ p)
theorem freeness_holds₅ : FreenessStatement p := ProPGroups.projective_freeness_holds p
theorem markingTheorem_holds₃ : MarkingTheorem p := ProPGroups.markingTheorem_holds₂ p
theorem w84_Nu : Nu_Cut p := In.in_nu p
theorem w84_Pow : Pow_Cut p := In.in_pow p
theorem w84_Kch : Kch_Cut p := LineKummerCharacters.kummer_characters_holds p
theorem w84_Fin : Fin_Cut p := In.in_fin p
theorem w84_PrL : UnramifiedEmbeddingSolutions p := LineKummerCharacters.unramifiedEmbeddingSolution_of_hypotheses p (riemannRochSpaceReduction_holds₂ p) (w84_Nu p) (w84_Pow p) (w84_Fin p)
theorem w84_Mk : Mk_Cut p := In.in_mk p (w84_Nu p) (w84_Pow p)
theorem proPPadicPowers_holds₂ : ProPPadicPowers p := ProPGroups.proPPadicPowers_holds p
theorem puncturedLineGroupType_holds : PuncturedLineGroupType p := LineKummerCharacters.puncturedLineGroupType_of_freeness_of_marking p (w84_PrL p) (freeness_holds₅ p) (markingTheorem_holds₃ p) (ProPGroups.markSys_of_freeSys_of_prod_eq_one p)
theorem puncturedLineGroupMarked_holds : PuncturedLineGroupMarked p := LineKummerCharacters.puncturedLineGroupMarked_of_puncturedLineGroupType p (puncturedLineGroupType_holds p) (w84_Mk p) (proPPadicPowers_holds₂ p)
theorem puncturedLineGroupExists_holds : PuncturedLineGroupExists p := LineGaloisGroup.puncturedLineGroupExists_of_puncturedLineGroupType p (w84_Nu p) (w84_Mk p) (proPPadicPowers_holds₂ p) (puncturedLineGroupType_holds p)
theorem puncturedLineGroupQuotient_holds : PuncturedLineGroupQuotient p := LineGaloisGroup.lineGroup_puncturedLineGroupQuotient p

end AbsoluteGrothendieck.PuncturedLineInertia
