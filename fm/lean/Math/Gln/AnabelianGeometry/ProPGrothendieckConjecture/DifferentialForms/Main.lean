import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.KeyLemma
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.Injectivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.SpanningForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.TowerAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.NaturalityAndCount
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.TowerClasses.SurfaceGroupTowers

noncomputable section
namespace ProPGrothendieck
variable (p : ℕ) [Fact p.Prime]
theorem differential_forms_all_statements : KeyPointsOfMetabelianJets p ∧ FormMapInjective p ∧ FormsSpanStatement p ∧ FormDimensionCount p ∧ FormMapNatural p ∧ TOW p :=
  ⟨key_main p, inj_main p, formsSpan_of_differentialOfCharacter (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.closedSurfaceTowers_Om1 p) (inj_main p), cnt_of (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.closedSurfaceTowers_Om1 p) (inj_main p),
    nat_of (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.closedSurfaceTowers_Om1 p), tow_main⟩
end ProPGrothendieck
