import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.InertiaLocalTheorem.SectionOverOpenSubgroup

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights
variable (p : ℕ) [Fact p.Prime]

theorem completeCurveLocalTheorem_holds : CompleteCurveLocalTheoremFromWeights p := InertiaLocalTheorem.completeCurveLocalTheorem_of_inertiaChiOnH2Iff (inertiaChiOnH2Iff_holds p)
theorem equivalenceWithoutWeights_holds : EquivalenceWithoutWeights p := equivalenceWithoutWeights_of_completeCurveLocalTheorem p (completeCurveLocalTheorem_holds p)
theorem smoothXorCofinalNodes_holds : SmoothXorCofinalNodes p := EitherN_of p (completeCurveLocalTheorem_holds p)
theorem smoothXorGraphFromOpenChi_holds : SmoothXorGraphFromOpenChi p := EitherO_of p (completeCurveLocalTheorem_holds p)
theorem globalChiOnH2FromWeights_holds : GlobalChiOnH2FromWeights p := H2E_of p (completeCurveLocalTheorem_holds p)

end AbsoluteGrothendieck.CharacterOnH2FromWeights
