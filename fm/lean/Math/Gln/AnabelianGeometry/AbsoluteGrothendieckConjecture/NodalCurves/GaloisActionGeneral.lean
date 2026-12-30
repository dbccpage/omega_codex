import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.MarkedIsomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GaloisAction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.EquivariantIsomorphisms.Main

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
variable (p : ℕ) [Fact p.Prime]

theorem actionOnCurveDatum_holds₄ : ActionOnCurveDatum p := act_of (induced_isomorphism_inputs_hold p) (extensionIsoFromTowers_holds p) (vertexStabiliserProperties_holds p) (parameterKummerCocycle_holds₂ p) (edgeThicknessClass_holds₃ p)
theorem nodalIsomTheorem_holds₂ : NodalIsomTheorem p := nodalIsomTheorem_of (induced_isomorphism_inputs_hold p) (extensionIsoFromTowers_holds p) (curveIsoLiftsToExtensions_holds p) (discFunctionProperties_holds₄ p) (parameterKummerCocycle_holds₂ p) (edgeThicknessClass_holds₃ p)
  (stabiliserIsosGlueToFlagFixing_holds p) (w89_Lim p) (vertexStabiliserProperties_holds p)

end AbsoluteGrothendieck.MarkedGraphOfGroups
