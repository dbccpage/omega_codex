import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TreeAndVertexCurves
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.Gluing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.ThicknessClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.InnerAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.InducedSurjectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TowerIsomorphisms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.IsomorphismLifting.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.Main

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
variable (p : ℕ) [Fact p.Prime]

theorem extensionIsoFromTowers_holds : ExtensionIsoFromTowers₂ p := extensionIsoFromTowers_proof
theorem curveIsoLiftsToExtensions_holds : CurveIsoLiftsToExtensions₂ p := liftE_main
theorem actionOnUnionOfTowers_holds₂ : ActionOnUnionOfTowers p := as_glue (induced_isomorphism_inputs_hold p) (extensionIsoFromTowers_holds p) (vertexStabiliserProperties_holds p)
theorem parameterKummerCocycle_holds₂ : KummerCocycleProperties p := kap_of (induced_isomorphism_inputs_hold p)
theorem edgeThicknessClass_holds₃ : EdgeThicknessClass₃ p := as_T (parameterKummerCocycle_holds₂ p) (vertexStabiliserProperties_holds p)
theorem w89_Inj : Inj_Cut p := as_inj
theorem nodalIsomTheoremFixedGraph_of (h : Ext_Cut p) : NodalIsomTheoremFixedGraph p := nodalIsomTheoremFixedGraph_of₂ (induced_isomorphism_inputs_hold p) (extensionIsoFromTowers_holds p) (curveIsoLiftsToExtensions_holds p) (discFunctionProperties_holds₄ p) (parameterKummerCocycle_holds₂ p)
  (edgeThicknessClass_holds₃ p) h (w89_Inj p) (w89_Lim p) (vertexStabiliserProperties_holds p)

end AbsoluteGrothendieck.MarkedGraphOfGroups
