import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodalDataFieldStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Main

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
variable (p : ℕ) [Fact p.Prime]

theorem induced_isomorphism_inputs_hold : In p := ⟨CrossedProductExtension.localTheoremOneCusp_holds₂ p, ProPCurveIsomorphisms.groupIsoFromFieldIsoPosCusps_holds p, ProPCurveIsomorphisms.place_stabilisers_holds p, ProPCurveIsomorphisms.field_isomorphisms_holds p, CurveSurfaceGroup.inertia_image_finite_pGroup_holds p,
  CurveSurfaceGroup.curveGroupExists_holds p, CurveSurfaceGroup.surfaceGroup_marking_holds p, CurveSurfaceGroup.w86_Sec p, CurveSurfaceGroup.w86_Rho p⟩

end AbsoluteGrothendieck.MarkedGraphOfGroups
