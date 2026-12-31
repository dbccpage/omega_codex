import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GluingAndThickness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.Main

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
variable (p : ℕ) [Fact p.Prime]

theorem w89_Ext : Ext_Cut p := ext_main p
theorem stabiliserIsosGlueToFlagFixing_holds : StabiliserIsosGlueToFlagFixing p := ext1_main p
theorem nodalIsomTheoremFixedGraph_holds₂ : NodalIsomTheoremFixedGraph p := nodalIsomTheoremFixedGraph_of p (w89_Ext p)

end AbsoluteGrothendieck.MarkedGraphOfGroups
