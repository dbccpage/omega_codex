import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.Gluing
import Gln.AnabelianGeometry.Foundations.Curves.PlacesInCover.NormalClosure
import Gln.AnabelianGeometry.Foundations.Curves.PlacesInCover.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.Main
noncomputable section
namespace PadicSections.G.LocalCurveModels
theorem trace_along_cover_of_split (hND : NoDefect₂) (h7 : M7) (hr : TCr) (h0 : M0) (h1 : M1) (h2 : M2) (h3 : M3) (hG0 : G0) (hL0 : L0)
    (hL2 : L2) (hG1 : G1) : TraceAlongCurveMapStatement :=
  traceAlongCoverReduction_holds TC0_holds TCg_holds hr (approximate_addition_of_model_facts hND h1 h2 h3) h0 h1 h2 h3 h7 hG0 hL0 hL2 hG1
end PadicSections.G.LocalCurveModels
