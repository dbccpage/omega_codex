import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.CountAtPoints
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.BoundedPoles
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TwoLegs
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LocalGroups
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics

theorem countAtPoints_of_span : BaseChangeHypotheses₂ → CuspFormsFiniteSupport → RelationKillingKernelSpan → CuspidalLegRelation → CuspidalTypeRealization → CuspidalPointCountForAll := fun hKt fs spn re cp => by
  obtain ⟨-, h0, h1, -, pt, -, wl, he, -, ro, ir, s0, -, -, c1, c2, -⟩ := id hKt
  have br := localGroups_of_constantExtension h0
  exact UrCpCntP_main h0 hKt cp (untwistedSideTraceAsSum_of_premises h0 fs spn (supportedCharpolySet_of_premises h0 br) (heckeKernelTrace_of_traceFormula h0 br h1 wl he (spectralTwoLegs_of_premises h0 br he) (spectralTwistedFrobenius_of_premises h0)) ro ir s0 re) (constantExtensionRationalSums_of_premises h0 pt c1 c2)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
