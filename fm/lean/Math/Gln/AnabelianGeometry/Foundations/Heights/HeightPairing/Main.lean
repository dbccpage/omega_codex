import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.HeightPairing.Assembly
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedFields.TranscendentalElementMoved

namespace PadicSections.G.HomAdjointConclusion

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

theorem heightPairing_of_height_properties (hXs : PlaceDivisorTenthStatement) (hHt : HeightStatement) (hHtp : HeightAdditiveOnProducts) : AdjointClosedUnderOperations :=
  PadicSections.G.HomAdjointAssembly.heightPairing_of_transcendental_moved (PadicSections.G.TranscendentalElementMoved.transcendental_element_moved_of hXs) hHt hHtp

end PadicSections.G.HomAdjointConclusion
