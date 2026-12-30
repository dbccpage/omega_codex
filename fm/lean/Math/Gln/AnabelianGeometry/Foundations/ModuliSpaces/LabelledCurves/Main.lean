import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.IntegerPolynomials
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.RigidRange

namespace PadicSections
namespace G
namespace LabelledCurveModuli

def C1All : Prop := ∀ (k : Type) [Field k] (g n : ℕ) (X : Cu k (n + 1)), C1 k g n X

def CurveReconstructionOfParts : Prop := C1All → CurveReconstructionCore → RootClauseOfModularity → CurveReconstructionFromReductions

theorem curveReconstructionFromReductions_of (h : CurveReconstructionOfParts) (h1 : C1All) (hc : CurveReconstructionCore) (hf : RootClauseOfModularity) : CurveReconstructionFromReductions := h h1 hc hf

end LabelledCurveModuli
end G
end PadicSections
