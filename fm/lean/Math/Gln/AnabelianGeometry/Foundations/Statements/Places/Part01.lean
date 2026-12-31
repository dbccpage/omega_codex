import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

def FixedElementStatement : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (M : IntermediateField K (HE.Cl K)) (c : HE.Cl K),
  (∀ g ∈ M.fixingSubgroup, g c = c) → ∃ j : ℕ, c ^ p ^ j ∈ M

end AffineCurveCorrespondences
end G
end PadicSections
