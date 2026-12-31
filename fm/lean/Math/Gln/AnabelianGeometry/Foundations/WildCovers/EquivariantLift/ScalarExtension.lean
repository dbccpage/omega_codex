import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.EquivariantLift.Stages
import Gln.AnabelianGeometry.Foundations.WildCovers.EquivariantLift.ExtendedMap

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

theorem equivariantMatrixMapBaseChange_holds : EquivariantMatrixMapBaseChange := by
  intro p _ g k _ ρ χ q m m0 Dt ζ P d κ w hW Φ hΦp hΦe
  refine ⟨MatrixMapScalarExtension Φ, ?_, ?_, fun X => matrixMapScalarExtension_ext Φ X⟩
  · intro X
    show ∑ a, ∑ b, X a b • L9_ext (Φ (Matrix.single a b 1)) ∈ PrimitiveSubmodule q m d w
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (vectorScalarExt_mem_primitiveSubmodule hW _ (hΦp _))
  · intro σ hσ X
    exact matrixMapScalarExtension_eq Φ (ρ σ) (ρ σ⁻¹) (hΦe σ hσ) X

end Y
end PadicSections
