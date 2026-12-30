import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FiniteOverCompositum

noncomputable section

namespace PadicSections
namespace G

open HE

theorem functionFieldOverClosureConstants_holds : FunctionFieldOverClosureConstants := by
  intro p hp ka K _ _ _ _ _ hK L hL hKL hT hAC
  obtain ⟨T, hTf, hLeq⟩ := hT
  letI algL : Algebra (ClosureConstantField (K := K) p) L := SubfieldInclusionAlgebra hL
  letI algkF : Algebra (ClosureConstantField (K := K) p) (ConstantFieldCompositum₃ ka K) :=
    (Subfield.inclusion (closureConstantField_compositum_second (K := K) p ka)).toAlgebra
  letI algFL : Algebra (ConstantFieldCompositum₃ ka K) L :=
    (Subfield.inclusion (functionFieldOverConstants_kkL p ka L hL hKL)).toAlgebra
  have : IsScalarTower (ClosureConstantField (K := K) p) (ConstantFieldCompositum₃ ka K) L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hF := isFunField_closureConstantField_compositum (K := K) p ka hK
  have : FiniteDimensional (ConstantFieldCompositum₃ ka K) L := finiteDimensional_over_compositum p ka L hL hKL T hTf hLeq
  exact isFunField_of_finiteDimensional₅ hF

end G
end PadicSections

end
