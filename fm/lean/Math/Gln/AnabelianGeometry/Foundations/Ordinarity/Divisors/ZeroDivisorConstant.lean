import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem exists_eq_algebraMap_of_isDivOf_zero₃ (hB : PadicSections.V.CurveBasicProperties.{u})
    (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunField k F)
    (f : F) (hD : IsDivOf k F f 0) : ∃ c : k, f = algebraMap k F c := by
  obtain ⟨-, -, -, h1, -⟩ := hB k F hF
  have hL : InL (0 : HDiv k F) f := PadicSections.V.InL_of_le hD (by simp)
  exact PadicSections.V.const_of_finrank le_rfl h1 (PadicSections.V.mem_of_InL hL)

theorem constant_of_divisor_eq_zero_of_curveFacts (hB : PadicSections.V.CurveBasicProperties.{u}) (q : ℕ) : UnitFunctionIsConstant.{u} q := by
  intro k F _ _ _ _ _ _ _ hF _ _ _ _ _ f _ hD
  exact exists_eq_algebraMap_of_isDivOf_zero₃ hB k F hF f hD

end O
end PadicSections
