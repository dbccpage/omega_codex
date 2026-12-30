import Gln.AnabelianGeometry.Foundations.Curves.LocalExpansions.OrderOfValuation
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace PrincipalDivisorOrder

open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂

theorem isDivOf_functionDivisor_of_isAlgClosed {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (hL : B.IsFunField k L) (y : L) (hy : y ≠ 0) :
    B.IsDivOf k L y (dvF k y) := by
  have h : ∃ D : B.HDiv k L, B.IsDivOf k L y D := (PadicSections.V.CBaseT_base k L hL).2.2.1 y hy
  unfold dvF
  rw [dif_pos h]
  exact h.choose_spec

theorem orderTop_expansion_eq_functionDivisor {ka K k L : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field k] [IsAlgClosed k] [Algebra ka k]
    [Field L] [Algebra k L] [Algebra K L] (T : UnitRootTestData ka K k) (c : GeometricCurveData ka K k L) (D : DualNodeData k L T.m)
    (p b : ℕ) (hT : T.IsBoundedTestData p b) (hD : DualNodeData.IsCompatibleDualData T c D)
    (h2 : ∀ x, B.IsUnif x (algebraMap K L (T.pi (c.bl x) : K)))
    (h3 : ∀ v, {x | c.bl x = v}.ncard = v.deg)
    (h5 : ∀ (E : B.HDiv ka K) (E' : B.HDiv k L), (∀ x, E' x = E (c.bl x)) →
      B.LSp E' = Submodule.span k (algebraMap K L '' (B.LSp E : Set K)))
    (y : L) (hy : y ≠ 0) : (D.θ y).orderTop = (((dvF k y D.z : ℤ) : ℚ) : WithTop ℚ) := by
  have hU : B.IsUnif D.z (algebraMap K L (T.pi T.z : K)) := by
    have := h2 D.z; rwa [hD.2.2.1] at this
  have hv := isDivOf_functionDivisor_of_isAlgClosed hD.1.1 y hy D.z _ hU
  exact PlaceOrderComparison.ord_eq T c D p b hT hD h2 h3 h5 y hy _ hv

end PrincipalDivisorOrder
end G
end PadicSections
