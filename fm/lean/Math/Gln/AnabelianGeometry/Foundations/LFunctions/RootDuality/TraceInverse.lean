import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.DivisorFunction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem trace_inv_eq_det_inv_mul_trace {E : Type} [Field E] (M : Matrix.GeneralLinearGroup (Fin 2) E) :
    Matrix.trace ((M⁻¹ : Matrix.GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) =
      (Matrix.det (M : Matrix (Fin 2) (Fin 2) E))⁻¹ * Matrix.trace (M : Matrix (Fin 2) (Fin 2) E) := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.trace_smul,
    Matrix.adjugate_fin_two, smul_eq_mul]
  congr 1
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp [add_comm]

theorem normalisedTrace_inv {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ)
    (hs2 : ∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) (g : HE.GK C) :
    y0 j W s g⁻¹ = y0 j W s g := by
  have hs0 : (s g : EllAdicAlgClosure l) ≠ 0 := (s g).ne_zero
  simp only [y0, map_inv, trace_inv_eq_det_inv_mul_trace, map_mul, map_inv₀, ← hs2, Units.val_inv_eq_inv_val]
  field_simp

end FunctionFieldLFunctionRoots
end G
end PadicSections
