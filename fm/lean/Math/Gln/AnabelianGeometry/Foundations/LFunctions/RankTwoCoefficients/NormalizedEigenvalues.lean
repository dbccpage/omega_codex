import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.DivisorFunction

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem exists_normalizedTrace_pow_eq_pow_add_inv_pow {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (hTP : TrPow) (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ)
    (hs2 : ∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E)))
    (g : HE.GK C) :
    ∃ b : EllAdicAlgClosure l, b ≠ 0 ∧ ∀ n : ℕ, y0 j W s (g ^ n) = b ^ n + b⁻¹ ^ n := by
  set c : EllAdicAlgClosure l := ((s g : EllAdicAlgClosure l))⁻¹ with hc
  set M : Matrix (Fin 2) (Fin 2) E := (W g : Matrix (Fin 2) (Fin 2) E) with hM
  set N : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l) := M.map j with hN
  have hsg : (s g : EllAdicAlgClosure l) ≠ 0 := (s g).ne_zero
  have hdetN : N.det = j M.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hN]
    simp [Matrix.map_apply]
  have hdet : (c • N).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, hdetN, ← hs2 g, hc, inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hsg)
  obtain ⟨b, hb0, hb⟩ := hTP (EllAdicAlgClosure l) ⟨c • N, hdet⟩
  refine ⟨b, hb0, fun n => ?_⟩
  rw [← hb n]
  have hWn : ((W (g ^ n) : Matrix.GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) = M ^ n := by
    rw [map_pow, Units.val_pow_eq_pow_val]
  have hsn : ((s (g ^ n) : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l) = (s g : EllAdicAlgClosure l) ^ n := by
    rw [map_pow, Units.val_pow_eq_pow_val]
  have htr : Matrix.trace (N ^ n) = j (Matrix.trace (M ^ n)) := by
    have hp : (M ^ n).map j = (M.map j) ^ n := map_pow ((j : E →+* EllAdicAlgClosure l).mapMatrix) M n
    rw [hN, ← hp, Matrix.trace_fin_two, Matrix.trace_fin_two]
    simp [Matrix.map_apply]
  change j (Matrix.trace ((W (g ^ n) : Matrix.GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E)) /
      ((s (g ^ n) : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l) = Matrix.trace ((c • N) ^ n)
  rw [hWn, hsn, smul_pow, Matrix.trace_smul, htr, hc, inv_pow, smul_eq_mul, div_eq_inv_mul]

end FunctionFieldLFunctionRoots
end G
end PadicSections
