import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.ChebyshevRecurrence

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem cayleyHamilton_fin_two {E : Type} [Field E] (A : Matrix (Fin 2) (Fin 2) E) :
    A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) E) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

theorem trace_pow_add_two {E : Type} [Field E] (A : Matrix (Fin 2) (Fin 2) E) (n : ℕ) :
    (A ^ (n + 2)).trace = A.trace * (A ^ (n + 1)).trace - A.det * (A ^ n).trace := by
  rw [pow_add, pow_two, cayleyHamilton_fin_two, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, ← pow_succ, smul_eq_mul, smul_eq_mul]

theorem y0rec {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ) (hs : ∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E)))
    (g : HE.GK C) (n : ℕ) :
    y0 j W s (g ^ (n + 2)) = y0 j W s g * y0 j W s (g ^ (n + 1)) - y0 j W s (g ^ n) := by
  simp only [y0, map_pow, Units.val_pow_eq_pow_val]
  rw [trace_pow_add_two, map_sub, map_mul, map_mul, ← hs g]
  have hs0 : (s g : EllAdicAlgClosure l) ≠ 0 := (s g).ne_zero
  field_simp
  ring

theorem y0near {l : ℕ} [Fact l.Prime] (p : ℕ) {C E : Type} [Field C] [Field E]
    [Algebra ℚ_[l] E] [TopologicalSpace E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E) (s : HE.GK C →* (EllAdicAlgClosure l)ˣ)
    (hC : GaloisRepHypotheses p j W s) (g : HE.GK C) : ‖y0 j W s g - 2‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := by
  obtain ⟨⟨-, hW⟩, -, -, -, hs1⟩ := hC
  have hl1 := PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l
  have hL : ‖(l : EllAdicAlgClosure l)‖ ^ 3 ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 :=
    pow_le_pow_of_le_one (norm_nonneg _) hl1.le (by norm_num)
  have hsn : ‖(s g : EllAdicAlgClosure l)‖ = 1 :=
    padicAlgCl_norm_eq_one_of_norm_sub_one_lt₂ l ((hs1 g).trans_lt (pow_lt_one₀ (norm_nonneg _) hl1 two_ne_zero))
  have h00 := norm_algHom_le_pow_of_inPowMulIntegralClosure j (hW g 0 0)
  have h11 := norm_algHom_le_pow_of_inPowMulIntegralClosure j (hW g 1 1)
  simp only [Matrix.one_apply_eq] at h00 h11
  have htr : j (Matrix.trace (W g : Matrix (Fin 2) (Fin 2) E)) - 2 =
      j ((W g : Matrix (Fin 2) (Fin 2) E) 0 0 - 1) + j ((W g : Matrix (Fin 2) (Fin 2) E) 1 1 - 1) := by
    rw [Matrix.trace_fin_two, map_sub, map_sub, map_add, map_one]; ring
  have hs0 : (s g : EllAdicAlgClosure l) ≠ 0 := (s g).ne_zero
  have heq : y0 j W s g - 2 = ((j (Matrix.trace (W g : Matrix (Fin 2) (Fin 2) E)) - 2) -
      2 * ((s g : EllAdicAlgClosure l) - 1)) / (s g : EllAdicAlgClosure l) := by
    simp only [y0]; field_simp; ring
  rw [heq, norm_div, hsn, div_one, htr]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h00.trans hL) (h11.trans hL))
  · rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (by exact_mod_cast IsUltrametricDist.norm_natCast_le_one (EllAdicAlgClosure l) 2)).trans (hs1 g)

end FunctionFieldLFunctionRoots
end G
end PadicSections
