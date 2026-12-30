import Mathlib

namespace PadicSections
namespace G
namespace KolchinRankTwoLinear

open Matrix

variable {E : Type} [Field E]

theorem sq_eq (A : Matrix (Fin 2) (Fin 2) E) :
    A * A = Matrix.trace A • A - A.det • (1 : Matrix (Fin 2) (Fin 2) E) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

theorem anticomm (A B : Matrix (Fin 2) (Fin 2) E) (hA : Matrix.trace A = 0)
    (hB : Matrix.trace B = 0) :
    A * B + B * A = Matrix.trace (A * B) • (1 : Matrix (Fin 2) (Fin 2) E) := by
  rw [Matrix.trace_fin_two] at hA hB
  have hA' : A 1 1 = -A 0 0 := by linear_combination hA
  have hB' : B 1 1 = -B 0 0 := by linear_combination hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, hA', hB'] <;>
    ring

theorem line (N : Matrix (Fin 2) (Fin 2) E) (v w : Fin 2 → E) (hN : N ≠ 0) (hv : v ≠ 0)
    (hNv : N *ᵥ v = 0) (hNw : N *ᵥ w = 0) : ∃ c : E, w = c • v := by
  have e := fun i => congrFun hNv i
  have f := fun i => congrFun hNw i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at e f
  by_cases hD : v 0 * w 1 - v 1 * w 0 = 0
  · by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1; apply hv; funext i; fin_cases i <;> simp [h0, h1]
      refine ⟨w 1 / v 1, ?_⟩
      have hw0 : w 0 = 0 := by
        have : v 1 * w 0 = 0 := by linear_combination -hD + w 1 * h0
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h h1
        · exact h
      funext i; fin_cases i
      · simp [h0, hw0]
      · simp; field_simp
    · refine ⟨w 0 / v 0, ?_⟩
      funext i; fin_cases i
      · simp; field_simp
      · simp; field_simp; linear_combination hD
  · exfalso; apply hN
    ext i j
    have a := e i
    have b := f i
    fin_cases j
    · simp
      have : N i 0 * (v 0 * w 1 - v 1 * w 0) = 0 := by linear_combination w 1 * a - v 1 * b
      simpa [hD] using this
    · simp
      have : N i 1 * (v 0 * w 1 - v 1 * w 0) = 0 := by linear_combination -w 0 * a + v 0 * b
      simpa [hD] using this

theorem ker_ne (N : Matrix (Fin 2) (Fin 2) E) (hN : N ≠ 0) (hNN : N * N = 0) :
    ∃ v : Fin 2 → E, v ≠ 0 ∧ N *ᵥ v = 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, N i j ≠ 0 := by
    by_contra h; push Not at h; exact hN (Matrix.ext h)
  refine ⟨N *ᵥ Pi.single j 1, ?_, ?_⟩
  · intro h
    have := congrFun h i
    simp at this
    exact hij this
  · rw [Matrix.mulVec_mulVec, hNN, Matrix.zero_mulVec]

end KolchinRankTwoLinear
end G
end PadicSections
