import Mathlib

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries
variable {K : Type} [Field K] (e : K)
def ulD (f : K⟦X⟧) : K⟦X⟧ := mk fun d => (d : K) * e * coeff d f
@[simp] theorem coeff_eulerOperator₂ (f : K⟦X⟧) (d : ℕ) : coeff d (ulD e f) = d * e * coeff d f := coeff_mk _ _
theorem eulerOperator_add (f g : K⟦X⟧) : ulD e (f + g) = ulD e f + ulD e g := by ext; simp [mul_add]
theorem eulerOperator_sub (f g : K⟦X⟧) : ulD e (f - g) = ulD e f - ulD e g := by ext; simp [mul_sub]
theorem eulerOperator_zero : ulD e (0 : K⟦X⟧) = 0 := by ext; simp
theorem eulerOperator_mul₂ (f g : K⟦X⟧) : ulD e (f * g) = ulD e f * g + f * ulD e g := by
  ext d
  simp only [coeff_eulerOperator₂, coeff_mul, map_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a m => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m]; push_cast; ring
theorem eulerOperator_C (c : K) : ulD e (C c) = 0 := by
  ext d; rcases d with _ | d <;> simp [coeff_C]
theorem eulerOperator_X : ulD e (X : K⟦X⟧) = C e * X := by
  ext d; simp only [coeff_eulerOperator₂, coeff_C_mul, coeff_X]; split_ifs with h <;> simp [h]
def eulerOperatorLinearMap₂ : K⟦X⟧ →ₗ[K] K⟦X⟧ := ⟨⟨ulD e, eulerOperator_add e⟩, fun c f => by ext; simp; ring⟩
theorem X_pow_dvd_eulerOperator {r : ℕ} {f : K⟦X⟧} (h : (X : K⟦X⟧) ^ r ∣ f) : (X : K⟦X⟧) ^ r ∣ ulD e f := X_pow_dvd_iff.2 fun m l => by rw [coeff_eulerOperator₂, X_pow_dvd_iff.1 h m l, mul_zero]
end ProPGrothendieck.SO.F
