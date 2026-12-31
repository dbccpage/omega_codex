import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyEulerProduct.LocalFactors
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation

theorem log_pair {y : ℂ} (hy : ‖y‖ < 1) :
    HasSum (fun m : ℕ => y ^ m / m) (-Complex.log (1 - y)) ∧ Complex.exp (-Complex.log (1 - y)) = (1 - y)⁻¹ := by
  refine ⟨Complex.hasSum_taylorSeries_neg_log hy, ?_⟩
  have h0 : (1 - y) ≠ 0 := by
    intro h
    have : y = 1 := by linear_combination -h
    rw [this, norm_one] at hy; exact lt_irrefl _ hy
  rw [Complex.exp_neg, Complex.exp_log h0]

theorem log_row (α : ℂ) (R : Multiset ℂ) (z : ℂ) (h : ∀ β ∈ R, ‖α * β * z‖ < 1) :
    ∃ L : ℂ, HasSum (fun m : ℕ => α ^ m * psm R m * z ^ m / m) L ∧ Complex.exp L = (oneSubMulProd R (z * α))⁻¹ := by
  induction R using Multiset.induction_on with
  | empty => exact ⟨0, by simp [psm], by simp [oneSubMulProd]⟩
  | cons β R ih =>
    obtain ⟨L, hL, hE⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    obtain ⟨h1, h2⟩ := log_pair (h β (Multiset.mem_cons_self β R))
    refine ⟨-Complex.log (1 - α * β * z) + L, ?_, ?_⟩
    · have := h1.add hL
      convert this using 1
      funext m
      simp only [psm, Multiset.map_cons, Multiset.sum_cons]
      rw [mul_pow, mul_pow]
      ring
    · rw [Complex.exp_add, h2, hE]
      simp only [oneSubMulProd, Multiset.map_cons, Multiset.prod_cons, mul_inv]
      congr 1
      congr 1
      ring

theorem log_euler (t R : Multiset ℂ) (z : ℂ) (h : ∀ α ∈ t, ∀ β ∈ R, ‖α * β * z‖ < 1) :
    ∃ L : ℂ, HasSum (fun m : ℕ => psm t m * psm R m * z ^ m / m) L ∧
      Complex.exp L = ((t.map fun α => oneSubMulProd R (z * α)).prod)⁻¹ := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨0, by simp [psm], by simp⟩
  | cons α t ih =>
    obtain ⟨L, hL, hE⟩ := ih fun a ha => h a (Multiset.mem_cons_of_mem ha)
    obtain ⟨L1, h1, h2⟩ := log_row α R z (h α (Multiset.mem_cons_self α t))
    refine ⟨L1 + L, ?_, ?_⟩
    · have := h1.add hL
      convert this using 1
      funext m
      simp only [psm, Multiset.map_cons, Multiset.sum_cons]
      ring
    · rw [Complex.exp_add, h2, hE, Multiset.map_cons, Multiset.prod_cons, mul_inv]

end ArtinGaloisProofs.TensorFunctionalEquation
