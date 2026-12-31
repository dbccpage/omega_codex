import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.LogarithmicDifferentials

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
variable (p : ℕ) [hp : Fact p.Prime] [CharP C.F p]
variable (hA : ∀ f : C.F, Δ.dr f = 0 ↔ ∃ e : C.F, f = e ^ p)
variable (hB : ∀ τ : C.F, Δ.dr τ ≠ 0 → ∀ f : C.F, ∃! a : Fin p → C.F, f = ∑ i, a i ^ p * τ ^ (i : ℕ))

def CartierHom : C.F →+ C.F := AddMonoidHom.mk' (Δ.CartierOperator p) (cartier_add Δ p hA hB)

include hA hB in
theorem cartier_pow_mul_deriv (τ : C.F) (hτ : Δ.dr τ ≠ 0) (i : Fin p) :
    Δ.CartierOperator p (τ ^ (i : ℕ) * Δ.dr τ) = if (i : ℕ) = p - 1 then Δ.dr τ else 0 := by
  split_ifs with hi
  · have ht : τ ≠ 0 := by rintro rfl; exact hτ (map_zero _)
    have e : τ ^ (i : ℕ) * Δ.dr τ = τ ^ p * Δ.dl τ := by
      unfold CoordinateDerivation₂.dl
      rw [hi, show p = (p - 1) + 1 by have := hp.out.one_lt; omega, pow_succ]
      field_simp
      rw [show p - 1 + 1 - 1 = p - 1 by omega]
    rw [e, cartier_pow_mul₂ Δ p hA hB, (cartier_fixed_iff_logarithmic Δ p hA hB _).2 ⟨τ, ht, rfl⟩]
    unfold CoordinateDerivation₂.dl; field_simp
  · apply (cartier_eq_zero_iff_exact Δ p hA hB _).2
    have hc : (((i : ℕ) + 1 : ℕ) : C.F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff C.F p]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      have := i.2
      omega
    refine ⟨((((i : ℕ) + 1 : ℕ) : C.F)⁻¹) ^ p * τ ^ ((i : ℕ) + 1), ?_⟩
    rw [dr_pow_char_mul, Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul,
      inv_pow, natCast_pow_char]
    field_simp

include hA hB in
theorem cartier_sum_pow_mul_deriv (τ : C.F) (hτ : Δ.dr τ ≠ 0) (b : Fin p → C.F) :
    Δ.CartierOperator p ((∑ i, b i ^ p * τ ^ (i : ℕ)) * Δ.dr τ) = b (LastIndexPrime p) * Δ.dr τ := by
  have e1 : Δ.CartierOperator p ((∑ i, b i ^ p * τ ^ (i : ℕ)) * Δ.dr τ) =
      CartierHom Δ p hA hB (∑ i, b i ^ p * (τ ^ (i : ℕ) * Δ.dr τ)) := by
    rw [Finset.sum_mul]; simp only [mul_assoc]; rfl
  rw [e1, map_sum]
  change ∑ i, Δ.CartierOperator p (b i ^ p * (τ ^ (i : ℕ) * Δ.dr τ)) = _
  simp only [cartier_pow_mul₂ Δ p hA hB, cartier_pow_mul_deriv Δ p hA hB τ hτ]
  rw [Finset.sum_eq_single (LastIndexPrime p)]
  · rw [if_pos (show ((LastIndexPrime p : Fin p) : ℕ) = p - 1 from rfl)]
  · intro i _ hi
    rw [if_neg (show ¬ ((i : ℕ) = p - 1) from fun h => hi (Fin.ext h)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end PadicSections.G.Mv
