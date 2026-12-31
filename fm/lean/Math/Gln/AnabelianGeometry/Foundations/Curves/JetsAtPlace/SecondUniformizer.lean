import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetsAtPlace.PolynomialsInUniformizer

namespace PadicSections
namespace G

section
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {τ : F}

theorem valuation_pBasis_coeff_le_one (hτ1 : v τ < 1) (hτ : ∀ a : F, v a < 1 → v a ≤ v τ)
    (p s : ℕ) (hsp : s < p) (b : F) (hb : v (b ^ p * τ ^ s) ≤ v τ) :
    v b ≤ 1 := by
  by_contra hb1
  rw [not_le] at hb1
  have h1 : 1 ≤ (v b * v τ) ^ p := one_le_pow₀ (one_le_valuation_mul_uniformizer v hτ hb1)
  have h2 : (v b * v τ) ^ p ≤ v τ ^ (p - s + 1) := by
    have : (v b * v τ) ^ p = v (b ^ p * τ ^ s) * v τ ^ (p - s) := by
      rw [map_mul, map_pow, map_pow, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hsp.le]
    rw [this, pow_succ, mul_comm (v τ ^ (p - s))]
    gcongr
  exact absurd (h1.trans h2) (not_le.2 (pow_lt_one₀ zero_le hτ1 (by omega)))

theorem pBasis_coords_uniformizer_regular_and_unit (hτ1 : v τ < 1) (hτ0 : τ ≠ 0) (hτ : ∀ a : F, v a < 1 → v a ≤ v τ)
    (p : ℕ) (hp : 1 < p) (b : Fin p → F)
    (hπ : v (∑ s, b s ^ p * τ ^ (s : ℕ)) = v τ) :
    (∀ s : Fin p, (s : ℕ) ≠ 0 → v (b s) ≤ 1) ∧ v (b ⟨1, hp⟩) = 1 := by
  have ht := valuation_pBasis_term_le_uniformizer v hτ1 hτ0 hτ p (by omega) b hπ
  have hreg : ∀ s : Fin p, (s : ℕ) ≠ 0 → v (b s) ≤ 1 := fun s hs =>
    valuation_pBasis_coeff_le_one v hτ1 hτ p s s.2 (b s) (ht s)
  refine ⟨hreg, le_antisymm (hreg _ (by simp)) ?_⟩
  by_contra h1
  rw [not_le] at h1
  have hp0 := valuation_uniformizer_pos₂ v hτ0
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin p)), v (b i ^ p * τ ^ (i : ℕ)) < v τ := by
    intro i _
    rw [map_mul, map_pow, map_pow]
    by_cases hi0 : (i : ℕ) = 0
    · rw [hi0, pow_zero, mul_one]
      have h0 := ht i
      rw [map_mul, map_pow, map_pow, hi0, pow_zero, mul_one] at h0
      have hb0 : v (b i) < 1 := by
        by_contra hc; rw [not_lt] at hc
        exact absurd ((one_le_pow₀ hc).trans h0) (not_le.2 hτ1)
      exact (valuation_pow_le_uniformizer_pow v hτ hb0 p).trans_lt (by
        simpa using pow_lt_pow_right_of_lt_one₀ hp0 hτ1 hp)
    by_cases hi1 : (i : ℕ) = 1
    · have : i = ⟨1, hp⟩ := Fin.ext hi1
      rw [this, pow_one]
      calc v (b ⟨1, hp⟩) ^ p * v τ ≤ v τ ^ p * v τ := by gcongr; exact hτ _ h1
        _ < 1 * v τ := by gcongr; exact pow_lt_one₀ zero_le hτ1 (by omega)
        _ = v τ := one_mul _
    · calc v (b i) ^ p * v τ ^ (i : ℕ) ≤ 1 * v τ ^ (i : ℕ) := by
            gcongr; exact pow_le_one₀ zero_le (hreg i hi0)
        _ = v τ ^ (i : ℕ) := one_mul _
        _ < v τ ^ 1 := pow_lt_pow_right_of_lt_one₀ hp0 hτ1 (by omega)
        _ = v τ := pow_one _
  exact absurd hπ (Valuation.map_sum_lt v hp0.ne' hall).ne

theorem valuation_derivative_uniformizer_eq_one (hτ1 : v τ < 1) (hτ0 : τ ≠ 0)
    (p : ℕ) (hp : 1 < p) (b : Fin p → F) (hreg : ∀ s : Fin p, (s : ℕ) ≠ 0 → v (b s) ≤ 1)
    (h1 : v (b ⟨1, hp⟩) = 1) :
    v (∑ s : Fin p, ((s : ℕ) : F) * b s ^ p * τ ^ ((s : ℕ) - 1)) = 1 := by
  classical
  have hp0 := valuation_uniformizer_pos₂ v hτ0
  have e1 : v (((⟨1, hp⟩ : Fin p) : ℕ) * b ⟨1, hp⟩ ^ p * τ ^ (((⟨1, hp⟩ : Fin p) : ℕ) - 1)) = 1 := by
    simp [h1]
  rw [Valuation.map_sum_eq_of_lt v (Finset.mem_univ (⟨1, hp⟩ : Fin p)), e1]
  intro i hi
  rw [e1]
  have hi' : i ≠ ⟨1, hp⟩ := by simpa using (Finset.mem_sdiff.1 hi).2
  by_cases hi0 : (i : ℕ) = 0
  · simp [hi0]
  have hi2 : 2 ≤ (i : ℕ) := by
    have : (i : ℕ) ≠ 1 := fun h => hi' (Fin.ext h)
    omega
  rw [map_mul, map_mul, map_pow, map_pow]
  calc v ((i : ℕ) : F) * v (b i) ^ p * v τ ^ ((i : ℕ) - 1) ≤ 1 * 1 * v τ ^ ((i : ℕ) - 1) := by
        gcongr
        · exact valuation_natCast_le_one₃ v _
        · exact pow_le_one₀ zero_le (hreg i hi0)
    _ = v τ ^ ((i : ℕ) - 1) := by rw [one_mul, one_mul]
    _ < 1 := pow_lt_one₀ zero_le hτ1 (by omega)

end

end G
end PadicSections
