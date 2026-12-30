import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetsAtPlace.PolynomialsInUniformizer

namespace PadicSections
namespace G

section
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {τ : F}
open Polynomial

theorem coeff_eq_zero_of_valuation_le_uniformizer_pow {k : Type*} [Field k] [Algebra k F] (hτ1 : v τ < 1) (hτ0 : τ ≠ 0)
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) (p : ℕ) (hp : 1 < p) [CharP k p]
    (c : k) (a : Fin p → k)
    (h : v (∑ s : Fin p, algebraMap k F ((s : ℕ) * a s ^ p) * (τ + algebraMap k F c) ^ ((s : ℕ) - 1))
      ≤ v τ ^ p) : ∀ s : Fin p, (s : ℕ) ≠ 0 → a s = 0 := by
  classical
  set Q : k[X] := ∑ s : Fin p, C (((s : ℕ) : k) * a s ^ p) * X ^ ((s : ℕ) - 1) with hQ
  have haev : aeval τ (Q.comp (X + C c)) = ∑ s : Fin p,
      algebraMap k F ((s : ℕ) * a s ^ p) * (τ + algebraMap k F c) ^ ((s : ℕ) - 1) := by
    rw [aeval_comp]
    simp [hQ]
  have hdeg : Q.natDegree ≤ p - 2 := by
    refine natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := s.2; omega)
  by_cases hR : Q.comp (X + C c) = 0
  · have hQ0 : Q = 0 := by
      rcases comp_eq_zero_iff.1 hR with h0 | ⟨-, h1⟩
      · exact h0
      · have := congrArg natDegree h1
        rw [natDegree_X_add_C, natDegree_C] at this
        exact absurd this one_ne_zero
    intro s hs
    have hco : Q.coeff ((s : ℕ) - 1) = ((s : ℕ) : k) * a s ^ p := by
      rw [hQ, finsetSum_coeff, Finset.sum_eq_single s]
      · rw [coeff_C_mul_X_pow, if_pos rfl]
      · intro i _ hi
        rw [coeff_C_mul_X_pow]
        split_ifs with he
        · have hi0 : (i : ℕ) = 0 := by
            have : (i : ℕ) ≠ (s : ℕ) := fun h' => hi (Fin.ext h')
            omega
          rw [hi0, Nat.cast_zero, zero_mul]
        · rfl
      · intro hs'; exact absurd (Finset.mem_univ s) hs'
    rw [hQ0, coeff_zero] at hco
    have hs0 : ((s : ℕ) : k) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff k p]
      exact fun hd => hs (Nat.eq_zero_of_dvd_of_lt hd s.2)
    have := (mul_eq_zero.1 hco.symm).resolve_left hs0
    exact pow_eq_zero_iff (by omega) |>.1 this
  · exfalso
    rw [← haev, valuation_aeval_eq_pow_natTrailingDegree v hτ1 hτ0 hk _ hR] at h
    have hm : (Q.comp (X + C c)).natTrailingDegree < p := by
      have := natTrailingDegree_le_natDegree (Q.comp (X + C c))
      rw [natDegree_comp, natDegree_X_add_C, mul_one] at this
      omega
    exact absurd h (not_le.2 (pow_lt_pow_right_of_lt_one₀ (valuation_uniformizer_pos₂ v hτ0) hτ1 hm))

end

end G
end PadicSections
