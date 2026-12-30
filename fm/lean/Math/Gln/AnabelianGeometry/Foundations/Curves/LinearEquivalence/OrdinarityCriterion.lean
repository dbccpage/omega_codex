import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Statements
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Rounding
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.RiemannRochSpaces

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem normalForm_rounded_deg_eq_zero {l : ℕ} (N : DisjointReducedDivisorNormalForm l k F) (D : HDiv k F) (hD : D.deg = 0) (j : ℕ) :
    (N.M D j).deg = 0 := by
  simp only [DisjointReducedDivisorNormalForm.M, divisor_deg_add₂, divisor_deg_zsmul₂, divisor_deg_sum, N.deg0, hD, mul_zero,
    Finset.sum_const_zero, add_zero]

theorem normalForm_sum_deg_eq_zero {l : ℕ} (N : DisjointReducedDivisorNormalForm l k F) : N.sum.deg = 0 := by
  simp only [DisjointReducedDivisorNormalForm.sum, divisor_deg_sum, divisor_deg_zsmul₂, N.deg0, mul_zero, Finset.sum_const_zero]

end

theorem ordinarityCriterion_holds : OrdinarityCriterion := by
  intro l hl hl2 k F _ _ _ _ _ BB hc N D hX
  have hodd : Odd l := hl.odd_of_ne_two hl2
  have hl0 : 0 < l := hl.pos
  have hXp : N.sum + (l : ℤ) • D ∈ Prin k F := hX
  have hnf := divisorCoefficientRounding_normalForm l hodd N D
  have hD : D.deg = 0 := by
    have hdX := deg_eq_zero_of_mem_prin hc hXp
    rw [divisor_deg_add₂, normalForm_sum_deg_eq_zero, divisor_deg_zsmul₂, zero_add] at hdX
    rcases mul_eq_zero.1 hdX with h | h
    · omega
    · exact h
  constructor
  · intro hO j hj1 hj2 hW
    apply hW
    have hnd : ¬ (l : ℤ) ∣ (j : ℤ) := by
      intro hd
      have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 hd)
      omega
    have := hO j hnd
    rwa [hnf j] at this
  · intro hM j hj
    have hmod := Int.emod_add_mul_ediv j l
    have hr0 := Int.emod_nonneg j (by omega : (l : ℤ) ≠ 0)
    have hr1 := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < l)
    have hrne : j % l ≠ 0 := fun h => hj (Int.dvd_of_emod_eq_zero h)
    obtain ⟨m, hm⟩ := hodd
    have hlz : (l : ℤ) = 2 * m + 1 := by exact_mod_cast hm
    generalize j % (l : ℤ) = r at hmod hr0 hr1 hrne
    generalize j / (l : ℤ) = q at hmod
    subst hmod
    rw [divisorCoefficientRounding_add_mul l hl0, ← add_assoc, LSp_add_eq_bot_iff_of_mem_prin (zsmul_mem hXp q)]
    rcases lt_or_gt_of_ne (show 2 * r ≠ l by omega) with h2 | h2
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
      rw [hnf n]
      exact not_not.1 (hM n (by omega) (by omega))
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (l : ℤ) - r by omega)
      rw [show r = -(n : ℤ) + l * 1 by omega, divisorCoefficientRounding_add_mul l hl0, ← add_assoc,
        LSp_add_eq_bot_iff_of_mem_prin (zsmul_mem hXp 1), rounded_divisor_neg l (⟨m, hm⟩ : Odd l), hnf n, ← sub_eq_add_neg,
        ← riemannRochSpace_add_eq_bot_iff_sub hc (normalForm_rounded_deg_eq_zero N D hD n)]
      exact not_not.1 (hM n (by omega) (by omega))

end G
end PadicSections
