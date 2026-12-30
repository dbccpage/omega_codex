import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.ValuationOfSum
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.TopCoefficient

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
variable (p : ℕ) [hp : Fact p.Prime]
variable {V : C.CurvePlace₂} {τ : C.F} (hτ : B.IsUnif V τ)
  (hdisc : ∀ f : C.F, f ≠ 0 → ∃ m : ℤ, V.1.valuation f = V.1.valuation τ ^ m)

include hτ in
theorem valuation_unif_pos : 0 < V.1.valuation τ := zero_lt_iff.2 (B.Voc_unif_ne_zero V hτ)

include hτ in
theorem valuation_pow_mul_unif_pow (b : C.F) (m : ℤ) (hb : V.1.valuation b = V.1.valuation τ ^ m) (i : ℕ) :
    V.1.valuation (b ^ p * τ ^ i) = V.1.valuation τ ^ (m * p + i) := by
  have h0 : V.1.valuation τ ≠ 0 := (valuation_unif_pos hτ).ne'
  rw [map_mul, map_pow, map_pow, hb, zpow_add₀ h0, zpow_mul, zpow_natCast, zpow_natCast]

include hτ hdisc in
theorem valuation_last_coeff_le (b : Fin p → C.F) (d e : ℤ) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hv : V.1.valuation (∑ i, b i ^ p * τ ^ (i : ℕ)) ≤ V.1.valuation τ ^ (-(p * d + e))) :
    V.1.valuation (b (LastIndexPrime p)) ≤ V.1.valuation τ ^ (-(d + e)) := by
  have g0 := valuation_unif_pos hτ
  have g1 := hτ.1
  have hinj := (zpow_right_strictAnti₀ g0 g1).injective
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin p)), ∀ j ∈ (Finset.univ : Finset (Fin p)), i ≠ j →
      b i ^ p * τ ^ (i : ℕ) ≠ 0 → b j ^ p * τ ^ (j : ℕ) ≠ 0 →
      V.1.valuation (b i ^ p * τ ^ (i : ℕ)) ≠ V.1.valuation (b j ^ p * τ ^ (j : ℕ)) := by
    intro i _ j _ hij hi hj
    have hbi : b i ≠ 0 := fun h => hi (by rw [h, zero_pow hp.out.ne_zero, zero_mul])
    have hbj : b j ≠ 0 := fun h => hj (by rw [h, zero_pow hp.out.ne_zero, zero_mul])
    obtain ⟨mi, hmi⟩ := hdisc _ hbi
    obtain ⟨mj, hmj⟩ := hdisc _ hbj
    rw [valuation_pow_mul_unif_pow p hτ _ mi hmi, valuation_pow_mul_unif_pow p hτ _ mj hmj]
    intro heq
    have h2 := hinj heq
    have hi' : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
    have hj' : ((j : ℕ) : ℤ) < p := by exact_mod_cast j.2
    have hi0 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
    have hj0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := by positivity
    have hp0 : (0 : ℤ) ≤ p := by positivity
    rcases lt_trichotomy mi mj with h | h | h
    · nlinarith [mul_le_mul_of_nonneg_right (show mi + 1 ≤ mj by omega) hp0]
    · subst h
      exact hij (Fin.ext (by exact_mod_cast (by linarith : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ))))
    · nlinarith [mul_le_mul_of_nonneg_right (show mj + 1 ≤ mi by omega) hp0]
  have hM := (valuation_sum_eq_max_of_distinct V (fun i => b i ^ p * τ ^ (i : ℕ)) Finset.univ hd).1
    (LastIndexPrime p) (Finset.mem_univ _)
  by_cases hb : b (LastIndexPrime p) = 0
  · rw [hb, map_zero]; exact zero_le
  obtain ⟨m, hm⟩ := hdisc _ hb
  rw [valuation_pow_mul_unif_pow p hτ _ m hm] at hM
  have h4 := hM.trans hv
  rw [zpow_le_zpow_iff_right_of_lt_one₀ g0 g1] at h4
  rw [hm, zpow_le_zpow_iff_right_of_lt_one₀ g0 g1]
  have hl : (((LastIndexPrime p : Fin p) : ℕ) : ℤ) = (p : ℤ) - 1 := by
    have := hp.out.one_lt
    change ((p - 1 : ℕ) : ℤ) = _
    push_cast [Nat.cast_sub this.le]; ring
  rw [hl] at h4
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  by_contra hc
  push Not at hc
  nlinarith [mul_le_mul_of_nonneg_right (show m + d + e + 1 ≤ 0 by omega) (show (0 : ℤ) ≤ p by positivity)]

end PadicSections.G.Mv
