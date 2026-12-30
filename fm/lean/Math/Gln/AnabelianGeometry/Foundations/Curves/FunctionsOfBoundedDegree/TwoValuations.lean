import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PolynomialValuationBound

open Polynomial

variable {k F Γ : Type} [Field k] [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ]

theorem const_le (v : Valuation F Γ) (hc : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) (c : k) :
    v (algebraMap k F c) ≤ 1 := by
  by_cases h : c = 0
  · simp [h]
  · rw [hc c h]

theorem bound (v : Valuation F Γ) (hc : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) {h : F}
    (hv : 1 ≤ v h) (q : k[X]) (m : ℕ) (hq : q.natDegree ≤ m) : v (aeval h q) ≤ v h ^ m := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  calc v (algebraMap k F (q.coeff i)) * v h ^ i ≤ 1 * v h ^ m :=
        mul_le_mul' (const_le v hc _) (pow_le_pow_right₀ hv hi')
    _ = v h ^ m := one_mul _

theorem valuation_eval_poly (v : Valuation F Γ) (hc : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) {h : F}
    (hv : 1 < v h) (p : k[X]) (hp : p ≠ 0) : v (aeval h p) = v h ^ p.natDegree := by
  have e := p.eraseLead_add_monomial_natDegree_leadingCoeff
  have hlead : v (aeval h (monomial p.natDegree p.leadingCoeff)) = v h ^ p.natDegree := by
    rw [aeval_monomial, map_mul, map_pow, hc _ (leadingCoeff_ne_zero.2 hp), one_mul]
  by_cases h0 : p.eraseLead = 0
  · rw [h0, zero_add] at e
    have e2 : aeval h p = aeval h (monomial p.natDegree p.leadingCoeff) := by rw [e]
    rw [e2, hlead]
  · have hd := eraseLead_natDegree_lt_or_eraseLead_eq_zero p
    rcases hd with hd | hd
    · have hb := bound v hc hv.le p.eraseLead (p.natDegree - 1) (by omega)
      have hpos : 0 < p.natDegree := by omega
      have hlt : v h ^ (p.natDegree - 1) < v h ^ p.natDegree :=
        pow_lt_pow_right₀ hv (by omega)
      have e2 : aeval h p = aeval h p.eraseLead + aeval h (monomial p.natDegree p.leadingCoeff) := by
        rw [← map_add, e]
      rw [e2, Valuation.map_add_eq_of_lt_right _ (hb.trans_lt (hlead ▸ hlt)), hlead]
    · exact absurd hd h0


theorem inj_core {ΓA ΓB : Type} [LinearOrderedCommGroupWithZero ΓA] [LinearOrderedCommGroupWithZero ΓB]
    (vA : Valuation F ΓA) (vB : Valuation F ΓB)
    (hcA : ∀ c : k, c ≠ 0 → vA (algebraMap k F c) = 1) (hcB : ∀ c : k, c ≠ 0 → vB (algebraMap k F c) = 1)
    {h w : F} (hA : 1 < vA h) (hB : 1 < vB h) (hwB : vB w = 1) (hwA : 1 < vA w) (p q : k[X])
    (hz : aeval h p + aeval h q * w = 0) : p = 0 ∧ q = 0 := by
  have hA0 : vA h ≠ 0 := (zero_lt_one.trans hA).ne'
  have hB0 : vB h ≠ 0 := (zero_lt_one.trans hB).ne'
  by_cases hq : q = 0
  · subst hq
    simp only [map_zero, zero_mul, add_zero] at hz
    refine ⟨?_, rfl⟩
    by_contra hp
    have := valuation_eval_poly vA hcA hA p hp
    rw [hz, map_zero] at this
    exact pow_ne_zero _ hA0 this.symm
  · exfalso
    have e : aeval h p = -(aeval h q * w) := eq_neg_of_add_eq_zero_left hz
    have hqB := valuation_eval_poly vB hcB hB q hq
    have hqA := valuation_eval_poly vA hcA hA q hq
    by_cases hp : p = 0
    · subst hp
      simp only [map_zero, zero_add] at hz
      have := congrArg vB hz
      rw [map_mul, hqB, hwB, mul_one, map_zero] at this
      exact pow_ne_zero _ hB0 this
    · have hpB := valuation_eval_poly vB hcB hB p hp
      have hpA := valuation_eval_poly vA hcA hA p hp
      have eB := congrArg vB e
      rw [Valuation.map_neg, map_mul, hqB, hwB, mul_one, hpB] at eB
      have hd : p.natDegree = q.natDegree := (pow_right_strictMono₀ hB).injective eB
      have eA := congrArg vA e
      rw [Valuation.map_neg, map_mul, hqA, hpA, hd] at eA
      have : vA w = 1 := by
        have h1 : vA h ^ q.natDegree * 1 = vA h ^ q.natDegree * vA w := by rw [mul_one]; exact eA
        exact (mul_left_cancel₀ (pow_ne_zero _ hA0) h1).symm
      exact (ne_of_gt hwA) this

end PolynomialValuationBound
end G
end PadicSections
