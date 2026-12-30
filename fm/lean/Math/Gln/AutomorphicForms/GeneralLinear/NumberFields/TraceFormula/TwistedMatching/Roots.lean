import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Steps

open Filter Topology Finset

namespace GeneralLinearForms.TwistedTrace

theorem s_root : GeneralLinearForms.NoTransfers.St_root := by
  intro A _ r ⟨u, hu⟩
  set c : ℝ := ‖(u⁻¹ : Aˣ).val‖ * r with hc
  have c0 : 0 ≤ c := by positivity
  set ε : ℝ := 1 / (6 * (c + 1)) with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have εc : c * (3 * ε) ≤ 1 / 2 := by rw [hε]; field_simp; linarith
  refine ⟨{t | ∀ i ∈ range r, ‖t ^ i - 1‖ < ε}, ?_, fun t ht t' ht' g h => ?_⟩
  · refine (eventually_all_finset _).2 fun i _ => ?_
    have : Continuous fun t : A => ‖t ^ i - 1‖ := by fun_prop
    exact this.continuousAt.eventually_lt continuousAt_const (by simpa using ε0)
  set z := t * g - g * t' with hz
  have h1 : ∑ i ∈ range r, t ^ i * z * t' ^ (r - 1 - i) = 0 := by
    have := sum_range_sub (fun i => t ^ i * g * t' ^ (r - i)) r
    simp only [Nat.sub_self, pow_zero, mul_one, one_mul, Nat.sub_zero, h, sub_self] at this
    rw [← this]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [show r - (i + 1) = r - 1 - i by omega, show r - i = (r - 1 - i) + 1 by omega, pow_succ' t', pow_succ t, hz]
    noncomm_ring
  have h2 : z = (u⁻¹ : Aˣ).val * ∑ i ∈ range r, (z - t ^ i * z * t' ^ (r - 1 - i)) := by
    rw [sum_sub_distrib, h1, sub_zero, sum_const, card_range, nsmul_eq_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  have h3 : ∀ i ∈ range r, ‖z - t ^ i * z * t' ^ (r - 1 - i)‖ ≤ 3 * ε * ‖z‖ := fun i hi => by
    have a := (ht i hi).le
    have b := (ht' (r - 1 - i) (mem_range.2 (by have := mem_range.1 hi; omega))).le
    set p := t ^ i
    set q := t' ^ (r - 1 - i)
    rw [norm_sub_rev, show p * z * q - z = (p - 1) * z * (q - 1) + (p - 1) * z + z * (q - 1) by noncomm_ring]
    have e1 : ‖(p - 1) * z‖ ≤ ε * ‖z‖ := (norm_mul_le _ _).trans (by gcongr)
    have e2 : ‖z * (q - 1)‖ ≤ ‖z‖ * ε := (norm_mul_le _ _).trans (by gcongr)
    have e3 : ‖(p - 1) * z * (q - 1)‖ ≤ ε * ‖z‖ * 1 := (norm_mul_le _ _).trans (by gcongr; exact b.trans ε1)
    have := norm_add₃_le (a := (p - 1) * z * (q - 1)) (b := (p - 1) * z) (c := z * (q - 1))
    linarith
  have h4 : ‖z‖ ≤ c * (3 * ε) * ‖z‖ := by
    conv_lhs => rw [h2]
    refine (norm_mul_le _ _).trans ?_
    have := (norm_sum_le _ _).trans (sum_le_sum h3)
    rw [sum_const, card_range, nsmul_eq_mul] at this
    calc _ ≤ ‖(u⁻¹ : Aˣ).val‖ * (r * (3 * ε * ‖z‖)) := by gcongr
      _ = _ := by rw [hc]; ring
  have : ‖z‖ ≤ 0 := by nlinarith [norm_nonneg z]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end GeneralLinearForms.TwistedTrace
