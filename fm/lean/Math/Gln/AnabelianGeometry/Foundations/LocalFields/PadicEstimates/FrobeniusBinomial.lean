import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
namespace PadicSections.G.PadicBinomialBound

theorem binom_bd {l : ℕ} [Fact l.Prime] (a b : ℂ_[l]) (M : ℝ) (ha : ‖a‖ ^ l ≤ M) (hb : ‖b‖ ^ l ≤ M) :
    ‖(a + b) ^ l - a ^ l - b ^ l‖ ≤ (l : ℝ)⁻¹ * M := by
  have hp : l.Prime := Fact.out
  have hl1 : 1 ≤ l := hp.one_lt.le
  have hM : 0 ≤ M := le_trans (pow_nonneg (norm_nonneg _) _) ha
  set t := max ‖a‖ ‖b‖ with ht
  have htM : t ^ l ≤ M := by
    rcases le_total ‖a‖ ‖b‖ with h | h
    · rw [ht, max_eq_right h]; exact hb
    · rw [ht, max_eq_left h]; exact ha
  have key : (a + b) ^ l - a ^ l - b ^ l =
      ∑ m ∈ Finset.range (l - 1), a ^ (m + 1) * b ^ (l - (m + 1)) * (l.choose (m + 1) : ℂ_[l]) := by
    rw [add_pow]
    obtain ⟨k, hk⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    have hk' : l - 1 = k := by omega
    rw [hk', Finset.sum_range_succ]
    rw [show Finset.range l = Finset.range (k + 1) by rw [hk], Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, pow_zero, Nat.cast_one, mul_one, one_mul]
    ring
  rw [key]
  have hn : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
    have h0 := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
    have e : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := by
      first | rfl | simp
    rw [e, Padic.norm_p] at h0
    exact h0
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro m hm
  rw [Finset.mem_range] at hm
  obtain ⟨c, hc⟩ := hp.dvd_choose_self (k := m + 1) (by omega) (by omega)
  rw [hc, Nat.cast_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hn]
  have hcn : ‖(c : ℂ_[l])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ c
  have h1 : ‖a‖ ^ (m + 1) * ‖b‖ ^ (l - (m + 1)) ≤ t ^ l := by
    have e : l = (m + 1) + (l - (m + 1)) := by omega
    calc ‖a‖ ^ (m + 1) * ‖b‖ ^ (l - (m + 1)) ≤ t ^ (m + 1) * t ^ (l - (m + 1)) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = t ^ l := by rw [← pow_add, ← e]
  have hl0 : 0 ≤ (l : ℝ)⁻¹ := by positivity
  calc ‖a‖ ^ (m + 1) * ‖b‖ ^ (l - (m + 1)) * ((l : ℝ)⁻¹ * ‖(c : ℂ_[l])‖)
      ≤ M * ((l : ℝ)⁻¹ * 1) := by
        gcongr
        exact h1.trans htM
    _ = (l : ℝ)⁻¹ * M := by ring

end PadicSections.G.PadicBinomialBound
