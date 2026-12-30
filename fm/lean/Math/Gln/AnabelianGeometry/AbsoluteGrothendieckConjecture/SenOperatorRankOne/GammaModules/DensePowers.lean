import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.PowerNorm

namespace AbsoluteGrothendieck.SenOperatorRankOne.A

open AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients

variable {p : ℕ} [Fact p.Prime]

theorem padicInt_exists_eq_mul_of_norm_le₂ (c s : ℤ_[p]) (hs : s ≠ 0) (h : ‖c‖ ≤ ‖s‖) : ∃ q : ℤ_[p], c = s * q := by
  have hs' : (s : ℚ_[p]) ≠ 0 := by rwa [Ne, PadicInt.coe_eq_zero]
  have hq : ‖(c : ℚ_[p]) / (s : ℚ_[p])‖ ≤ 1 := by
    rw [norm_div, ← PadicInt.norm_def, ← PadicInt.norm_def]
    exact div_le_one_of_le₀ h (norm_nonneg _)
  refine ⟨⟨(c : ℚ_[p]) / (s : ℚ_[p]), hq⟩, ?_⟩
  apply Subtype.ext
  show (c : ℚ_[p]) = (s : ℚ_[p]) * ((c : ℚ_[p]) / (s : ℚ_[p]))
  field_simp

theorem dense_step (hp3 : 3 ≤ p) (a b : ℤ_[p]) (ha : ‖a - 1‖ ≤ (p : ℝ)⁻¹) (x L : ℕ)
    (hx : ‖b - a ^ x‖ ≤ ‖a - 1‖ * ((p : ℝ) ^ L)⁻¹) :
    ∃ x' : ℕ, ‖b - a ^ x'‖ ≤ ‖a - 1‖ * ((p : ℝ) ^ (L + 1))⁻¹ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set s := a ^ p ^ L with hs
  have hsn : ‖s - 1‖ = ‖a - 1‖ * ((p : ℝ) ^ L)⁻¹ := by
    rw [hs, norm_pow_prime_pow_sub_one hp3 a ha L, PadicInt.norm_p_pow, mul_comm, zpow_neg, zpow_natCast]
  by_cases hs1 : s - 1 = 0
  · refine ⟨x, ?_⟩
    rw [hs1, norm_zero] at hsn
    have h0 : ‖a - 1‖ = 0 := by
      rcases mul_eq_zero.mp hsn.symm with h | h
      · exact h
      · exact absurd h (inv_ne_zero (pow_ne_zero _ hp0.ne'))
    rw [h0, zero_mul] at hx ⊢
    exact hx
  have hδ : ‖s - 1‖ ≤ (p : ℝ)⁻¹ := by
    rw [hsn]
    exact (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le))).trans ha
  have hanorm : ‖a‖ = 1 := by
    have : a = 1 + (a - 1) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm] <;> rw [norm_one]
    · exact max_eq_left (ha.trans (inv_le_one_of_one_le₀ hp1.le))
    · exact (lt_of_le_of_lt ha (inv_lt_one_of_one_lt₀ hp1)).ne'
  have hu : IsUnit (a ^ x) := PadicInt.isUnit_iff.mpr (by rw [norm_pow, hanorm, one_pow])
  obtain ⟨u, hu⟩ := hu
  set c1 := (↑u⁻¹ : ℤ_[p]) * (b - a ^ x) with hc1
  have hc1n : ‖c1‖ = ‖b - a ^ x‖ := by
    rw [hc1, norm_mul, PadicInt.isUnit_iff.mp (Units.isUnit u⁻¹), one_mul]
  obtain ⟨q, hq⟩ := padicInt_exists_eq_mul_of_norm_le₂ c1 (s - 1) hs1 (by rw [hc1n, hsn]; exact hx)
  obtain ⟨y, _, hy⟩ := PadicInt.exists_mem_range q
  have hqy : ‖q - (y : ℤ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    rw [PadicInt.maximalIdeal_eq_span_p] at hy
    have := (PadicInt.norm_le_pow_iff_mem_span_pow (q - (y : ℤ_[p])) 1).mpr (by simpa using hy)
    simpa using this
  refine ⟨x + p ^ L * y, ?_⟩
  have hE := binom_two (s - 1) y
  rw [add_sub_cancel] at hE
  have key : b - a ^ (x + p ^ L * y) =
      (u : ℤ_[p]) * ((s - 1) * (q - y) - (s ^ y - 1 - y * (s - 1))) := by
    have hb : b = (u : ℤ_[p]) * (1 + c1) := by
      rw [hc1, mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul, hu]; ring
    rw [pow_add, pow_mul, ← hs, ← hu, hb, hq]
    ring
  rw [key, norm_mul, PadicInt.isUnit_iff.mp (Units.isUnit u), one_mul]
  have hfin : ‖s - 1‖ * (p : ℝ)⁻¹ = ‖a - 1‖ * ((p : ℝ) ^ (L + 1))⁻¹ := by
    rw [hsn, pow_succ, mul_inv, mul_assoc]
  rw [← hfin]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hqy (norm_nonneg _)
  · rw [norm_neg]
    refine hE.trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left hδ (norm_nonneg _)

theorem natPowersApproximate_holds : natPowersApproximate := by
  intro p _ hp3 a b ha hb L
  induction L with
  | zero => exact ⟨0, by simpa using hb⟩
  | succ L ih =>
    obtain ⟨x, hx⟩ := ih
    exact dense_step hp3 a b ha x L hx

end AbsoluteGrothendieck.SenOperatorRankOne.A
