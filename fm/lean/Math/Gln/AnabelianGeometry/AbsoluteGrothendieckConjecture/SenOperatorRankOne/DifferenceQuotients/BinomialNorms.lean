import Mathlib

namespace AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients

variable {p : ℕ} [Fact p.Prime]

theorem natCast_norm_ge (k : ℕ) (hk : 1 ≤ k) : (k : ℝ)⁻¹ ≤ ‖(k : ℤ_[p])‖ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hd : p ∣ k
    · obtain ⟨m, rfl⟩ := hd
      have hp : 1 < p := (Fact.out : p.Prime).one_lt
      have hm : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at hk
        · exact h
      have hlt : m < p * m := by nlinarith
      have h1 := ih m hlt hm
      rw [show ((p * m : ℕ) : ℤ_[p]) = (p : ℤ_[p]) * (m : ℤ_[p]) by push_cast; ring, norm_mul,
        PadicInt.norm_p, Nat.cast_mul, mul_inv]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · have hc : p.Coprime k := ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hd)
      rw [PadicInt.norm_natCast_eq_one_iff.mpr hc]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hk)

theorem choose_norm_le (x k : ℕ) (hk : 1 ≤ k) :
    ‖((x.choose k : ℕ) : ℤ_[p])‖ ≤ k * ‖(x : ℤ_[p])‖ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases x with _ | n
  · simp
  · have e := Nat.add_one_mul_choose_eq n j
    have e' : ((n + 1 : ℕ) : ℤ_[p]) * ((n.choose j : ℕ) : ℤ_[p]) =
        (((n + 1).choose (j + 1) : ℕ) : ℤ_[p]) * ((j + 1 : ℕ) : ℤ_[p]) := by
      exact_mod_cast congrArg (fun t : ℕ => (t : ℤ_[p])) e
    have hn := congrArg norm e'
    rw [norm_mul, norm_mul] at hn
    have hc : ‖((n.choose j : ℕ) : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
    have hg := natCast_norm_ge (p := p) (j + 1) (by omega)
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ)⁻¹ := by positivity
    have hkpos : 0 < ‖((j + 1 : ℕ) : ℤ_[p])‖ := lt_of_lt_of_le hpos hg
    have h1 : ‖(((n + 1).choose (j + 1) : ℕ) : ℤ_[p])‖ * ‖((j + 1 : ℕ) : ℤ_[p])‖ ≤
        ‖((n + 1 : ℕ) : ℤ_[p])‖ := by
      rw [← hn]
      exact mul_le_of_le_one_right (norm_nonneg _) hc
    have h2 : ‖(((n + 1).choose (j + 1) : ℕ) : ℤ_[p])‖ ≤
        ‖((n + 1 : ℕ) : ℤ_[p])‖ / ‖((j + 1 : ℕ) : ℤ_[p])‖ := by
      rw [le_div_iff₀ hkpos]; exact h1
    refine h2.trans ?_
    rw [div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := inv_anti₀ hpos hg
    rwa [inv_inv] at this

end AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients
