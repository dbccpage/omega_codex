import Mathlib

namespace AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

theorem norm_natCast_padicAlgCl (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), ← Padic.norm_p]
  exact PadicAlgCl.norm_extends p (p : ℚ_[p])

theorem norm_pow_sub_one_eq_mul {K : Type} [NormedField K] [IsUltrametricDist K] (p : ℕ) (y : K) (h : ‖y - 1‖ < ‖(p : K)‖) :
    ‖y ^ p - 1‖ = ‖(p : K)‖ * ‖y - 1‖ := by
  have hp : ‖(p : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K p
  have hy : ‖y‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (y - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le (h.le.trans hp) le_rfl)
  have h1 : ∀ i : ℕ, ‖y ^ i - 1‖ ≤ ‖y - 1‖ := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show y ^ (i + 1) - 1 = y * (y ^ i - 1) + (y - 1) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans ih
  have h2 : ‖∑ i ∈ Finset.range p, (y ^ i - 1)‖ ≤ ‖y - 1‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => h1 i
  have h3 : ∑ i ∈ Finset.range p, y ^ i = (p : K) + ∑ i ∈ Finset.range p, (y ^ i - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [← geom_sum_mul, norm_mul, h3, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h2.trans_lt h).ne',
    max_eq_left (h2.trans h.le)]

theorem exists_lower_bound_norm_pow_prime_pow_sub_one (p : ℕ) [Fact p.Prime] (α : PadicAlgCl p) (hα : ∀ j : ℕ, α ^ p ^ j ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, c ≤ (p : ℝ) ^ j * ‖α ^ p ^ j - 1‖ := by
  classical
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hp0 : (0 : ℝ) < p := by linarith
  have norms_le_uniformBound : ∀ j : ℕ, ‖α ^ p ^ j - 1‖ ≤ (p : ℝ) ^ j * ‖α ^ p ^ j - 1‖ := fun j =>
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hp1)
  by_cases hex : ∃ j : ℕ, ‖α ^ p ^ j - 1‖ < (p : ℝ)⁻¹
  · have key : ∀ k : ℕ, (p : ℝ) ^ k * ‖α ^ p ^ (Nat.find hex + k) - 1‖ = ‖α ^ p ^ Nat.find hex - 1‖ := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : ‖α ^ p ^ (Nat.find hex + k) - 1‖ < ‖(p : PadicAlgCl p)‖ := by
          rw [norm_natCast_padicAlgCl]
          refine lt_of_le_of_lt ?_ (Nat.find_spec hex)
          rw [← ih]
          exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hp1)
        rw [← add_assoc, pow_succ p, pow_mul, norm_pow_sub_one_eq_mul p _ h1, norm_natCast_padicAlgCl, ← ih]
        field_simp
        ring
    refine ⟨‖α ^ p ^ Nat.find hex - 1‖, norm_pos_iff.2 (sub_ne_zero.2 (hα _)), fun j => ?_⟩
    rcases lt_or_ge j (Nat.find hex) with hj | hj
    · exact ((Nat.find_spec hex).le.trans (not_lt.1 (Nat.find_min hex hj))).trans (norms_le_uniformBound j)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [← key k]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1 (by omega)) (norm_nonneg _)
  · exact ⟨(p : ℝ)⁻¹, inv_pos.2 hp0, fun j => (not_lt.1 fun h => hex ⟨j, h⟩).trans (norms_le_uniformBound j)⟩

theorem exists_lower_bound_norm_prod_one_sub_pow (p : ℕ) [Fact p.Prime] (s : Multiset (PadicAlgCl p))
    (hs : ∀ j : ℕ, (s.map fun b => 1 - b ^ p ^ j).prod ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, c ≤ (p : ℝ) ^ (s.card * j) * ‖(s.map fun b => 1 - b ^ p ^ j).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, fun j => by simp⟩
  | cons b s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at hs ⊢
    obtain ⟨c, hc, h1⟩ := ih fun j => right_ne_zero_of_mul (hs j)
    obtain ⟨d, hd, h2⟩ := exists_lower_bound_norm_pow_prime_pow_sub_one p b fun j e => hs j (by rw [e, sub_self, zero_mul])
    refine ⟨c * d, mul_pos hc hd, fun j => (mul_le_mul (h1 j) (h2 j) hd.le (hc.le.trans (h1 j))).trans_eq ?_⟩
    rw [norm_mul, norm_sub_rev]
    ring

theorem le_card_of_pow_dvd_prod_one_sub_pow (p : ℕ) [Fact p.Prime] (s : Multiset (PadicAlgCl p)) (ρ : ℕ) (h : ℕ → ℕ)
    (hd : ∀ j : ℕ, p ^ (ρ * j) ∣ h j) (hp : ∀ j : ℕ, h j ≠ 0)
    (he : ∀ j : ℕ, (h j : PadicAlgCl p) = (s.map fun b => 1 - b ^ p ^ j).prod) : ρ ≤ s.card := by
  obtain ⟨c, hc, h1⟩ := exists_lower_bound_norm_prod_one_sub_pow p s fun j => by rw [← he]; exact Nat.cast_ne_zero.2 (hp j)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  by_contra hlt
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 hlt)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hc (inv_lt_one_of_one_lt₀ hp1)
  obtain ⟨u, hu⟩ := hd j
  have h2 := h1 j
  rw [← he, hu, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_natCast_padicAlgCl] at h2
  have h3 : ‖(u : PadicAlgCl p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ u
  have h4 : (p : ℝ) ^ (s.card * j) * ((p : ℝ)⁻¹ ^ ((s.card + e + 1) * j) * ‖(u : PadicAlgCl p)‖) =
      (p : ℝ)⁻¹ ^ j * ((p : ℝ)⁻¹ ^ (e * j) * ‖(u : PadicAlgCl p)‖) := by
    have h5 : (p : ℝ) ^ (s.card * j) * (p : ℝ)⁻¹ ^ (s.card * j) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hp0.ne', one_pow]
    rw [add_mul, add_mul, one_mul, pow_add, pow_add]
    linear_combination ((p : ℝ)⁻¹ ^ j * ((p : ℝ)⁻¹ ^ (e * j) * ‖(u : PadicAlgCl p)‖)) * h5
  rw [h4] at h2
  have h6 : (p : ℝ)⁻¹ ^ (e * j) ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp1.le)
  exact (hj.trans_le (h2.trans (mul_le_of_le_one_right (by positivity)
    (mul_le_one₀ h6 (norm_nonneg _) h3)))).false

end
end AbsoluteGrothendieck.ClassGroupPTorsion
