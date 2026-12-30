import Mathlib

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.FrobeniusDensity₂
noncomputable section
variable {l : ℕ} [Fact l.Prime]

theorem dn_pow (x : ℤ_[l]) (i : ℕ) : ∃ r : ℤ_[l], (1 + x) ^ i = 1 + i * x + x ^ 2 * r := by
  obtain ⟨r, hr⟩ := sq_dvd_add_pow_sub_sub x 1 i
  exact ⟨r, by simp only [one_pow, one_mul] at hr; linear_combination hr⟩

theorem dn_unit {c : ℤ_[l]} (hc : IsUnit c) (s : ℤ_[l]) : IsUnit (c + l * s) := by
  rw [PadicInt.isUnit_iff] at hc ⊢
  have h : ‖(l : ℤ_[l]) * s‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).2 (dvd_mul_right _ _)
  rw [PadicInt.norm_add_eq_max_of_ne (by rw [hc]; exact h.ne'), hc, max_eq_left h.le]

theorem dn_step {b : ℕ} {c : ℤ_[l]} (hc : IsUnit c) (j : ℕ) :
    ∃ c' : ℤ_[l], IsUnit c' ∧ (1 + (l : ℤ_[l]) ^ (b + 2) * c) ^ l ^ j = 1 + (l : ℤ_[l]) ^ (b + 2 + j) * c' := by
  induction j with
  | zero => exact ⟨c, hc, by simp⟩
  | succ n ih =>
    obtain ⟨c', h1, h2⟩ := ih
    obtain ⟨r, hr⟩ := dn_pow ((l : ℤ_[l]) ^ (b + 2 + n) * c') l
    refine ⟨c' + l * ((l : ℤ_[l]) ^ (b + n) * c' ^ 2 * r), dn_unit h1 _, ?_⟩
    rw [pow_succ l n, pow_mul, h2, hr]; ring

theorem dn_app {b : ℕ} {c h : ℤ_[l]} (hc : IsUnit c) (hh : (l : ℤ_[l]) ^ (b + 2) ∣ h - 1) (j : ℕ) :
    ∃ n : ℕ, (l : ℤ_[l]) ^ (b + 2 + j) ∣ h - (1 + (l : ℤ_[l]) ^ (b + 2) * c) ^ n := by
  induction j with
  | zero => exact ⟨0, by simpa using hh⟩
  | succ j ih =>
    obtain ⟨n, s, hs⟩ := ih
    obtain ⟨c', h1, h2⟩ := dn_step (b := b) hc j
    have hu : IsUnit (1 + (l : ℤ_[l]) ^ (b + 2) * c) := by
      have := dn_unit (l := l) isUnit_one ((l : ℤ_[l]) ^ (b + 1) * c)
      rwa [← mul_assoc, ← pow_succ'] at this
    obtain ⟨e, he⟩ := ((hu.pow n).mul h1).exists_right_inv
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 (e * s))
    obtain ⟨r, hr⟩ := dn_pow ((l : ℤ_[l]) ^ (b + 2 + j) * c') ((e * s).appr 1)
    set u := (1 + (l : ℤ_[l]) ^ (b + 2) * c) ^ n with hun
    refine ⟨n + l ^ j * (e * s).appr 1, u * c' * t - u * (l : ℤ_[l]) ^ (b + 1 + j) * c' ^ 2 * r, ?_⟩
    rw [pow_add _ n, pow_mul, h2, hr, ← hun]
    have e1 : (((e * s).appr 1 : ℕ) : ℤ_[l]) = e * s - l * t := by rw [pow_one] at ht; linear_combination -ht
    rw [e1]
    linear_combination hs - (l : ℤ_[l]) ^ (b + 2 + j) * s * he

theorem dn_gen {b : ℕ} {c h : ℤ_[l]} {u : ℤ_[l]ˣ} (hc : IsUnit c) (hu : (u : ℤ_[l]) = 1 + (l : ℤ_[l]) ^ (b + 2) * c)
    (hh : (l : ℤ_[l]) ^ (b + 2) ∣ h - 1) : h ∈ closure (Set.range fun n : ℤ => ((u ^ n : ℤ_[l]ˣ) : ℤ_[l])) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨j, hj⟩ := PadicInt.exists_pow_neg_lt l hε
  obtain ⟨n, hn⟩ := dn_app hc hh j
  refine ⟨_, ⟨(n : ℤ), rfl⟩, lt_of_le_of_lt ?_ hj⟩
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, hu]
  exact (pow_dvd_pow _ (by omega)).trans hn

theorem dn_inf {b : ℕ} {c : ℤ_[l]} {u : ℤ_[l]ˣ} (hc : IsUnit c) (hu : (u : ℤ_[l]) = 1 + (l : ℤ_[l]) ^ (b + 2) * c) :
    ¬ IsOfFinOrder u := by
  intro h
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  obtain ⟨j, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' l (Fact.out : l.Prime).ne_one
  obtain ⟨c', h2, h3⟩ := dn_step (b := b) hc j
  obtain ⟨r, hr⟩ := dn_pow ((l : ℤ_[l]) ^ (b + 2 + j) * c') m
  have h4 := congrArg (Units.val : ℤ_[l]ˣ → ℤ_[l]) h1
  rw [Units.val_pow_eq_pow_val, hu, pow_mul, h3, hr, Units.val_one] at h4
  have hm' : IsUnit (m : ℤ_[l]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h5 => hm ?_)
    exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd (m : ℤ)).1 (by exact_mod_cast h5)
  have h5 := dn_unit hm' ((l : ℤ_[l]) ^ (b + 1 + j) * c' * r)
  have h6 : (l : ℤ_[l]) ^ (b + 2 + j) * c' * (m + l * ((l : ℤ_[l]) ^ (b + 1 + j) * c' * r)) = 0 := by
    linear_combination h4
  have hl : (l : ℤ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hl) h2.ne_zero) h5.ne_zero h6

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.FrobeniusDensity₂
