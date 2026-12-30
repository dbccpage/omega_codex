import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.CyclicWeights

open Matrix RamanujanSelberg GeneralLinearForms.SymmetricFunctions

namespace GeneralLinearForms.Proofs₂.TypeCuspidality

variable {K : Type} [NormedField K] [IsUltrametricDist K] {m : ℕ}

theorem sum_lt {ι : Type} (s : Finset ι) (f : ι → K) (r : ℝ) (hr : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) :
    ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem inj_form {Q ρ : ℝ} (hρ : 1 < ρ) (hρm : ρ ^ m = Q) (hQ : 1 < Q)
    (hval : ∀ x : K, x ≠ 0 → ∃ j : ℤ, ‖x‖ = Q ^ j) (δ : Kˣ) (g : Matrix (Fin m) (Fin m) K)
    (n : Fin m → Fin m → K) (hg : ∀ c e, g c e = (1 : Matrix (Fin m) (Fin m) K) c e + n c e)
    (hle : ∀ c e : Fin m, ‖n c e‖ ≤ ‖δ.val‖ ^ ((e.val : ℤ) - c.val) * ρ ^ ((e.val : ℤ) - c.val - 1)) :
    ∀ a b : Fin m, if a < b then ‖g a b‖ ≤ ‖δ.val‖ ^ ((b.val : ℤ) - a.val) else if a = b then ‖g a b - 1‖ < 1
      else ‖g a b‖ < ‖δ.val‖ ^ ((b.val : ℤ) - a.val) := by
  intro a b
  have hd : 0 < ‖δ.val‖ := norm_pos_iff.2 δ.ne_zero
  obtain ⟨nn, hn⟩ := hval δ.val δ.ne_zero
  split_ifs with h1 h2
  · rw [hg, one_apply_ne (ne_of_lt h1), zero_add]
    refine disc hQ hn ?_ _ ?_
    · by_cases hz : n a b = 0
      · left; rw [hz, norm_zero]
      · right; exact hval _ hz
    · refine lt_of_le_of_lt (hle a b) (mul_lt_mul_of_pos_left ?_ (zpow_pos hd _))
      rw [← hρm, ← zpow_natCast]
      have := b.2
      exact zpow_lt_zpow_right₀ hρ (by omega)
  · subst h2
    rw [hg, one_apply_eq, add_sub_cancel_left]
    refine lt_of_le_of_lt (hle a a) ?_
    rw [sub_self, zpow_zero, one_mul]
    exact zpow_lt_one_of_neg₀ hρ (by norm_num)
  · have hlt : b.val < a.val := by
      rcases lt_trichotomy a b with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h
    rw [hg, one_apply_ne h2, zero_add]
    refine lt_of_le_of_lt (hle a b) ?_
    calc ‖δ.val‖ ^ ((b.val : ℤ) - a.val) * ρ ^ ((b.val : ℤ) - a.val - 1)
        < ‖δ.val‖ ^ ((b.val : ℤ) - a.val) * 1 :=
          mul_lt_mul_of_pos_left (zpow_lt_one_of_neg₀ hρ (by omega)) (zpow_pos hd _)
      _ = _ := mul_one _

theorem chi_form {Q ρ : ℝ} (hm : 2 ≤ m) (hρ : 1 < ρ) (hρm : ρ ^ m = Q) (δ ϖ : Kˣ) (hϖ : ‖ϖ.val‖ = Q⁻¹)
    (Ψ : K → ℂ) (hadd : ∀ x y, Ψ (x + y) = Ψ x * Ψ y) (htr : ∀ x, ‖x‖ < ‖δ.val‖ → Ψ x = 1) (z : K)
    (hΨ : Ψ (δ.val * z) ≠ 1) (g : GL (Fin m) K) (n : Fin m → Fin m → K)
    (hg : ∀ c e, g.val c e = (1 : Matrix (Fin m) (Fin m) K) c e + n c e) (a b : Fin m)
    (hlt : ∀ c e : Fin m, ¬ (c = a ∧ e = b) →
      ‖n c e‖ < ‖δ.val‖ ^ ((e.val : ℤ) - c.val) * ρ ^ ((e.val : ℤ) - c.val - 1))
    (hsp : (if a.val + 1 = b.val then n a b else 0)
      + (if a.val + 1 = m ∧ b.val = 0 then n a b * δ.val ^ m / ϖ.val else 0) = δ.val * z) :
    Ψ ((sup 0 g + ∑ a : Fin m, ∑ b : Fin m,
      if a.val + 1 = m ∧ b.val = 0 then g.val a b * δ.val ^ m / ϖ.val else 0) / 1) ≠ 1 := by
  have hd : 0 < ‖δ.val‖ := norm_pos_iff.2 δ.ne_zero
  have h0 : 0 < ρ := by linarith
  have hQ0 : 0 < Q := by rw [← hρm]; positivity
  have hgo : ∀ c e : Fin m, c ≠ e → g.val c e = n c e := fun c e hce => by
    rw [hg, one_apply_ne hce, zero_add]
  have eG : ∑ c : Fin m, ∑ e : Fin m, (if c = a then (if e = b then δ.val * z else 0) else 0) = δ.val * z := by
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
    simp
  have small : ∀ c e : Fin m, ‖(if 0 ≤ c.val ∧ c.val + 1 = e.val then g.val c e else 0)
      + (if c.val + 1 = m ∧ e.val = 0 then g.val c e * δ.val ^ m / ϖ.val else 0)
      - (if c = a then (if e = b then δ.val * z else 0) else 0)‖ < ‖δ.val‖ := by
    intro c e
    have e1 : (if 0 ≤ c.val ∧ c.val + 1 = e.val then g.val c e else 0)
        = if c.val + 1 = e.val then n c e else 0 := by
      by_cases h : c.val + 1 = e.val
      · rw [if_pos ⟨Nat.zero_le _, h⟩, if_pos h, hgo c e (fun hh => by rw [hh] at h; omega)]
      · rw [if_neg (fun hh => h hh.2), if_neg h]
    have e2 : (if c.val + 1 = m ∧ e.val = 0 then g.val c e * δ.val ^ m / ϖ.val else 0)
        = if c.val + 1 = m ∧ e.val = 0 then n c e * δ.val ^ m / ϖ.val else 0 := by
      by_cases h : c.val + 1 = m ∧ e.val = 0
      · rw [if_pos h, if_pos h, hgo c e (fun hh => by rw [hh] at h; omega)]
      · rw [if_neg h, if_neg h]
    rw [e1, e2]
    by_cases hce : c = a ∧ e = b
    · obtain ⟨rfl, rfl⟩ := hce
      rw [hsp, if_pos rfl, if_pos rfl, sub_self, norm_zero]; exact hd
    · have e3 : (if c = a then (if e = b then δ.val * z else 0) else 0) = 0 := by
        by_cases h : c = a
        · rw [if_pos h, if_neg (fun hh => hce ⟨h, hh⟩)]
        · rw [if_neg h]
      rw [e3, sub_zero]
      have hb := hlt c e hce
      by_cases h1 : c.val + 1 = e.val
      · rw [if_pos h1, if_neg (fun hh => by omega), add_zero]
        have x1 : (e.val : ℤ) - c.val = 1 := by omega
        rw [x1, zpow_one, sub_self, zpow_zero, mul_one] at hb
        exact hb
      · rw [if_neg h1, zero_add]
        by_cases h2 : c.val + 1 = m ∧ e.val = 0
        · rw [if_pos h2, norm_div, norm_mul, norm_pow, hϖ, div_lt_iff₀ (inv_pos.2 hQ0)]
          have x1 : (e.val : ℤ) - c.val = 1 - (m : ℤ) := by omega
          have x2 : (1 : ℤ) - (m : ℤ) - 1 = -(m : ℤ) := by ring
          rw [x1, x2, zpow_sub₀ hd.ne', zpow_one, zpow_natCast, _root_.zpow_neg, zpow_natCast, hρm] at hb
          have hp : 0 < ‖δ.val‖ ^ m := pow_pos hd m
          calc ‖n c e‖ * ‖δ.val‖ ^ m < (‖δ.val‖ / ‖δ.val‖ ^ m * Q⁻¹) * ‖δ.val‖ ^ m :=
                mul_lt_mul_of_pos_right hb hp
            _ = ‖δ.val‖ * Q⁻¹ := by field_simp
        · rw [if_neg h2, norm_zero]; exact hd
  have tot : (sup 0 g + ∑ a : Fin m, ∑ b : Fin m,
      if a.val + 1 = m ∧ b.val = 0 then g.val a b * δ.val ^ m / ϖ.val else 0) / 1
      = δ.val * z + ∑ c : Fin m, ∑ e : Fin m, ((if 0 ≤ c.val ∧ c.val + 1 = e.val then g.val c e else 0)
      + (if c.val + 1 = m ∧ e.val = 0 then g.val c e * δ.val ^ m / ϖ.val else 0)
      - (if c = a then (if e = b then δ.val * z else 0) else 0)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [eG, div_one, sup]; ring
  rw [tot, hadd, htr _ (sum_lt _ _ _ hd fun c _ => sum_lt _ _ _ hd fun e _ => small c e), mul_one]
  exact hΨ

end GeneralLinearForms.Proofs₂.TypeCuspidality
