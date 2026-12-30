import Mathlib

noncomputable section

namespace PadicSections.G.AsymptoticChain

theorem le_of_asymptotic_bound (r s c₁ c₂ h p j₀ : ℕ) (hh : 1 ≤ h) (hp : 2 ≤ p)
    (H : ∀ j : ℕ, j₀ ≤ j → 2 ≤ j → ¬ p ∣ j →
      s * (j ^ 2) ^ (2 * h) ≤ r * ((j ^ 2) ^ 2 + c₁) ^ h + c₂ * (j ^ 2) ^ (2 * h - 1)) : s ≤ r := by
  by_contra hlt
  have hlt : r < s := Nat.lt_of_not_le hlt
  have hcont : Continuous (fun x : ℝ => (r : ℝ) * (1 + (c₁ : ℝ) * x ^ 2) ^ h + (c₂ : ℝ) * x) := by
    fun_prop
  have hev : ∀ᶠ x in nhds (0 : ℝ), (r : ℝ) * (1 + (c₁ : ℝ) * x ^ 2) ^ h + (c₂ : ℝ) * x < r + 1 := by
    have := hcont.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, one_pow,
      mul_one] at this
    exact this.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨t, ht⟩ := exists_nat_gt (max (j₀ : ℝ) (1 / δ))
  have ht1 : (j₀ : ℝ) < t := lt_of_le_of_lt (le_max_left _ _) ht
  have ht2 : 1 / δ < t := lt_of_le_of_lt (le_max_right _ _) ht
  have htpos : (0 : ℝ) < t := lt_trans (by positivity) ht2
  have ht0 : 1 ≤ t := by exact_mod_cast htpos
  set j := p * t + 1 with hj
  have hjt : t + 1 ≤ j := by nlinarith
  have hj₀ : j₀ ≤ j := by
    have : j₀ < t := by exact_mod_cast ht1
    omega
  have hj2 : 2 ≤ j := by omega
  have hpj : ¬ p ∣ j := by
    intro hd
    have : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p t)).1 hd
    have := Nat.le_of_dvd one_pos this
    omega
  have key := H j hj₀ hj2 hpj
  set m : ℕ := j ^ 2 with hm
  have hmj : j ≤ m := by
    rw [hm]; nlinarith
  have hM : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  set M : ℝ := (m : ℝ) with hMdef
  have hx : |1 / M - 0| < δ := by
    rw [sub_zero, abs_of_pos (by positivity)]
    have hMt : (t : ℝ) < M := by
      have : t < m := by omega
      rw [hMdef]; exact_mod_cast this
    rw [div_lt_iff₀ hM]
    rw [div_lt_iff₀ hδ] at ht2
    nlinarith
  have hf := hball (y := 1 / M) (by rw [Real.dist_eq]; exact hx)
  have key' : (s : ℝ) * M ^ (2 * h) ≤ (r : ℝ) * (M ^ 2 + c₁) ^ h + c₂ * M ^ (2 * h - 1) := by
    have := key
    rw [hMdef]
    exact_mod_cast this
  have e1 : (M ^ 2 + c₁) ^ h = M ^ (2 * h) * (1 + (c₁ : ℝ) * (1 / M) ^ 2) ^ h := by
    rw [pow_mul, ← mul_pow]
    congr 1
    field_simp
  have e2 : M ^ (2 * h - 1) = M ^ (2 * h) * (1 / M) := by
    have : 2 * h = (2 * h - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    field_simp
  rw [e1, e2] at key'
  have hpos : 0 < M ^ (2 * h) := by positivity
  have : (s : ℝ) < r + 1 := by
    have h3 : (s : ℝ) * M ^ (2 * h) < (r + 1) * M ^ (2 * h) := by
      calc (s : ℝ) * M ^ (2 * h) ≤ _ := key'
        _ = M ^ (2 * h) * ((r : ℝ) * (1 + (c₁ : ℝ) * (1 / M) ^ 2) ^ h + c₂ * (1 / M)) := by ring
        _ < M ^ (2 * h) * (r + 1) := by exact mul_lt_mul_of_pos_left hf hpos
        _ = (r + 1) * M ^ (2 * h) := by ring
    exact lt_of_mul_lt_mul_right h3 hpos.le
  have : s < r + 1 := by exact_mod_cast this
  omega

theorem chain {α : Type} (Cr : α → α → Prop) (p : ℕ) (N : ℕ → Set α) (W : Set α) (hp : 1 ≤ p)
    (hObjectMapSurjective : ∀ n ≥ 1, ∀ γ ∈ N (p * n), ∀ γ', Cr γ γ' → γ' ∈ N n)
    (hWW : ∀ γ' ∈ W, ∃ γ ∈ W, Cr γ γ') : ∀ e : ℕ, W ⊆ N (p ^ e) → W ⊆ N 1 := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    intro hW
    apply ih
    intro γ' hγ'
    obtain ⟨γ, hγ, hC⟩ := hWW γ' hγ'
    have : γ ∈ N (p * p ^ e) := by rw [← pow_succ']; exact hW hγ
    exact hObjectMapSurjective (p ^ e) (Nat.one_le_pow _ _ hp) γ this γ' hC

end PadicSections.G.AsymptoticChain
