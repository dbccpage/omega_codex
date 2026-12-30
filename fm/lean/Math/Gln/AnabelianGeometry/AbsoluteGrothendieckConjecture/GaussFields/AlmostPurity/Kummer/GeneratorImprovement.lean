import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Kummer.ValueGroup

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

variable {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ))

theorem exists_le_addValuation_mul_pow_sub_one (p : ℕ) [hp : Fact p.Prime] (C K : Subfield N)
    (hC : isRootClosedConstantSet p v (C : Set N)) (hCK : C ≤ K)
    (hK : ∀ x ∈ (K : Set N), x ≠ 0 → ∃ c ∈ (C : Set N), v c = v x)
    (δ : ℝ) (hδ : 0 < δ) (hPow : integralIsPthPowerMod p v (K : Set N) δ)
    (w : N) (hwK : w ∈ K) (hw0 : w ≠ 0) (τ : ℚ) (hτ : 0 < τ) (η : ℚ) (hη : 0 < η)
    (hτη : ∀ α : ℚ, α ≤ τ → α + η ≤ 1 + α / p) :
    ∃ s ∈ K, s ≠ 0 ∧ ((τ : ℝ) : WithTop ℝ) ≤ v (w * s ^ p - 1) := by
  have hp0 : 0 < p := hp.out.pos
  obtain ⟨δ', hδ'0, hδ'δ⟩ := exists_rat_btwn hδ
  have hδ'0r : (0 : ℚ) < δ' := by exact_mod_cast hδ'0
  obtain ⟨c, hcC, hcv⟩ := hK w hwK hw0
  obtain ⟨d, hdC, hd⟩ := hC.1 c hcC p hp0
  obtain ⟨r, hr⟩ := exists_real_addValuation_of_ne_zero v hw0
  have hcv' : v c = (r : WithTop ℝ) := hcv.trans hr
  have hc0 : c ≠ 0 := ne_zero_of_val v hcv'
  set W0 := w * c⁻¹ with hW0
  have hW0v : v W0 = ((0 : ℝ) : WithTop ℝ) := by
    rw [addValuation_mul_eq_coe v hr (addValuation_inv_eq_coe v hcv')]; simp
  have hW0K : W0 ∈ K := K.mul_mem hwK (K.inv_mem (hCK hcC))
  obtain ⟨b, hbK, hb0, hb⟩ := hPow W0 hW0K (by rw [hW0v]; simp)
  have hbp : v (b ^ p) = ((0 : ℝ) : WithTop ℝ) := by
    apply val_eq_of_close v hW0v
    rw [AddValuation.map_sub_swap]
    exact lt_of_lt_of_le (by exact_mod_cast hδ) hb
  have hbp0 : b ^ p ≠ 0 := ne_zero_of_val v hbp
  have hb0' : b ≠ 0 := fun h => hbp0 (by rw [h, zero_pow hp0.ne'])
  have hd0 : d ≠ 0 := fun h => hc0 (by rw [← hd, h, zero_pow hp0.ne'])
  have base : ∃ s ∈ K, s ≠ 0 ∧ ((δ : ℝ) : WithTop ℝ) ≤ v (w * s ^ p - 1) := by
    refine ⟨(d * b)⁻¹, K.inv_mem (K.mul_mem (hCK hdC) hbK), inv_ne_zero (mul_ne_zero hd0 hb0'), ?_⟩
    have e : w * ((d * b)⁻¹) ^ p - 1 = (W0 - b ^ p) * (b ^ p)⁻¹ := by
      rw [hW0, inv_pow, mul_pow, hd]
      field_simp
    rw [e]
    have := coe_add_le_addValuation_mul v hb (le_of_eq (addValuation_inv_eq_coe v hbp).symm)
    simpa using this
  set g := min δ' η with hg
  have hg0 : 0 < g := lt_min hδ'0r hη
  set A := min τ δ' with hA
  have hA0 : 0 < A := lt_min hτ hδ'0r
  have iter : ∀ n : ℕ, ∃ s ∈ K, s ≠ 0 ∧
      (((min τ (A + n * g) : ℚ) : ℝ) : WithTop ℝ) ≤ v (w * s ^ p - 1) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨s, hsK, hs0, hs⟩ := base
      refine ⟨s, hsK, hs0, le_trans (withTop_coe_real_le_coe ?_) hs⟩
      have : ((min τ (A + ((0 : ℕ) : ℚ) * g) : ℚ) : ℝ) ≤ (δ' : ℝ) := by
        exact_mod_cast (by simp [hA] : min τ (A + ((0 : ℕ) : ℚ) * g) ≤ δ')
      exact le_trans this hδ'δ.le
    | succ n ih =>
      obtain ⟨s, hsK, hs0, hs⟩ := ih
      set α := min τ (A + n * g) with hα
      have hα0 : 0 < α := lt_min hτ (by positivity)
      have hατ : α ≤ τ := min_le_left _ _
      obtain ⟨u, huK, hu0, hu⟩ := exists_mul_pow_sub_one_val_improve v p C K hC hCK δ hPow α hα0 (w * s ^ p)
        (K.mul_mem hwK (K.pow_mem hsK p)) hs
      refine ⟨s * u, K.mul_mem hsK huK, mul_ne_zero hs0 hu0, ?_⟩
      have e : w * (s * u) ^ p - 1 = w * s ^ p * u ^ p - 1 := by ring
      rw [e]
      refine le_trans (withTop_coe_real_le_coe ?_) hu
      have h1 : min τ (A + ((n + 1 : ℕ) : ℚ) * g) ≤ α + g := by
        rw [hα]; push_cast
        rcases le_total τ (A + n * g) with h | h
        · rw [min_eq_left h]; exact le_trans (min_le_left _ _) (by linarith)
        · rw [min_eq_right h]; exact le_trans (min_le_right _ _) (by linarith)
      have h2 : α + g ≤ α + δ' := by linarith [min_le_left δ' η]
      have h3 : α + g ≤ 1 + α / p := le_trans (by linarith [min_le_right δ' η]) (hτη α hατ)
      have h1r : ((min τ (A + ((n + 1 : ℕ) : ℚ) * g) : ℚ) : ℝ) ≤ ((α + g : ℚ) : ℝ) := by
        exact_mod_cast h1
      have h2r : ((α + g : ℚ) : ℝ) ≤ (α : ℝ) + δ := by
        have : ((α + g : ℚ) : ℝ) ≤ ((α + δ' : ℚ) : ℝ) := by exact_mod_cast h2
        push_cast at this ⊢; linarith
      have h3r : ((α + g : ℚ) : ℝ) ≤ 1 + (α : ℝ) / p := by
        have : ((α + g : ℚ) : ℝ) ≤ ((1 + α / p : ℚ) : ℝ) := by exact_mod_cast h3
        push_cast at this ⊢; linarith
      exact le_trans h1r (le_min h2r h3r)
  obtain ⟨n, hn⟩ := exists_nat_gt ((τ - A) / g)
  obtain ⟨s, hsK, hs0, hs⟩ := iter n
  refine ⟨s, hsK, hs0, ?_⟩
  have : min τ (A + n * g) = τ := by
    apply min_eq_left
    have := (div_lt_iff₀ hg0).mp hn
    linarith
  rw [this] at hs; exact hs

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
