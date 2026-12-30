import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PrincipalUnits.Logarithm

namespace AbsoluteGrothendieck.SecondMomentDistributions.U
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem u_dvd_of_norm {t j : ℕ} (h : ‖(t : ℤ_[p])‖ ≤ ((p : ℝ) ^ j)⁻¹) : p ^ j ∣ t := by
  have h' : ‖((t : ℤ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(j : ℤ)) := by
    rw [Int.cast_natCast, zpow_neg, zpow_natCast]; exact h
  have := PadicInt.norm_int_le_pow_iff_dvd.1 h'
  exact_mod_cast this

theorem existsUnique_pow_congr_principalUnit {b : ℤ_[p]} {N m : ℕ} (hbN : ‖b - 1‖ = InvPrimePow₂ p N) (hN : 2 ≤ N) (hNm : N ≤ m)
    {c : ℤ_[p]} (hc : ‖c - 1‖ ≤ InvPrimePow₂ p N) :
    ∃! s : ℕ, s < p ^ (m - N) ∧ ‖b ^ s - c‖ ≤ InvPrimePow₂ p m := by
  rw [invPrimePow_eq_inv_pow] at hbN hc ⊢
  have hx := u_p_pos (p := p)
  have hx1 : (1 : ℝ) ≤ p := u_p_gt_one.le
  have hNle : ((p : ℝ) ^ N)⁻¹ ≤ ((p : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hx1 hN)
  have hb : b ∈ U2 p := by show ‖b - 1‖ ≤ _; rw [u_p2_eq, hbN]; exact hNle
  have hc' : c ∈ U2 p := by show ‖c - 1‖ ≤ _; rw [u_p2_eq]; exact hc.trans hNle
  have hK : 0 < (p : ℝ) ^ 2 * ((p : ℝ) ^ N)⁻¹ := by positivity
  have hlb : ‖principalUnitLog₂ b‖ = (p : ℝ) ^ 2 * ((p : ℝ) ^ N)⁻¹ := by rw [norm_principalUnitLog hb, hbN]
  have hlc : ‖principalUnitLog₂ c‖ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ N)⁻¹ := by rw [norm_principalUnitLog hc']; gcongr
  have hB0 : (principalUnitLog₂ b : ℚ_[p]) ≠ 0 := by
    intro h0
    have h1 : ‖principalUnitLog₂ b‖ = 0 := by rw [PadicInt.norm_def, h0, norm_zero]
    rw [hlb] at h1; exact hK.ne' h1
  have htq : ‖(principalUnitLog₂ c : ℚ_[p]) / (principalUnitLog₂ b : ℚ_[p])‖ ≤ 1 := by
    rw [norm_div, ← PadicInt.norm_def, ← PadicInt.norm_def, hlb, div_le_one hK]; exact hlc
  let tZ : ℤ_[p] := ⟨(principalUnitLog₂ c : ℚ_[p]) / (principalUnitLog₂ b : ℚ_[p]), htq⟩
  have hct : principalUnitLog₂ c = tZ * principalUnitLog₂ b := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul]
    show (principalUnitLog₂ c : ℚ_[p]) = (principalUnitLog₂ c : ℚ_[p]) / (principalUnitLog₂ b : ℚ_[p]) * (principalUnitLog₂ b : ℚ_[p])
    rw [div_mul_cancel₀ _ hB0]
  have hpm : ((p : ℝ) ^ m)⁻¹ = ((p : ℝ) ^ (m - N))⁻¹ * ((p : ℝ) ^ N)⁻¹ := by
    rw [← mul_inv, ← pow_add, Nat.sub_add_cancel hNm]
  have key : ∀ s : ℕ, (p : ℝ) ^ 2 * ‖b ^ s - c‖ =
      ‖(s : ℤ_[p]) - tZ‖ * ((p : ℝ) ^ 2 * ((p : ℝ) ^ N)⁻¹) := by
    intro s
    have h := norm_principalUnitLog_sub (u_U2_pow hb s) hc'
    rw [principalUnitLog_pow hb, hct, ← sub_mul, norm_mul, hlb] at h
    exact h.symm
  have uniq : ∀ s₁ s₂ : ℕ, s₁ < p ^ (m - N) → s₂ < p ^ (m - N) →
      ‖b ^ s₁ - c‖ ≤ ((p : ℝ) ^ m)⁻¹ → ‖b ^ s₂ - c‖ ≤ ((p : ℝ) ^ m)⁻¹ → s₁ = s₂ := by
    intro s₁ s₂ h1 h2 e1 e2
    have e : ‖b ^ s₁ - b ^ s₂‖ ≤ ((p : ℝ) ^ m)⁻¹ := by
      have h3 : b ^ s₁ - b ^ s₂ = (b ^ s₁ - c) + -(b ^ s₂ - c) := by ring
      rw [h3]
      exact (PadicInt.nonarchimedean _ _).trans (max_le e1 (by rw [norm_neg]; exact e2))
    have l := norm_principalUnitLog_sub (u_U2_pow hb s₁) (u_U2_pow hb s₂)
    rw [principalUnitLog_pow hb, principalUnitLog_pow hb, ← sub_mul, norm_mul, hlb] at l
    have hd : ‖(((s₁ : ℤ) - s₂ : ℤ) : ℤ_[p])‖ ≤ ((p : ℝ) ^ (m - N))⁻¹ := by
      have h4 : (((s₁ : ℤ) - s₂ : ℤ) : ℤ_[p]) = (s₁ : ℤ_[p]) - s₂ := by push_cast; ring
      rw [h4]
      refine le_of_mul_le_mul_right ?_ hK
      rw [l]
      calc (p : ℝ) ^ 2 * ‖b ^ s₁ - b ^ s₂‖ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ m)⁻¹ := by gcongr
        _ = _ := by rw [hpm]; ring
    have hd' : ‖(((s₁ : ℤ) - s₂ : ℤ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-((m - N : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast]; exact hd
    have hdv : ((p ^ (m - N) : ℕ) : ℤ) ∣ (s₁ : ℤ) - s₂ := by
      have := PadicInt.norm_int_le_pow_iff_dvd.1 hd'
      exact_mod_cast this
    generalize p ^ (m - N) = P at h1 h2 hdv
    have habs : |(s₁ : ℤ) - s₂| < (P : ℤ) := by
      rw [abs_sub_lt_iff]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hdv habs
    omega
  have good : tZ.appr (m - N) < p ^ (m - N) ∧ ‖b ^ tZ.appr (m - N) - c‖ ≤ ((p : ℝ) ^ m)⁻¹ := by
    refine ⟨PadicInt.appr_lt _ _, ?_⟩
    have ha : ‖tZ - (tZ.appr (m - N) : ℤ_[p])‖ ≤ ((p : ℝ) ^ (m - N))⁻¹ := by
      have := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (PadicInt.appr_spec (m - N) tZ)
      rwa [zpow_neg, zpow_natCast] at this
    have h2 : ‖(tZ.appr (m - N) : ℤ_[p]) - tZ‖ ≤ ((p : ℝ) ^ (m - N))⁻¹ := by
      rwa [norm_sub_rev]
    have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hp2
    rw [key, hpm]
    calc ‖(tZ.appr (m - N) : ℤ_[p]) - tZ‖ * ((p : ℝ) ^ 2 * ((p : ℝ) ^ N)⁻¹)
        ≤ ((p : ℝ) ^ (m - N))⁻¹ * ((p : ℝ) ^ 2 * ((p : ℝ) ^ N)⁻¹) := by gcongr
      _ = _ := by ring
  exact ⟨_, good, fun y hy => uniq y _ hy.1 good.1 hy.2 good.2⟩

theorem pow_dvd_exponents_of_norm_sub_one_le {b u₁ u₂ : ℤ_[p]} {N κ m s t : ℕ} (hb : b ∈ U2 p) (h1 : u₁ ∈ U2 p)
    (h2 : u₂ ∈ U2 p) (hbN : ‖b - 1‖ = InvPrimePow₂ p N) (hκ : ‖u₁ - u₂‖ = InvPrimePow₂ p κ)
    (e1 : ‖b ^ s * u₁ ^ t - 1‖ ≤ InvPrimePow₂ p m) (e2 : ‖b ^ s * u₂ ^ t - 1‖ ≤ InvPrimePow₂ p m) :
    p ^ (m - κ) ∣ t ∧ p ^ (m - κ - N) ∣ s := by
  rw [invPrimePow_eq_inv_pow] at hbN hκ e1 e2
  have hx := u_p_pos (p := p)
  have hx1 : (1 : ℝ) ≤ p := u_p_gt_one.le
  have m1 : b ^ s * u₁ ^ t ∈ U2 p := u_U2_mul (u_U2_pow hb s) (u_U2_pow h1 t)
  have m2 : b ^ s * u₂ ^ t ∈ U2 p := u_U2_mul (u_U2_pow hb s) (u_U2_pow h2 t)
  have L1 : principalUnitLog₂ (b ^ s * u₁ ^ t) = s * principalUnitLog₂ b + t * principalUnitLog₂ u₁ := by
    rw [principalUnitLog_mul (u_U2_pow hb s) (u_U2_pow h1 t), principalUnitLog_pow hb, principalUnitLog_pow h1]
  have L2 : principalUnitLog₂ (b ^ s * u₂ ^ t) = s * principalUnitLog₂ b + t * principalUnitLog₂ u₂ := by
    rw [principalUnitLog_mul (u_U2_pow hb s) (u_U2_pow h2 t), principalUnitLog_pow hb, principalUnitLog_pow h2]
  have n1 : ‖principalUnitLog₂ (b ^ s * u₁ ^ t)‖ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ m)⁻¹ := by
    rw [norm_principalUnitLog m1]; gcongr
  have n2 : ‖principalUnitLog₂ (b ^ s * u₂ ^ t)‖ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ m)⁻¹ := by
    rw [norm_principalUnitLog m2]; gcongr
  have hd : principalUnitLog₂ (b ^ s * u₁ ^ t) - principalUnitLog₂ (b ^ s * u₂ ^ t) =
      (t : ℤ_[p]) * (principalUnitLog₂ u₁ - principalUnitLog₂ u₂) := by
    rw [L1, L2]; ring
  have hdn : ‖(t : ℤ_[p])‖ * ((p : ℝ) ^ 2 * ((p : ℝ) ^ κ)⁻¹) ≤
      (p : ℝ) ^ 2 * ((p : ℝ) ^ m)⁻¹ := by
    have h3 := congrArg norm hd
    rw [norm_mul, norm_principalUnitLog_sub h1 h2, hκ] at h3
    rw [← h3, sub_eq_add_neg]
    exact (PadicInt.nonarchimedean _ _).trans (max_le n1 (by rw [norm_neg]; exact n2))
  have hK : 0 < (p : ℝ) ^ 2 * ((p : ℝ) ^ κ)⁻¹ := by positivity
  have ht : ‖(t : ℤ_[p])‖ ≤ (p : ℝ) ^ κ * ((p : ℝ) ^ m)⁻¹ := by
    have h3 := (le_div_iff₀ hK).2 hdn
    refine h3.trans (le_of_eq ?_)
    field_simp
  constructor
  · by_cases hm : m ≤ κ
    · rw [Nat.sub_eq_zero_of_le hm, pow_zero]; exact one_dvd _
    · obtain ⟨j, rfl⟩ : ∃ j, m = κ + j := ⟨m - κ, by omega⟩
      rw [Nat.add_sub_cancel_left]
      apply u_dvd_of_norm
      refine ht.trans (le_of_eq ?_)
      rw [pow_add, mul_inv]
      field_simp
  · by_cases hm : m ≤ κ + N
    · rw [show m - κ - N = 0 by omega, pow_zero]; exact one_dvd _
    · obtain ⟨j, rfl⟩ : ∃ j, m = κ + N + j := ⟨m - κ - N, by omega⟩
      rw [show κ + N + j - κ - N = j by omega]
      apply u_dvd_of_norm
      have hs : (s : ℤ_[p]) * principalUnitLog₂ b = principalUnitLog₂ (b ^ s * u₁ ^ t) + -((t : ℤ_[p]) * principalUnitLog₂ u₁) := by
        rw [L1]; ring
      have hsn := congrArg norm hs
      rw [norm_mul, norm_principalUnitLog hb, hbN] at hsn
      have hlu : ‖(t : ℤ_[p]) * principalUnitLog₂ u₁‖ ≤ (p : ℝ) ^ κ * ((p : ℝ) ^ (κ + N + j))⁻¹ := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans ht
      have hq : (0 : ℝ) ≤ ((p : ℝ) ^ (κ + N + j))⁻¹ := by positivity
      have hbound : ‖(s : ℤ_[p])‖ * ((p : ℝ) ^ 2 * ((p : ℝ) ^ N)⁻¹) ≤
          (p : ℝ) ^ 2 * (p : ℝ) ^ κ * ((p : ℝ) ^ (κ + N + j))⁻¹ := by
        rw [hsn]
        refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ ?_)
        · refine n1.trans ?_
          calc (p : ℝ) ^ 2 * ((p : ℝ) ^ (κ + N + j))⁻¹
              = (p : ℝ) ^ 2 * 1 * ((p : ℝ) ^ (κ + N + j))⁻¹ := by ring
            _ ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ κ * ((p : ℝ) ^ (κ + N + j))⁻¹ := by
              gcongr; exact one_le_pow₀ hx1
        · rw [norm_neg]
          refine hlu.trans ?_
          calc (p : ℝ) ^ κ * ((p : ℝ) ^ (κ + N + j))⁻¹
              = 1 * (p : ℝ) ^ κ * ((p : ℝ) ^ (κ + N + j))⁻¹ := by ring
            _ ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ κ * ((p : ℝ) ^ (κ + N + j))⁻¹ := by
              gcongr; exact one_le_pow₀ hx1
      have hK' : 0 < (p : ℝ) ^ 2 * ((p : ℝ) ^ N)⁻¹ := by positivity
      refine le_of_mul_le_mul_right (hbound.trans (le_of_eq ?_)) hK'
      rw [pow_add, pow_add, mul_inv, mul_inv]
      field_simp

variable (p) in
theorem principalUnitUniqueExponent_holds : PrincipalUnitUniqueExponent p := fun _ _ _ hbN hN hNm _ hc => existsUnique_pow_congr_principalUnit hbN hN hNm hc

variable (p) in
theorem principalUnitSeparation_holds : SeparationProperty p :=
  fun _ _ _ _ _ _ _ _ hb h1 h2 hbN hκ e1 e2 => pow_dvd_exponents_of_norm_sub_one_le hb h1 h2 hbN hκ e1 e2

end
end AbsoluteGrothendieck.SecondMomentDistributions.U
