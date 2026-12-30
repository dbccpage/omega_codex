import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ThreeFormsVanishing.FourierInvariance

namespace AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
open Classical
variable (p : ℕ) [Fact p.Prime]

theorem invPrimePow_gt_zero (n : ℕ) : 0 < InvPrimePow₂ p n := by unfold InvPrimePow₂; have := lt_p_pos p; positivity

theorem invPrimePow_sub_mul (a n : ℕ) (h : a ≤ n) : InvPrimePow₂ p (n - a) * InvPrimePow₂ p a = InvPrimePow₂ p n := by
  unfold InvPrimePow₂
  rw [← zpow_add₀ (lt_p_pos p).ne']
  congr 1
  push_cast [Nat.cast_sub h]
  ring

theorem lt_norm_nat_ge (d a : ℕ) (h : ¬ p ^ (a + 1) ∣ d) : InvPrimePow₂ p a ≤ ‖(d : ℤ_[p])‖ := by
  by_contra hlt
  push_neg at hlt
  have h1 : ‖(d : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(a : ℤ) - 1) :=
    (PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one _ _).mp hlt
  have h2 : ‖((d : ℤ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [Int.cast_natCast]
    convert h1 using 2
    push_cast; ring
  rw [PadicInt.norm_int_le_pow_iff_dvd] at h2
  apply h
  exact_mod_cast h2

theorem lt_stab (hSEP : SeparationProperty p) (n : ℕ) (b : ℤ_[p]ˣ) (u : Fin 3 → ℤ_[p]ˣ) (N κ A : ℕ)
    (hb : (b : ℤ_[p]) ∈ U2 p) (hbN : ‖(b : ℤ_[p]) - 1‖ = InvPrimePow₂ p N) (hu : ∀ i, (u i : ℤ_[p]) ∈ U2 p)
    (hκ : ‖(u 0 : ℤ_[p]) - u 1‖ = InvPrimePow₂ p κ) (a : Fin 3 → ℕ) (hA : ∀ i, a i ≤ A) (hAn : A ≤ n)
    (δ : Fin 3 → ZMod (p ^ n)) (hδ : ∀ i, ¬ p ^ (a i + 1) ∣ (δ i).val) (s t : ℕ)
    (h : (lt_mulPerm p n (fun _ => b) ^ s * lt_mulPerm p n u ^ t) δ = δ) :
    p ^ (n - (A + κ + N)) ∣ s ∧ p ^ (n - (A + κ + N)) ∣ t := by
  rw [lt_mulPerm_pow, lt_mulPerm_pow, lt_mulPerm_mul] at h
  have hi : ∀ i, ‖(b : ℤ_[p]) ^ s * (u i : ℤ_[p]) ^ t - 1‖ ≤ InvPrimePow₂ p (n - A) := by
    intro i
    have hi := congrFun h i
    rw [lt_mulPerm_apply] at hi
    have h0 : PadicInt.toZModPow n (((b : ℤ_[p]) ^ s * (u i : ℤ_[p]) ^ t - 1) *
        (((δ i).val : ℕ) : ℤ_[p])) = 0 := by
      rw [map_mul, map_sub, lt_val_cast, map_one, sub_mul, one_mul, sub_eq_zero]
      simpa [Pi.mul_apply, Pi.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val] using hi
    rw [lt_zmod_zero, norm_mul] at h0
    have hd := lt_norm_nat_ge p _ _ (hδ i)
    have hai : a i ≤ n := le_trans (hA i) hAn
    have h3 : ‖(b : ℤ_[p]) ^ s * (u i : ℤ_[p]) ^ t - 1‖ * InvPrimePow₂ p (a i) ≤
        InvPrimePow₂ p (n - a i) * InvPrimePow₂ p (a i) := by
      rw [invPrimePow_sub_mul p _ _ hai]
      exact le_trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _)) h0
    have h4 := le_of_mul_le_mul_right h3 (invPrimePow_gt_zero p _)
    exact le_trans h4 (invPrimePow_antitone₂ p (by have := hA i; omega))
  have hu0 := hu 0
  have hu1 := hu 1
  obtain ⟨ht, hs⟩ := hSEP b (u 0) (u 1) N κ (n - A) s t hb hu0 hu1 hbN hκ (hi 0) (hi 1)
  constructor
  · exact dvd_trans (pow_dvd_pow p (by omega)) hs
  · exact dvd_trans (pow_dvd_pow p (by omega)) ht

end
end AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
