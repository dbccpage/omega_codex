module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FrameJacobianBounds.LowerBound
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FrameJacobianBounds.TransversalUpperBound
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FrameJacobianBounds.Hypotheses

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

theorem card_characteristic_two (g : ℕ) : Fintype.card (Characteristic g 2) = 4 ^ g := by
  simp only [Characteristic, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

theorem exists_transversalProduct_le_of_siegelSet (g : ℕ) {c : ℝ} (hc : 0 < c) (T r : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ →
      ∀ σ : Characteristic g 2 → Characteristic g M, IsTransversal σ →
        ‖transversalProduct M τ σ‖ * ‖thetaConstant M τ‖ ^ r ≤ C * ‖frameJacobian M τ‖ ^ T := by
  obtain ⟨M₁, K, hK, hlow⟩ := exists_exp_le_norm_frameJacobian g hc
  obtain ⟨C₂, hθ⟩ := exists_norm_thetaConstant_le g hc
  obtain ⟨C₁, c', hc', hχ⟩ := exists_norm_transversalProduct_le g hc
  refine ⟨max M₁ ⌈K * T / c'⌉₊, fun M hM hM₀ h4 => ?_⟩
  obtain ⟨C₃, hC₃, hW⟩ := hlow M (le_trans (le_max_left _ _) hM₀)
  have hMK : K * T / (M : ℝ) ^ 2 ≤ c' := by
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h2 : K * T / c' ≤ M :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hM₀)
    have h3 : c' * (M : ℝ) ≤ c' * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hc'.le
    rw [div_le_iff₀ hc'] at h2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T, fun τ hτ σ hσ => ?_⟩
  have ht : 0 ≤ imTrace τ := Finset.sum_nonneg fun j _ => hc.le.trans (hτ.2.2.1 j)
  have hexp : Real.exp (-c' * imTrace τ) ≤ Real.exp (-K * imTrace τ / M ^ 2) ^ T := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have : (T : ℝ) * (-K * imTrace τ / M ^ 2) = -(K * T / M ^ 2) * imTrace τ := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right hMK ht]
  have hχ' : ‖transversalProduct M τ σ‖ ≤ max C₁ 0 * Real.exp (-c' * imTrace τ) :=
    (hχ M hM h4 τ hτ σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hθ' : ‖thetaConstant M τ‖ ^ r ≤ max C₂ 0 ^ r :=
    pow_le_pow_left₀ (norm_nonneg _) ((hθ M τ hτ).trans (le_max_left _ _)) r
  have hW' : (C₃ * Real.exp (-K * imTrace τ / M ^ 2)) ^ T ≤ ‖frameJacobian M τ‖ ^ T :=
    pow_le_pow_left₀ (by positivity) (hW τ hτ) T
  have hC₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have hC₃T : 0 < C₃ ^ T := pow_pos hC₃ T
  calc ‖transversalProduct M τ σ‖ * ‖thetaConstant M τ‖ ^ r
      ≤ max C₁ 0 * Real.exp (-c' * imTrace τ) * max C₂ 0 ^ r :=
        mul_le_mul hχ' hθ' (by positivity) (mul_nonneg hC₁ (Real.exp_pos _).le)
    _ ≤ max C₁ 0 * Real.exp (-K * imTrace τ / M ^ 2) ^ T * max C₂ 0 ^ r := by gcongr
    _ = max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T * (C₃ * Real.exp (-K * imTrace τ / M ^ 2)) ^ T := by
        rw [mul_pow]; field_simp
    _ ≤ max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T * ‖frameJacobian M τ‖ ^ T :=
        mul_le_mul_of_nonneg_left hW' (by positivity)

theorem IsTransversal.conj {M : ℕ} {σ : Characteristic g 2 → Characteristic g M} (hσ : IsTransversal σ)
    (e : Equiv.Perm (Characteristic g M)) (e' : Equiv.Perm (Characteristic g 2))
    (he : ∀ a s, InQuarterClass a s → InQuarterClass (e a) (e' s)) :
    IsTransversal fun s => e (σ (e'.symm s)) := fun s => by
  have h := he _ _ (hσ (e'.symm s))
  rwa [Equiv.apply_symm_apply] at h

theorem norm_transversalProduct_eq_of_norm_thetaConstant_eq {M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {μ : ℝ}
    (e : Equiv.Perm (Characteristic g M)) (e' : Equiv.Perm (Characteristic g 2))
    (hθ : ∀ a, ‖thetaConstant M τ a‖ = μ * ‖thetaConstant M τ' (e a)‖)
    (σ : Characteristic g 2 → Characteristic g M) :
    ‖transversalProduct M τ σ‖ = μ ^ 4 ^ g * ‖transversalProduct M τ' fun s => e (σ (e'.symm s))‖ := by
  rw [transversalProduct, transversalProduct, norm_prod, norm_prod, Finset.prod_congr rfl fun s _ => hθ (σ s),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_characteristic_two]
  congr 1
  exact Fintype.prod_equiv e' _ _ fun s => by rw [Equiv.symm_apply_apply]

theorem pi_norm_le_of_norm_eq {ι ι' : Type*} [Fintype ι] [Fintype ι'] {x : ι → ℂ} {y : ι' → ℂ} {μ : ℝ}
    (hμ : 0 ≤ μ) (e : ι → ι') (h : ∀ a, ‖x a‖ = μ * ‖y (e a)‖) : ‖x‖ ≤ μ * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hμ (norm_nonneg _))).2 fun a => by
    rw [h a]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hμ

theorem le_norm_frameJacobian_of_eq {M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {μ : ℝ} (hμ : 0 < μ)
    (e : Equiv.Perm (Characteristic g M))
    (hW : ∀ f : Frame g M, ‖frameJacobian M τ f‖ = μ ^ frameDegree g * ‖frameJacobian M τ' (e ∘ f)‖) :
    μ ^ frameDegree g * ‖frameJacobian M τ'‖ ≤ ‖frameJacobian M τ‖ := by
  have hk : 0 < μ ^ frameDegree g := pow_pos hμ _
  rw [← le_div_iff₀' hk]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hk.le)).2 fun f => ?_
  rw [le_div_iff₀' hk]
  have hf : e ∘ (e.symm ∘ f) = f := funext fun x => e.apply_symm_apply (f x)
  have h := hW (e.symm ∘ f)
  rw [hf] at h
  rw [← h]
  exact norm_le_pi_norm _ _
theorem exists_transversalProduct_le (h : ThetaReduction) (g T r : ℕ) (hr : 4 ^ g + r = frameDegree g * T) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∀ σ : Characteristic g 2 → Characteristic g M, IsTransversal σ →
        ‖transversalProduct M τ σ‖ * ‖thetaConstant M τ‖ ^ r ≤ C * ‖frameJacobian M τ‖ ^ T := by
  obtain ⟨c, hc, hred⟩ := h g
  obtain ⟨M₀, hM₀⟩ := exists_transversalProduct_le_of_siegelSet g hc T r
  refine ⟨M₀, fun M hM hMM h4 => ?_⟩
  obtain ⟨C, hC⟩ := hM₀ M hM hMM h4
  refine ⟨max C 0, fun τ hτ σ hσ => ?_⟩
  obtain ⟨τ', μ, e, e', hτ', hμ, he, hθ, hW⟩ := hred M hM h4 τ hτ
  have hχ := norm_transversalProduct_eq_of_norm_thetaConstant_eq e e' hθ σ
  have hθr : ‖thetaConstant M τ‖ ^ r ≤ μ ^ r * ‖thetaConstant M τ'‖ ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (pi_norm_le_of_norm_eq hμ.le e hθ) r
  have hWT : (μ ^ frameDegree g * ‖frameJacobian M τ'‖) ^ T ≤ ‖frameJacobian M τ‖ ^ T :=
    pow_le_pow_left₀ (mul_nonneg (pow_pos hμ _).le (norm_nonneg _)) (le_norm_frameJacobian_of_eq hμ e hW) T
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hmain := (hC τ' hτ' _ (hσ.conj e e' he)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg (frameJacobian M τ')) T))
  have hμ4 : 0 ≤ μ ^ 4 ^ g := (pow_pos hμ _).le
  have hμk : 0 ≤ μ ^ (frameDegree g * T) := (pow_pos hμ _).le
  calc ‖transversalProduct M τ σ‖ * ‖thetaConstant M τ‖ ^ r
      ≤ μ ^ 4 ^ g * ‖transversalProduct M τ' fun s => e (σ (e'.symm s))‖ *
          (μ ^ r * ‖thetaConstant M τ'‖ ^ r) := by
        rw [hχ]; exact mul_le_mul_of_nonneg_left hθr (mul_nonneg hμ4 (norm_nonneg _))
    _ = μ ^ (frameDegree g * T) *
          (‖transversalProduct M τ' fun s => e (σ (e'.symm s))‖ * ‖thetaConstant M τ'‖ ^ r) := by
        rw [← hr, pow_add]; ring
    _ ≤ μ ^ (frameDegree g * T) * (max C 0 * ‖frameJacobian M τ'‖ ^ T) :=
        mul_le_mul_of_nonneg_left hmain hμk
    _ = max C 0 * (μ ^ frameDegree g * ‖frameJacobian M τ'‖) ^ T := by
        rw [pow_mul, mul_pow]; ring
    _ ≤ max C 0 * ‖frameJacobian M τ‖ ^ T := mul_le_mul_of_nonneg_left hWT hC0

end AbcNumberFields.ThetaHeights
