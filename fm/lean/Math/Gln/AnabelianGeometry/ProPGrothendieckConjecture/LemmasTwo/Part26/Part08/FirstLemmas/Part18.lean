import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part17

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Polynomial IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

section
variable {p : ℕ} [Fact p.Prime] {B : Type} [Field B] [Algebra (Qb p) B] {ν : AbsoluteValue B ℝ}
variable {β α : Qb p} {M : ℕ} {l : List (Qb p)}

theorem val_normalizedFactorProd_lt_of_inv_norm_lt (h : NormalizedValueCondition p ν) (hβ0 : β ≠ 0) (hβ : ‖β‖ < 1) (hM : 1 ≤ M) (hα : ‖α‖ ≤ 1) {x : B} (hx : ‖β‖⁻¹ < ν x) :
    ν (normalizedFactorProd x l) < ‖β‖ ^ M * ν (x - algebraMap _ B α) ^ (l.length + M) := by
  have hp : 0 < ‖β‖ := norm_pos_iff.2 hβ0
  have h1 : 1 < ν x := lt_trans ((one_lt_inv₀ hp).2 hβ) hx
  have e1 : ν (x - algebraMap _ B α) = ν x := by
    rw [sub_eq_neg_add, h6_max h (by rw [ν.map_neg, h.2]; linarith)]
  have h2 := val_normalizedFactorProd_le_pow h h1.le le_rfl l
  have h3 : 1 < ‖β‖ * ν x := by
    have := mul_lt_mul_of_pos_left hx hp
    rwa [mul_inv_cancel₀ hp.ne'] at this
  have h0 : 0 < ν x := by linarith
  rw [e1]
  calc ν (normalizedFactorProd x l) ≤ 1 * ν x ^ l.length := by rw [one_mul]; exact h2
    _ < (‖β‖ * ν x) ^ M * ν x ^ l.length :=
      mul_lt_mul_of_pos_right (one_lt_pow₀ h3 (by omega)) (pow_pos h0 _)
    _ = ‖β‖ ^ M * ν x ^ (l.length + M) := by rw [mul_pow, pow_add]; ring

theorem norm_pow_le_max_val_normalizedFactorProd (h : NormalizedValueCondition p ν) (hβ : ‖β‖ < 1) (hα : ‖α‖ ≤ 1) (hl : ∀ z ∈ l, 1 ≤ ‖α - z‖) (x : B) (K : ℕ) :
    ‖β‖ ^ M ≤ max (ν (normalizedFactorProd x l)) (‖β‖ ^ M * ν (x - algebraMap _ B α) ^ K) := by
  by_cases hx : ν (x - algebraMap _ B α) < 1
  · refine le_max_of_le_left ?_
    rw [val_normalizedFactorProd_eq_one l fun z hz => val_normalizedFactor_eq_one h hα (hl z hz) hx]
    exact pow_le_one₀ (norm_nonneg _) hβ.le
  · refine le_max_of_le_right ?_
    exact le_mul_of_one_le_right (pow_nonneg (norm_nonneg _) _) (one_le_pow₀ (not_lt.1 hx))

theorem val_mul_sub_eq_max_of_liesOverDiscBoundary {y : B} (hw : LiesOverDiscBoundary p ν y) (a b : Qb p) :
    ν (y * algebraMap _ B a - algebraMap _ B b) = max ‖a‖ ‖b‖ := by
  by_cases ha : a = 0
  · rw [ha, map_zero, mul_zero, zero_sub, ν.map_neg, hw.1.2, norm_zero, max_eq_right (norm_nonneg _)]
  · have e : y * algebraMap _ B a - algebraMap _ B b = algebraMap _ B a * (y - algebraMap _ B (b / a)) := by
      rw [map_div₀]
      have : algebraMap (Qb p) B a ≠ 0 := by simpa using ha
      field_simp
    have hp : 0 < ‖a‖ := norm_pos_iff.2 ha
    rw [e, map_mul, hw.1.2, hw.2, norm_div, mul_max_of_nonneg _ _ hp.le, mul_one, mul_div_cancel₀ _ hp.ne']

theorem normalizedFactorProd_algebraMap (c : Qb p) (l : List (Qb p)) : normalizedFactorProd (algebraMap _ B c) l = algebraMap _ B (eval c (listPolynomial l)) := by
  rw [← aeval_listPolynomial, aeval_algebraMap_apply, coe_aeval_eq_eval]

theorem abs_le_and_le_abs_sub_of_gs (hβ0 : β ≠ 0) (hβ : ‖β‖ < 1) (hM : 1 ≤ M) (hα : ‖α‖ ≤ 1) (hl : ∀ z ∈ l, 1 ≤ ‖α - z‖) {x y : B}
    (hy : y * normalizedFactorProd x l = algebraMap _ B (β ^ M) * (x - algebraMap _ B α) ^ (l.length + M)) (hw : LiesOverDiscBoundary p ν y) :
    ν x ≤ ‖β‖⁻¹ ∧ ∀ c : Qb p, ‖β‖ ^ M / ((‖β‖⁻¹) ^ (l.length + M) * (‖β‖⁻¹) ^ l.length) ≤ ν (x - algebraMap _ B c) := by
  have h := hw.1
  have hp : 0 < ‖β‖ := norm_pos_iff.2 hβ0
  have hR : 1 ≤ ‖β‖⁻¹ := ((one_lt_inv₀ hp).2 hβ).le
  have hR0 : 0 < ‖β‖⁻¹ := by linarith
  have hy1 : ν y = 1 := valuation_gaussParameter_eq_one hw
  have hG : ν (normalizedFactorProd x l) = ‖β‖ ^ M * ν (x - algebraMap _ B α) ^ (l.length + M) := by
    have := congrArg ν hy
    rwa [map_mul, hy1, one_mul, map_mul, h.2, norm_pow, map_pow] at this
  have hx : ν x ≤ ‖β‖⁻¹ := by
    by_contra hc
    exact absurd hG (val_normalizedFactorProd_lt_of_inv_norm_lt h hβ0 hβ hM hα (not_le.1 hc)).ne
  refine ⟨hx, fun c => ?_⟩
  have he : 0 < ‖β‖ ^ M := pow_pos hp M
  have hD : 0 < (‖β‖⁻¹) ^ (l.length + M) * (‖β‖⁻¹) ^ l.length := mul_pos (pow_pos hR0 _) (pow_pos hR0 _)
  have hD1 : 1 ≤ (‖β‖⁻¹) ^ (l.length + M) * (‖β‖⁻¹) ^ l.length := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) (one_le_pow₀ hR)
  have hsm : ‖β‖ ^ M / ((‖β‖⁻¹) ^ (l.length + M) * (‖β‖⁻¹) ^ l.length) ≤ 1 := by
    rw [div_le_one hD]
    exact (pow_le_one₀ hp.le hβ.le).trans hD1
  by_cases hc : ‖c‖ ≤ ‖β‖⁻¹
  · have hGx : ‖β‖ ^ M ≤ ν (normalizedFactorProd x l) := by
      have := norm_pow_le_max_val_normalizedFactorProd (M := M) h hβ hα hl x (l.length + M)
      rwa [← hG, max_self] at this
    set x0 : B := algebraMap _ B c with hx0
    have hx0R : ν x0 ≤ ‖β‖⁻¹ := by rw [hx0, h.2]; exact hc
    have hαR : ν (algebraMap _ B α) ≤ ‖β‖⁻¹ := by rw [h.2]; linarith
    have e0 : algebraMap _ B (β ^ M) * (x0 - algebraMap _ B α) ^ (l.length + M)
        = algebraMap _ B (β ^ M * (c - α) ^ (l.length + M)) := by
      rw [hx0, map_mul, map_pow (algebraMap (Qb p) B) (c - α), map_sub]
    have hT : ν (normalizedFactorProd x l * (y * normalizedFactorProd x0 l - algebraMap _ B (β ^ M) * (x0 - algebraMap _ B α) ^ (l.length + M)))
        = ν (normalizedFactorProd x l) * max (ν (normalizedFactorProd x0 l)) (‖β‖ ^ M * ν (x0 - algebraMap _ B α) ^ (l.length + M)) := by
      rw [map_mul, e0, hx0, normalizedFactorProd_algebraMap, val_mul_sub_eq_max_of_liesOverDiscBoundary hw, h.2, ← map_sub, h.2, norm_mul, norm_pow, norm_pow]
    have hlow : ‖β‖ ^ M * ‖β‖ ^ M
        ≤ ν (normalizedFactorProd x l * (y * normalizedFactorProd x0 l - algebraMap _ B (β ^ M) * (x0 - algebraMap _ B α) ^ (l.length + M))) := by
      rw [hT]
      exact mul_le_mul hGx (norm_pow_le_max_val_normalizedFactorProd h hβ hα hl x0 _) he.le (ν.nonneg _)
    have eT : normalizedFactorProd x l * (y * normalizedFactorProd x0 l - algebraMap _ B (β ^ M) * (x0 - algebraMap _ B α) ^ (l.length + M))
        = algebraMap _ B (β ^ M) * (((x - algebraMap _ B α) ^ (l.length + M) - (x0 - algebraMap _ B α) ^ (l.length + M)) * normalizedFactorProd x0 l
          - (x0 - algebraMap _ B α) ^ (l.length + M) * (normalizedFactorProd x l - normalizedFactorProd x0 l)) := by
      linear_combination (normalizedFactorProd x0 l) * hy
    have hs := ν.nonneg (x - x0)
    have u1 : ν ((x - algebraMap _ B α) ^ (l.length + M) - (x0 - algebraMap _ B α) ^ (l.length + M))
        ≤ ν (x - x0) * (‖β‖⁻¹) ^ (l.length + M) := by
      have := val_pow_sub_pow_le_mul_pow h hR ((h6_sub h _ _).trans (max_le hx hαR)) ((h6_sub h _ _).trans (max_le hx0R hαR)) (l.length + M)
      rwa [sub_sub_sub_cancel_right] at this
    have u2 : ν (normalizedFactorProd x l - normalizedFactorProd x0 l) ≤ ν (x - x0) * (‖β‖⁻¹) ^ l.length := by
      have := h6_lip h hR hx hx0R (listPolynomial l) (h6I_g l)
      rw [aeval_listPolynomial, aeval_listPolynomial, one_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (natDegree_listPolynomial_le l)) hs)
    have u3 : ν ((x0 - algebraMap _ B α) ^ (l.length + M)) ≤ (‖β‖⁻¹) ^ (l.length + M) := by
      rw [map_pow]
      exact pow_le_pow_left₀ (ν.nonneg _) ((h6_sub h _ _).trans (max_le hx0R hαR)) _
    have hup : ν (normalizedFactorProd x l * (y * normalizedFactorProd x0 l - algebraMap _ B (β ^ M) * (x0 - algebraMap _ B α) ^ (l.length + M)))
        ≤ ‖β‖ ^ M * (ν (x - x0) * ((‖β‖⁻¹) ^ (l.length + M) * (‖β‖⁻¹) ^ l.length)) := by
      rw [eT, map_mul, h.2, norm_pow]
      refine mul_le_mul_of_nonneg_left ((h6_sub h _ _).trans (max_le ?_ ?_)) he.le
      · rw [map_mul, ← mul_assoc]
        exact mul_le_mul u1 (val_normalizedFactorProd_le_pow h hR hx0R l) (ν.nonneg _) (mul_nonneg hs (pow_nonneg hR0.le _))
      · rw [map_mul]
        calc ν ((x0 - algebraMap _ B α) ^ (l.length + M)) * ν (normalizedFactorProd x l - normalizedFactorProd x0 l)
            ≤ (‖β‖⁻¹) ^ (l.length + M) * (ν (x - x0) * (‖β‖⁻¹) ^ l.length) :=
              mul_le_mul u3 u2 (ν.nonneg _) (pow_nonneg hR0.le _)
          _ = ν (x - x0) * ((‖β‖⁻¹) ^ (l.length + M) * (‖β‖⁻¹) ^ l.length) := by ring
    have hfin := le_of_mul_le_mul_left (hlow.trans hup) he
    rw [div_le_iff₀ hD]
    exact hfin
  · have hc' : ν x < ‖c‖ := lt_of_le_of_lt hx (not_le.1 hc)
    rw [abs_sub_eq_norm_of_lt h hc']
    linarith [not_le.1 hc]

end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
