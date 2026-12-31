import Mathlib

namespace Grand.Entry

open MeasureTheory Set Real

structure HasTotal (g : ℝ → ℝ) (a T : ℝ) : Prop where
  integrable : Integrable fun t => g t - a * (Iic 0).indicator 1 t
  eq : ∫ t, (g t - a * (Iic 0).indicator 1 t) = T

variable {g g' : ℝ → ℝ} {a a' T T' τ τ' z K K' : ℝ}

theorem hasTotal_integral (h : Integrable g) : HasTotal g 0 (∫ t, g t) := ⟨by simpa, by simp⟩

namespace HasTotal

theorem congr (h : HasTotal g a T) (e : ∀ t, g t = g' t) (ea : a = a') (eT : T = T') : HasTotal g' a' T' := funext e ▸ ea ▸ eT ▸ h

theorem add (h : HasTotal g a T) (h' : HasTotal g' a' T') : HasTotal (fun t => g t + g' t) (a + a') (T + T') := by
  constructor <;> simp only [add_mul, add_sub_add_comm]
  · exact h.1.add h'.1
  · rw [integral_add h.1 h'.1, h.2, h'.2]

theorem mul (h : HasTotal g a T) (K : ℝ) : HasTotal (fun t => K * g t) (K * a) (K * T) := by
  constructor <;> simp only [mul_assoc, ← mul_sub]
  · exact h.1.const_mul K
  · rw [integral_const_mul, h.2]

theorem sub (h : HasTotal g a T) (h' : HasTotal g' a' T') : HasTotal (fun t => g t - g' t) (a - a') (T - T') :=
  (h.add (h'.mul (-1))).congr (fun _ => by ring) (by ring) (by ring)

theorem sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ} {a T : ι → ℝ} (h : ∀ i, HasTotal (g i) (a i) (T i)) :
    HasTotal (fun t => ∑ i ∈ s, g i t) (∑ i ∈ s, a i) (∑ i ∈ s, T i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasTotal_integral (g := fun _ => 0) (by simp)
  | cons i s hi ih => simpa only [Finset.sum_cons] using (h i).add ih

theorem mono (h : HasTotal g a T) (h' : HasTotal g' a' T') (e : a = a') (l : ∀ t, g t ≤ g' t) : T ≤ T' :=
  h.2 ▸ h'.2 ▸ integral_mono h.1 h'.1 fun t => by simpa [e] using l t

end HasTotal

theorem hasTotal_step (τ : ℝ) : HasTotal ((Iic τ).indicator 1) 1 τ := by
  have z : HasTotal ((Iic 0).indicator 1) 1 0 := ⟨by simp, by simp⟩
  have i {a b : ℝ} (l : a ≤ b) : HasTotal (fun t => (Iic b).indicator 1 t - (Iic a).indicator 1 t) 0 (b - a) :=
    (hasTotal_integral ((integrable_indicator_iff (measurableSet_Ioc (a := a) (b := b))).2 (integrableOn_const (C := (1 : ℝ)) (by simp)))).congr
      (fun t => by simp only [indicator, mem_Ioc, mem_Iic, Pi.one_apply]; grind) rfl (by simp [l])
  rcases le_total 0 τ with l | l
  · exact (z.add (i l)).congr (by simp) (by simp) (by simp)
  · exact (z.sub (i l)).congr (by simp) (by simp) (by simp)

theorem hasTotal_split (i : IntegrableOn (fun t => g t - a) (Iic τ)) (i' : IntegrableOn g (Ioi τ)) :
    HasTotal g a (a * τ + (∫ t in Iic τ, (g t - a)) + ∫ t in Ioi τ, g t) :=
  ((((hasTotal_step τ).mul a).add (hasTotal_integral (i.integrable_indicator measurableSet_Iic))).add
    (hasTotal_integral (i'.integrable_indicator measurableSet_Ioi))).congr
    (fun t => by simp only [indicator, mem_Ioi, mem_Iic, Pi.one_apply]; grind) (by simp) (by simp [integral_indicator])

theorem HasTotal.comp (h : HasTotal g a T) (hz : 0 < z) (τ : ℝ) : HasTotal (fun t => g ((t - τ) / z)) a (a * τ + z * T) := by
  refine (((hasTotal_step τ).mul a).add (hasTotal_integral ((h.1.comp_div hz.ne').comp_sub_right τ))).congr (fun t => ?_) (by simp) ?_
  · simp [indicator, div_le_iff₀ hz]
  · rw [integral_sub_right_eq_self fun t => g (t / z) - a * (Iic 0).indicator 1 (t / z),
      Measure.integral_comp_div fun t => g t - a * (Iic 0).indicator 1 t, h.2, abs_of_pos hz, smul_eq_mul]

theorem hasTotal_peak (hz : 0 < z) (τ : ℝ) : HasTotal (fun t => exp (-|t - τ| / z)) 0 (2 * z) := by
  have e : EqOn exp (fun t => exp (-|t|) - 0) (Iic 0) := fun t h => by simp [abs_of_nonpos (mem_Iic.1 h)]
  have e' : EqOn (fun t => exp (-t)) (fun t => exp (-|t|)) (Ioi 0) := fun t h => by simp [abs_of_pos (mem_Ioi.1 h)]
  refine ((hasTotal_split ((integrableOn_exp_Iic 0).congr_fun e measurableSet_Iic)
    ((integrableOn_exp_neg_Ioi 0).congr_fun e' measurableSet_Ioi)).comp hz τ).congr (fun t => by rw [abs_div, abs_of_pos hz, neg_div]) rfl ?_
  rw [← setIntegral_congr_fun measurableSet_Iic e, ← setIntegral_congr_fun measurableSet_Ioi e', integral_exp_Iic_zero, integral_exp_neg_Ioi_zero]
  ring

theorem peak_of_le {t : ℝ} (h : t ≤ τ) : exp (-|t - τ| / z) = exp ((t - τ) / z) := by rw [abs_of_nonpos (sub_nonpos.2 h), neg_neg]

theorem peak_of_ge {t : ℝ} (h : τ ≤ t) : exp (-|t - τ| / z) = exp ((τ - t) / z) := by rw [abs_of_nonneg (sub_nonneg.2 h), neg_sub]

theorem exists_hasTotal (m : Continuous g) (h : ∀ t ≤ 0, |g t - a| ≤ K * exp t) (h' : ∀ t > 0, |g t| ≤ K' * exp (-t)) : ∃ T, HasTotal g a T :=
  ⟨_, hasTotal_split (((integrableOn_exp_Iic 0).const_mul K).mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Iic h))
    (((integrableOn_exp_neg_Ioi 0).const_mul K').mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi h'))⟩

theorem HasTotal.le_add (h : HasTotal g a T) (h' : HasTotal g' a T') (hz : 0 < z) (l : τ ≤ τ') (hK : 0 ≤ K')
    (before : ∀ t ≤ τ, g t ≤ g' t + K * exp ((t - τ) / z))
    (after : ∀ t > τ, g t ≤ g' t + K * exp ((τ - t) / z) + K' * min 1 (exp ((τ' - t) / z))) :
    T ≤ T' + K * (2 * z) + K' * (τ' - τ + 2 * z) := by
  refine h.mono ((h'.add ((hasTotal_peak hz τ).mul K)).add ((((hasTotal_step τ').sub (hasTotal_step τ)).add (hasTotal_peak hz τ')).mul K'))
    (by simp) fun t => ?_
  rcases le_or_gt t τ with ht | ht
  · rw [peak_of_le ht]
    exact le_add_of_le_of_nonneg (before t ht) (mul_nonneg hK (by simp [ht, ht.trans l, exp_nonneg]))
  · rw [peak_of_ge ht.le]
    refine (after t ht).trans ?_
    gcongr _ + K' * ?_
    rcases le_or_gt t τ' with ht' | ht'
    · simp [ht, ht', exp_nonneg]
    · simp [ht, ht', peak_of_ge ht'.le]

theorem HasTotal.le (h : HasTotal g a T) (h' : HasTotal g' a T') (hz : 0 < z) (before : ∀ t ≤ τ, g t ≤ g' t + K * exp ((t - τ) / z))
    (after : ∀ t > τ, g t ≤ g' t + K * exp ((τ - t) / z)) : T ≤ T' + K * (2 * z) := by
  simpa using h.le_add h' hz le_rfl le_rfl before (by simpa using after)

theorem HasTotal.le_peak (h : HasTotal g a T) (h' : HasTotal g' a T') (hz : 0 < z) (l : ∀ t, g t ≤ g' t + K * exp (-|t - τ| / z)) :
    T ≤ T' + K * (2 * z) := h.mono (h'.add ((hasTotal_peak hz τ).mul K)) (by simp) l

end Grand.Entry
