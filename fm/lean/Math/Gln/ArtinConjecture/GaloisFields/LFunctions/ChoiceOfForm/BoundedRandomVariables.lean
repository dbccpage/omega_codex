import Mathlib
set_option autoImplicit false
open MeasureTheory Complex
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Pick

def IsBoundedMeasurable₂ {α : Type} [MeasurableSpace α] (f : α → ℂ) : Prop := Measurable f ∧ ∃ M, ∀ x, ‖f x‖ ≤ M

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

theorem IsBoundedMeasurable₂.int_pow [IsFiniteMeasure μ] {f : α → ℂ} (hf : IsBoundedMeasurable₂ f) (n : ℕ) : Integrable (fun x => ‖f x‖ ^ n) μ := by
  obtain ⟨hm, M, hM⟩ := hf
  refine Integrable.of_bound ((hm.norm.pow_const n).aestronglyMeasurable) (M ^ n) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM x) n

theorem integral_pow_eight_le {f : α → ℂ} {M : ℝ}
    (h : (∫ x, ‖f x‖ ^ (8 : ℝ) ∂μ) ^ (1 / (8 : ℝ)) ≤ M) : ∫ x, ‖f x‖ ^ 8 ∂μ ≤ M ^ 8 := by
  have e : ∀ x, ‖f x‖ ^ (8 : ℝ) = ‖f x‖ ^ 8 := fun x => by exact_mod_cast Real.rpow_natCast ‖f x‖ 8
  simp only [e] at h
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ 8 ∂μ := integral_nonneg fun x => by positivity
  have h1 : ((∫ x, ‖f x‖ ^ 8 ∂μ) ^ (1 / (8 : ℝ))) ^ 8 = ∫ x, ‖f x‖ ^ 8 ∂μ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  rw [← h1]
  exact pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h 8

theorem int2 [IsProbabilityMeasure μ] {f : α → ℂ} (hf : IsBoundedMeasurable₂ f) {M : ℝ} (hM : 0 < M)
    (h : ∫ x, ‖f x‖ ^ 8 ∂μ ≤ M ^ 8) : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ 2 * M ^ 2 := by
  have hp : ∀ x, ‖f x‖ ^ 2 ≤ M ^ 2 + ‖f x‖ ^ 8 / M ^ 6 := by
    intro x
    rcases le_total ‖f x‖ M with hx | hx
    · have := pow_le_pow_left₀ (norm_nonneg (f x)) hx 2
      have : 0 ≤ ‖f x‖ ^ 8 / M ^ 6 := by positivity
      linarith
    · have h6 := pow_le_pow_left₀ hM.le hx 6
      have : ‖f x‖ ^ 2 ≤ ‖f x‖ ^ 8 / M ^ 6 := by
        rw [le_div_iff₀ (by positivity)]
        calc ‖f x‖ ^ 2 * M ^ 6 ≤ ‖f x‖ ^ 2 * ‖f x‖ ^ 6 := mul_le_mul_of_nonneg_left h6 (by positivity)
          _ = ‖f x‖ ^ 8 := by ring
      have : 0 ≤ M ^ 2 := by positivity
      linarith
  have hi := (hf.int_pow (μ := μ) 8).div_const (M ^ 6)
  refine le_trans (integral_mono (hf.int_pow 2) ((integrable_const _).add hi) hp) ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hi, integral_const, integral_div]
  simp only [probReal_univ, one_smul]
  have : (∫ x, ‖f x‖ ^ 8 ∂μ) / M ^ 6 ≤ M ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith [show M ^ 2 * M ^ 6 = M ^ 8 by ring]
  linarith

theorem sqrt_integral_sq_le_card_sq_mul_pow_four [IsProbabilityMeasure μ] {ι : Type} (J : Finset ι) (p q : ι → α → ℂ) (hp : ∀ t ∈ J, IsBoundedMeasurable₂ (p t))
    (hq : ∀ t ∈ J, IsBoundedMeasurable₂ (q t)) {M : ℝ} (h8 : ∀ t ∈ J, ∫ x, ‖p t x‖ ^ 8 ∂μ ≤ M ^ 8 ∧ ∫ x, ‖q t x‖ ^ 8 ∂μ ≤ M ^ 8) :
    Real.sqrt (∫ x, ‖conj (∑ t ∈ J, p t x * conj (q t x)) * ∑ t ∈ J, p t x * conj (q t x)‖ ^ 2 ∂μ) ≤
      (J.card : ℝ) ^ 2 * M ^ 4 := by
  rw [Real.sqrt_le_left (by positivity)]
  have hpt : ∀ x, ‖conj (∑ t ∈ J, p t x * conj (q t x)) * ∑ t ∈ J, p t x * conj (q t x)‖ ^ 2 ≤
      (J.card : ℝ) ^ 3 * ∑ t ∈ J, (‖p t x‖ ^ 8 + ‖q t x‖ ^ 8) / 2 := by
    intro x
    rw [norm_mul, RCLike.norm_conj]
    have h1 : ‖∑ t ∈ J, p t x * conj (q t x)‖ ≤ ∑ t ∈ J, ‖p t x‖ * ‖q t x‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun t _ => by rw [norm_mul, RCLike.norm_conj])
    calc (‖∑ t ∈ J, p t x * conj (q t x)‖ * ‖∑ t ∈ J, p t x * conj (q t x)‖) ^ 2
        = ‖∑ t ∈ J, p t x * conj (q t x)‖ ^ 4 := by ring
      _ ≤ (∑ t ∈ J, ‖p t x‖ * ‖q t x‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h1 4
      _ ≤ (J.card : ℝ) ^ 3 * ∑ t ∈ J, (‖p t x‖ * ‖q t x‖) ^ 4 :=
        pow_sum_le_card_mul_sum_pow (fun t _ => by positivity) 3
      _ ≤ _ := by
        gcongr with t
        nlinarith [sq_nonneg (‖p t x‖ ^ 4 - ‖q t x‖ ^ 4)]
  have hi : ∀ t ∈ J, Integrable (fun x => (‖p t x‖ ^ 8 + ‖q t x‖ ^ 8) / 2) μ := fun t ht =>
    (((hp t ht).int_pow 8).add ((hq t ht).int_pow 8)).div_const 2
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) ((integrable_finset_sum J hi).const_mul _)
    (ae_of_all _ hpt)).trans ?_
  rw [integral_const_mul, integral_finset_sum J hi]
  have : ∀ t ∈ J, ∫ x, (‖p t x‖ ^ 8 + ‖q t x‖ ^ 8) / 2 ∂μ ≤ M ^ 8 := by
    intro t ht
    rw [integral_div, integral_add ((hp t ht).int_pow 8) ((hq t ht).int_pow 8)]
    linarith [(h8 t ht).1, (h8 t ht).2]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul J _ _ this) (by positivity)).trans (le_of_eq ?_)
  rw [nsmul_eq_mul]; ring

theorem hs {ι : Type} (J : Finset ι) (P : ι → ι → ℂ) (Q : ι → ℂ) (h : ∀ t ∈ J, ∀ t' ∈ J, P t' t = conj (P t t')) :
    ((∑ t ∈ J, ∑ t' ∈ J, ‖∑ s ∈ J, P t s * Q s * P s t'‖ ^ 2 : ℝ) : ℂ) =
      ∑ s ∈ J, ∑ s' ∈ J, conj (∑ t ∈ J, P s t * conj (P s' t)) * (∑ t ∈ J, P s t * conj (P s' t)) * Q s * conj (Q s') := by
  push_cast
  simp only [← Complex.mul_conj', map_sum, map_mul, Complex.conj_conj, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun t _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_congr rfl fun t _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' hs' => ?_
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun t' ht' => ?_
  rw [h s hs t ht, h s' hs' t ht, Complex.conj_conj]
  ring

end ArtinGaloisProofs.A6Pick
