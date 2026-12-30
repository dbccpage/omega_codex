import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EisensteinSeries
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.WeakEquations

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.StripBound₂
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanConverse

variable {𝕜 : Type} [RCLike 𝕜]

theorem kd_mul₂ {k k' : 𝕜ˣ → ℂ} (hk : IsRapidDecayAtZeroAndInfinity k) (hk' : IsRapidDecayAtZeroAndInfinity k') : IsRapidDecayAtZeroAndInfinity fun t => k t * k' t := by
  refine ⟨hk.1.mul hk'.1, fun σ => ?_⟩
  obtain ⟨C, hC⟩ := hk.2 σ
  obtain ⟨C', hC'⟩ := hk'.2 0
  refine ⟨C * C', fun t => ?_⟩
  have h2 := hC' t
  rw [Real.rpow_zero, mul_one] at h2
  rw [norm_mul]
  calc ‖k t‖ * ‖k' t‖ ≤ (C * md t.val ^ σ) * C' := mul_le_mul (hC t) h2 (norm_nonneg _) ((norm_nonneg _).trans (hC t))
    _ = _ := by ring

theorem kd_norm₂ {k : 𝕜ˣ → ℂ} (hk : IsRapidDecayAtZeroAndInfinity k) : IsRapidDecayAtZeroAndInfinity fun t => ((‖k t‖ : ℝ) : ℂ) :=
  ⟨Complex.continuous_ofReal.comp hk.1.norm, fun σ => by
    obtain ⟨C, hC⟩ := hk.2 σ
    exact ⟨C, fun t => by rw [Complex.norm_real, norm_norm]; exact hC t⟩⟩

def IsDominatedOnStrip (R : ℝ) (F : ℂ → 𝕜ˣ → ℂ) : Prop := ∃ P : 𝕜ˣ → ℝ, (∀ t, 0 ≤ P t) ∧ IsRapidDecayAtZeroAndInfinity (fun t => (P t : ℂ)) ∧ ∀ z : ℂ, |z.re| ≤ R → ∀ t, ‖F z t‖ ≤ P t

theorem dm_const_of_kd (R : ℝ) {k : 𝕜ˣ → ℂ} (hk : IsRapidDecayAtZeroAndInfinity k) : IsDominatedOnStrip R fun _ => k :=
  ⟨fun t => ‖k t‖, fun _ => norm_nonneg _, kd_norm₂ hk, fun _ _ _ => le_rfl⟩

theorem pw {m : ℝ} (hm : 0 < m) {a R : ℝ} (h : |a| ≤ R) (ρ : ℝ) : (m ^ (ρ - a))⁻¹ ≤ (m ^ (ρ - R))⁻¹ + (m ^ (ρ + R))⁻¹ := by
  rw [← Real.rpow_neg hm.le, ← Real.rpow_neg hm.le, ← Real.rpow_neg hm.le]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_total 1 m with h3 | h3
  · have := Real.rpow_le_rpow_of_exponent_le h3 (show -(ρ - a) ≤ -(ρ - R) by linarith)
    have := Real.rpow_nonneg hm.le (-(ρ + R))
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hm h3 (show -(ρ + R) ≤ -(ρ - a) by linarith)
    have := Real.rpow_nonneg hm.le (-(ρ - R))
    linarith

theorem dominated_div_character (hch : ModulusCharacterKernelRules) (R : ℝ) {ka : 𝕜ˣ → ℂ} (hk : IsRapidDecayAtZeroAndInfinity ka) (x : CharacterEntry) : IsDominatedOnStrip R fun z t => ka t / ch (x.1, x.2 + -z) t := by
  obtain ⟨-, hpos, -, hc, -, -, -, hK⟩ := hch 𝕜
  have k1 := kd_norm₂ ((hK ka hk).2.1 (0, ((x.2.re - R : ℝ) : ℂ)))
  have k2 := kd_norm₂ ((hK ka hk).2.1 (0, ((x.2.re + R : ℝ) : ℂ)))
  refine ⟨fun t => ‖ka t / ch (0, ((x.2.re - R : ℝ) : ℂ)) t‖ + ‖ka t / ch (0, ((x.2.re + R : ℝ) : ℂ)) t‖, fun t => by positivity, ?_, fun z hz t => ?_⟩
  · have := (hK _ k1).2.2.2.2 _ k2
    simpa only [Complex.ofReal_add] using this
  · have n : ∀ y : CharacterEntry, ‖ch y t‖ = md t.val ^ y.2.re := fun y => ((hc y).2.2 t t).2.2.2.2.1
    show _ ≤ ‖ka t / ch (0, ((x.2.re - R : ℝ) : ℂ)) t‖ + ‖ka t / ch (0, ((x.2.re + R : ℝ) : ℂ)) t‖
    rw [norm_div, norm_div, norm_div, n, n, n]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← mul_add, ← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (pw (hpos _ t.ne_zero) hz _) (norm_nonneg _)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)

theorem dm_cvU (hch : ModulusCharacterKernelRules) (hcv : UnitsConvolutionRules) (hμ : μ.IsAddHaarMeasure) (R : ℝ) {K F : ℂ → 𝕜ˣ → ℂ} (hK : IsDominatedOnStrip R K) (hF : IsDominatedOnStrip R F) : IsDominatedOnStrip R fun z => cvU μ (K z) (F z) := by
  obtain ⟨Q, Q0, Qk, Qb⟩ := hK
  obtain ⟨P, P0, Pk, Pb⟩ := hF
  obtain ⟨-, hpos, -, -, -, -, -, hKD⟩ := hch 𝕜
  refine ⟨fun t => ‖cvU μ (fun t => (Q t : ℂ)) (fun t => (P t : ℂ)) t‖, fun _ => norm_nonneg _, kd_norm₂ (hcv 𝕜 μ hμ _ _ Qk Pk).2.1, fun z hz t => ?_⟩
  have hi : IUc μ fun u => (Q u : ℂ) * (P (t / u) : ℂ) := (hcv 𝕜 μ hμ _ _ (kd_mul₂ Qk ((hKD _ Pk).2.2.2.1 t)) Qk).1
  unfold IUc at hi
  set c : 𝕜 → ℂ := fun s => (if h : s = 0 then 0 else (Q (Units.mk0 s h) : ℂ) * (P (t / Units.mk0 s h) : ℂ)) / md s with hc
  have hcr : ∀ s, c s = ((‖c s‖ : ℝ) : ℂ) := fun s => by
    by_cases h : s = 0
    · simp [hc, h]
    · have e : c s = ((Q (Units.mk0 s h) * P (t / Units.mk0 s h) / md s : ℝ) : ℂ) := by simp [hc, h]
      rw [e, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg (Q0 _) (P0 _)) (hpos s h).le)]
  have e1 : cvU μ (fun t => (Q t : ℂ)) (fun t => (P t : ℂ)) t = ((∫ s, ‖c s‖ ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    show ∫ s, c s ∂μ = _
    exact integral_congr_ae (Eventually.of_forall hcr)
  show ‖cvU μ (K z) (F z) t‖ ≤ ‖cvU μ (fun t => (Q t : ℂ)) (fun t => (P t : ℂ)) t‖
  rw [e1, Complex.norm_real]
  refine le_trans ?_ (le_abs_self _)
  refine norm_integral_le_of_norm_le hi.norm (Eventually.of_forall fun s => ?_)
  by_cases h : s = 0
  · simp [hc, h]
  · simp only [hc, dif_neg h, norm_div, norm_mul, Complex.norm_real]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul ((Qb z hz _).trans (le_abs_self _)) ((Pb z hz _).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)

end GeneralLinearForms.Proofs₂.StripBound₂
