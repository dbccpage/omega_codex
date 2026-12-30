import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.KernelIntegrability

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformFubini
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.CharacterPolarCoordinates

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [BorelSpace 𝕜ˣ]
  {X : Type} [MeasurableSpace X] {α : Measure X} {l : X → 𝕜ˣ} {u : X → ℂ} {k : 𝕜ˣ → ℂ} {σ : ℝ}

lemma md_pos (t : 𝕜ˣ) : 0 < md t.val := by
  unfold md; exact pow_pos (norm_pos_iff.2 t.ne_zero) _

lemma modulus_units_mul (a b : 𝕜ˣ) : md (a * b).val = md a.val * md b.val := by
  unfold md; rw [Units.val_mul, norm_mul, mul_pow]

lemma continuous_modulus_units : Continuous (fun t : 𝕜ˣ => md t.val) := by
  unfold md; exact (continuous_norm.comp Units.continuous_val).pow _

lemma continuous_modulus_units_rpow (σ : ℝ) : Continuous (fun t : 𝕜ˣ => md t.val ^ σ) :=
  continuous_modulus_units.rpow_const (fun t => Or.inl (md_pos t).ne')

lemma w_meas (hl : Measurable l) (σ : ℝ) : Measurable (fun x => ((md (l x).val ^ σ : ℝ) : ℂ)) :=
  (Complex.continuous_ofReal.comp (continuous_modulus_units_rpow σ)).measurable.comp hl

lemma u_meas (hl : Measurable l) (hi : Integrable (fun x => u x * (md (l x).val ^ σ : ℝ)) α) : AEStronglyMeasurable u α := by
  have h := hi.1.mul (w_meas hl σ).inv.aestronglyMeasurable
  refine h.congr (ae_of_all _ fun x => ?_)
  have : ((md (l x).val ^ σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos (md_pos _) σ).ne'
  simp only [Pi.mul_apply, Pi.inv_apply]
  field_simp

lemma f_meas (hl : Measurable l) (hk : Continuous k) (hu : AEStronglyMeasurable u α) (a : 𝕜ˣ) :
    AEStronglyMeasurable (fun x => u x * k (a * l x)) α :=
  hu.mul (hk.measurable.comp (hl.const_mul a)).aestronglyMeasurable

lemma bd {C : ℝ} (hC : ∀ t, ‖k t‖ ≤ C * md t.val ^ σ) (a : 𝕜ˣ) (x : X) :
    ‖u x * k (a * l x)‖ ≤ C * md a.val ^ σ * ‖u x * (md (l x).val ^ σ : ℝ)‖ := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (md_pos _) σ)]
  calc ‖u x‖ * ‖k (a * l x)‖ ≤ ‖u x‖ * (C * md (a * l x).val ^ σ) := mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    _ = _ := by rw [modulus_units_mul, Real.mul_rpow (md_pos _).le (md_pos _).le]; ring

lemma part2 (hi : Integrable (fun x => u x * (md (l x).val ^ σ : ℝ)) α) {C : ℝ} (hC : ∀ t, ‖k t‖ ≤ C * md t.val ^ σ) :
    ∃ C', ∀ a : 𝕜ˣ, ‖∫ x, u x * k (a * l x) ∂α‖ ≤ C' * md a.val ^ σ := by
  refine ⟨C * ∫ x, ‖u x * (md (l x).val ^ σ : ℝ)‖ ∂α, fun a => ?_⟩
  have h := norm_integral_le_of_norm_le (hi.norm.const_mul (C * md a.val ^ σ)) (ae_of_all _ (bd (u := u) (l := l) hC a))
  rw [integral_const_mul] at h
  linarith

lemma Cnn {C : ℝ} (hC : ∀ t : 𝕜ˣ, ‖k t‖ ≤ C * md t.val ^ σ) : 0 ≤ C := by
  have h := (norm_nonneg _).trans (hC 1)
  have : md (1 : 𝕜ˣ).val = 1 := by simp [md]
  rw [this, Real.one_rpow, mul_one] at h
  exact h

lemma part1 (hl : Measurable l) (hk : Continuous k) (hi : Integrable (fun x => u x * (md (l x).val ^ σ : ℝ)) α) {C : ℝ}
    (hC : ∀ t, ‖k t‖ ≤ C * md t.val ^ σ) : Continuous (fun a : 𝕜ˣ => ∫ x, u x * k (a * l x) ∂α) := by
  rw [continuous_iff_continuousAt]
  intro a0
  refine continuousAt_of_dominated (bound := fun x => C * (md a0.val ^ σ + 1) * ‖u x * (md (l x).val ^ σ : ℝ)‖)
    (Eventually.of_forall fun a => f_meas hl hk (u_meas hl hi) a) ?_ (hi.norm.const_mul _) (ae_of_all _ fun x => ?_)
  · have h1 : ∀ᶠ a : 𝕜ˣ in 𝓝 a0, md a.val ^ σ < md a0.val ^ σ + 1 :=
      (continuous_modulus_units_rpow σ).continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [h1] with a ha
    refine ae_of_all _ fun x => (bd hC a x).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha.le (Cnn hC)) (norm_nonneg _)
  · exact (continuous_const.mul (hk.comp (continuous_id.mul continuous_const))).continuousAt

end GeneralLinearForms.Proofs₂.MellinTransformFubini
