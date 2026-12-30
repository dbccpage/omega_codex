import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.WeakEquations

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinContourShiftIdentity
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem integrable_vertical_line_of_stripDecay {E : ℂ → ℂ} (hE : IsEntireGaussianDecay E) (σ : ℝ) : Integrable fun y : ℝ => E (σ + y * I) := by
  obtain ⟨C, hC⟩ := hE.2 σ σ
  have hg : Integrable fun y : ℝ => C * Real.exp (-(1 / 2) * y ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
  refine hg.mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact (hE.1.continuous.comp (by fun_prop)).aestronglyMeasurable
  · have := hC (σ + y * I) (by simp) (by simp)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at this
    convert this using 3; ring

theorem stripDecay_mul_const_mul_exp {E : ℂ → ℂ} (hE : IsEntireGaussianDecay E) (K : ℂ) (L : ℝ) : IsEntireGaussianDecay fun s => E s * (K * exp (s * L)) := by
  refine ⟨by have := hE.1; fun_prop, fun a b => ?_⟩
  obtain ⟨C, hC⟩ := hE.2 a b
  refine ⟨C * (‖K‖ * Real.exp ((|a| + |b|) * |L|)), fun s h1 h2 => ?_⟩
  have hs : |s.re| ≤ |a| + |b| := by
    rw [abs_le]; constructor
    · linarith [neg_abs_le a, abs_nonneg b]
    · linarith [le_abs_self b, abs_nonneg a]
  have he : ‖exp (s * L)‖ ≤ Real.exp ((|a| + |b|) * |L|) := by
    rw [norm_exp]; apply Real.exp_le_exp.2
    have : (s * (L : ℂ)).re = s.re * L := by simp
    rw [this]
    calc s.re * L ≤ |s.re * L| := le_abs_self _
      _ = |s.re| * |L| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  rw [norm_mul, norm_mul]
  calc ‖E s‖ * (‖K‖ * ‖exp (s * L)‖) ≤ (C * Real.exp (-s.im ^ 2 / 2)) * (‖K‖ * Real.exp ((|a| + |b|) * |L|)) :=
        mul_le_mul (hC s h1 h2) (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (by positivity)
          ((norm_nonneg _).trans (hC s h1 h2))
    _ = _ := by ring

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem side (hc : ModulusCharacterKernelRules) (hM : St_Mc) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (c : ℂ)
    (hci : ∀ (i : ℤ) (f : 𝕜ˣ → ℂ) (σ : ℝ),
      Continuous f → (∀ u t : 𝕜ˣ, ‖u.val‖ = 1 → f (u * t) = ch (i, 0) u * f t) → IUc μ (fun t => f t / ch (i, σ) t) →
      Integrable (fun y : ℝ => UnitsMellinTransform μ f (i, σ + y * I)) → ∀ t, c * f t = ∫ y : ℝ, UnitsMellinTransform μ f (i, σ + y * I) * ch (i, σ + y * I) t)
    {X : Type} [MeasurableSpace X] (α : Measure X) [SFinite α] (l : X → 𝕜ˣ) (u : X → ℂ) (k : 𝕜ˣ → ℂ) (i : ℤ)
    (E : ℂ → ℂ) (σ : ℝ) (hl : Measurable l) (hk : IsRapidDecayAtZeroAndInfinity k) (hw : ∀ w t : 𝕜ˣ, ‖w.val‖ = 1 → k (w * t) = ch (i, 0) w * k t)
    (hint : Integrable (fun x => u x * (md (l x).val ^ σ : ℝ)) α) (hE : IsEntireGaussianDecay E)
    (hEq : ∀ s : ℂ, s.re = σ → (∫ x, u x * ch (i, s) (l x) ∂α) * UnitsMellinTransform μ k (i, s) = E s) (a : 𝕜ˣ) :
    c * ∫ x, u x * k (a * l x) ∂α
      = ∫ y : ℝ, E (σ + y * I) * (ch (i, 0) a * exp ((σ + y * I) * (Real.log (md a.val) : ℝ))) := by
  obtain ⟨h1, -, h3⟩ := hM 𝕜 μ hμ X α l u k hl hk σ hint
  have hm : ∀ y : ℝ, UnitsMellinTransform μ (fun a => ∫ x, u x * k (a * l x) ∂α) (i, σ + y * I) = E (σ + y * I) := fun y => by
    rw [(h3 (i, σ + y * I) (by simp)).2, hEq _ (by simp)]
  have := hci i (fun a => ∫ x, u x * k (a * l x) ∂α) σ h1 ?_ (h3 (i, σ) (by simp)).1 ?_ a
  · rw [this]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hm]
    rw [(((hc 𝕜).2.2.2.1 (i, σ + y * I)).2.2 a a).2.2.2.2.2]
  · intro w t hwn
    simp only [mul_assoc, hw w _ hwn]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  · simp only [hm]; exact integrable_vertical_line_of_stripDecay hE σ

theorem main : ModulusCharacterKernelRules → St_sh → OneWeightMellinInversion → St_Mc → WeakEquationOfEntire := by
  intro hc hs hi hM 𝕜 _ _ _ μ hμ X Y _ _ α β _ _ l l' u v kL kR σ₀ i E hl hl' hkL hkR hw hu hv hE h1 h2 a
  obtain ⟨c, hc0, hci⟩ := hi 𝕜 μ hμ
  have e1 := side hc hM μ hμ c hci α l u kL i E (σ₀ + 1) hl hkL (fun w t h => (hw w t h).1) (hu _ (by linarith)) hE
    (fun s h => h1 s (by rw [h]; linarith)) a
  have e2 := side hc hM μ hμ c hci β l' v kR i E (-σ₀ - 1) hl' hkR (fun w t h => (hw w t h).2) (hv _ (by linarith)) hE
    (fun s h => h2 s (by rw [h]; linarith)) a
  have g := stripDecay_mul_const_mul_exp hE (ch (i, 0) a) (Real.log (md a.val))
  have e3 := hs _ g.1 g.2 (σ₀ + 1) (-σ₀ - 1)
  refine mul_left_cancel₀ hc0 ?_
  rw [e1, e2]; exact e3
end GeneralLinearForms.Proofs₂.MellinContourShiftIdentity
