import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.ComplexAnalysis.MellinTransform

open Complex MeasureTheory Filter
open scoped ENNReal Topology
open GeneralLinearForms.ConverseTheoremPreliminaries

namespace GeneralLinearForms.Proofs₂.MellinInversionPair

theorem main : EntireBoundedOffStripIsConstant → FourierLaplaceUniqueness → MellinInversionIdentity := by
  intro hpl hfu X _ μ l u v E σ a b hl hE H
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = max σ 0 + 1 := ⟨_, rfl⟩
  have hτσ : σ < τ := by rw [hτ]; linarith [le_max_left σ 0]
  have hτ0 : 0 < τ := by rw [hτ]; linarith [le_max_right σ 0]
  obtain ⟨S, hSd⟩ : ∃ S : Set X, S = {x | 0 ≤ l x} := ⟨_, rfl⟩
  have hS : MeasurableSet S := by rw [hSd]; exact measurableSet_le measurable_const hl
  have hp : ∀ᵐ x ∂μ.restrict S, 0 ≤ l x := by
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [hSd] at hx; exact hx
  have hn : ∀ᵐ x ∂μ.restrict Sᶜ, l x < 0 := by
    filter_upwards [ae_restrict_mem hS.compl] with x hx
    rw [hSd] at hx; simpa using hx
  have Hu : ∀ s : ℂ, σ < s.re → Integrable (fun x => u x * exp (s * l x)) μ ∧ ExponentialIntegralTransform μ u l s = E s :=
    fun s hs => ⟨(H s hs).1, (H s hs).2.2.1⟩
  have Hv : ∀ s : ℂ, s.re < -σ →
      Integrable (fun x => v x * exp (s * l x)) μ ∧ ExponentialIntegralTransform μ v l s = E s := by
    intro s hs
    have h1 := H (-s) (by simp only [neg_re]; linarith)
    simp only [neg_neg] at h1
    exact ⟨h1.2.1, h1.2.2.2⟩
  have uP : ∀ c : ℝ, Integrable (fun x => u x * exp ((c : ℂ) * l x)) (μ.restrict S) := by
    intro c
    refine (bd hl (max c τ) c ((Hu ((max c τ : ℝ) : ℂ) ?_).1.restrict) ?_).1
    · simp only [ofReal_re]; exact lt_of_lt_of_le hτσ (le_max_right _ _)
    · filter_upwards [hp] with x hx
      simp only [ofReal_re]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  have vN : ∀ c : ℝ, Integrable (fun x => v x * exp ((c : ℂ) * l x)) (μ.restrict Sᶜ) := by
    intro c
    refine (bd hl (min c (-τ)) c ((Hv ((min c (-τ) : ℝ) : ℂ) ?_).1.restrict) ?_).1
    · simp only [ofReal_re]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · filter_upwards [hn] with x hx
      simp only [ofReal_re]; exact mul_le_mul_of_nonpos_right (min_le_left _ _) hx.le
  have bP : ∀ (A : ℝ) (s : ℂ), s.re ≤ A → Integrable (fun x => u x * exp (s * l x)) (μ.restrict S) ∧
      ‖ExponentialIntegralTransform (μ.restrict S) u l s‖ ≤ ∫ x, ‖u x * exp ((A : ℂ) * l x)‖ ∂μ.restrict S :=
    fun A s hs => bd hl A s (uP A) (by
      filter_upwards [hp] with x hx; exact mul_le_mul_of_nonneg_right hs hx)
  have bQ : ∀ (A : ℝ) (s : ℂ), A ≤ s.re → Integrable (fun x => v x * exp (s * l x)) (μ.restrict Sᶜ) ∧
      ‖ExponentialIntegralTransform (μ.restrict Sᶜ) v l s‖ ≤ ∫ x, ‖v x * exp ((A : ℂ) * l x)‖ ∂μ.restrict Sᶜ :=
    fun A s hs => bd hl A s (vN A) (by
      filter_upwards [hn] with x hx; exact mul_le_mul_of_nonpos_right hs hx.le)
  have bR : ∀ s : ℂ, τ ≤ s.re → Integrable (fun x => u x * exp (s * l x)) (μ.restrict Sᶜ) ∧
      ‖ExponentialIntegralTransform (μ.restrict Sᶜ) u l s‖ ≤ ∫ x, ‖u x * exp ((τ : ℂ) * l x)‖ ∂μ.restrict Sᶜ :=
    fun s hs => bd hl τ s (Hu τ (by simpa using hτσ)).1.restrict (by
      filter_upwards [hn] with x hx; exact mul_le_mul_of_nonpos_right hs hx.le)
  have bL : ∀ s : ℂ, s.re ≤ -τ → Integrable (fun x => v x * exp (s * l x)) (μ.restrict S) ∧
      ‖ExponentialIntegralTransform (μ.restrict S) v l s‖ ≤ ∫ x, ‖v x * exp (((-τ : ℝ) : ℂ) * l x)‖ ∂μ.restrict S :=
    fun s hs => bd hl (-τ) s (Hv ((-τ : ℝ) : ℂ) (by simp only [ofReal_re]; linarith)).1.restrict (by
      filter_upwards [hp] with x hx; exact mul_le_mul_of_nonneg_right hs hx)
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, ∀ s, G s = E s - ExponentialIntegralTransform (μ.restrict S) u l s - ExponentialIntegralTransform (μ.restrict Sᶜ) v l s :=
    ⟨_, fun _ => rfl⟩
  have eR : ∀ s : ℂ, τ ≤ s.re → G s = ExponentialIntegralTransform (μ.restrict Sᶜ) u l s - ExponentialIntegralTransform (μ.restrict Sᶜ) v l s := by
    intro s hs
    have h1 := Hu s (lt_of_lt_of_le hτσ hs)
    rw [hG, ← h1.2, split hS s h1.1]; ring
  have eL : ∀ s : ℂ, s.re ≤ -τ → G s = ExponentialIntegralTransform (μ.restrict S) v l s - ExponentialIntegralTransform (μ.restrict S) u l s := by
    intro s hs
    have h1 := Hv s (by linarith)
    rw [hG, ← h1.2, split hS s h1.1]; ring
  have hFO : IsEntireFiniteOrderInStrips G := by
    have hGf : G = fun s => E s - ExponentialIntegralTransform (μ.restrict S) u l s - ExponentialIntegralTransform (μ.restrict Sᶜ) v l s := funext hG
    refine ⟨by rw [hGf]; exact (hE.1.sub (dif hl uP)).sub (dif hl vN), fun A => ?_⟩
    obtain ⟨C, ρ, hC⟩ := hE.2 A
    refine ⟨|C| + (∫ x, ‖u x * exp ((A : ℂ) * l x)‖ ∂μ.restrict S)
      + ∫ x, ‖v x * exp (((-A : ℝ) : ℂ) * l x)‖ ∂μ.restrict Sᶜ, ρ, fun s hs => ?_⟩
    have h1 := hC s hs
    have h2 := (bP A s (le_trans (le_abs_self _) hs)).2
    have h3 := (bQ (-A) s (by linarith [neg_abs_le s.re])).2
    have he : 1 ≤ Real.exp ((1 + ‖s‖) ^ ρ) :=
      Real.one_le_exp (Real.rpow_nonneg (by positivity) _)
    have hp0 : 0 ≤ ∫ x, ‖u x * exp ((A : ℂ) * l x)‖ ∂μ.restrict S :=
      integral_nonneg fun _ => norm_nonneg _
    have hq0 : 0 ≤ ∫ x, ‖v x * exp (((-A : ℝ) : ℂ) * l x)‖ ∂μ.restrict Sᶜ :=
      integral_nonneg fun _ => norm_nonneg _
    have k1 := mul_le_mul_of_nonneg_right (le_abs_self C) (le_trans zero_le_one he)
    have k2 := le_mul_of_one_le_right hp0 he
    have k3 := le_mul_of_one_le_right hq0 he
    have k4 : ‖G s‖ ≤ ‖E s‖ + ‖ExponentialIntegralTransform (μ.restrict S) u l s‖ + ‖ExponentialIntegralTransform (μ.restrict Sᶜ) v l s‖ := by
      rw [hG]; exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    rw [add_mul, add_mul]; linarith
  obtain ⟨c, hc⟩ := hpl G τ ((∫ x, ‖u x * exp ((τ : ℂ) * l x)‖ ∂μ.restrict Sᶜ)
      + (∫ x, ‖v x * exp (((-τ : ℝ) : ℂ) * l x)‖ ∂μ.restrict Sᶜ)
      + (∫ x, ‖v x * exp (((-τ : ℝ) : ℂ) * l x)‖ ∂μ.restrict S)
      + ∫ x, ‖u x * exp ((τ : ℂ) * l x)‖ ∂μ.restrict S) hFO (by
    intro s hs
    have n1 : 0 ≤ ∫ x, ‖u x * exp ((τ : ℂ) * l x)‖ ∂μ.restrict Sᶜ :=
      integral_nonneg fun _ => norm_nonneg _
    have n2 : 0 ≤ ∫ x, ‖v x * exp (((-τ : ℝ) : ℂ) * l x)‖ ∂μ.restrict Sᶜ :=
      integral_nonneg fun _ => norm_nonneg _
    have n3 : 0 ≤ ∫ x, ‖v x * exp (((-τ : ℝ) : ℂ) * l x)‖ ∂μ.restrict S :=
      integral_nonneg fun _ => norm_nonneg _
    have n4 : 0 ≤ ∫ x, ‖u x * exp ((τ : ℂ) * l x)‖ ∂μ.restrict S :=
      integral_nonneg fun _ => norm_nonneg _
    rcases le_abs.1 hs with h | h
    · rw [eR s h]
      have := norm_sub_le (ExponentialIntegralTransform (μ.restrict Sᶜ) u l s) (ExponentialIntegralTransform (μ.restrict Sᶜ) v l s)
      linarith [(bR s h).2, (bQ (-τ) s (by linarith)).2]
    · rw [eL s (by linarith)]
      have := norm_sub_le (ExponentialIntegralTransform (μ.restrict S) v l s) (ExponentialIntegralTransform (μ.restrict S) u l s)
      linarith [(bL s (by linarith)).2, (bP τ s (by linarith)).2])
  have hlim : Tendsto (fun n : ℕ => G ((τ : ℂ) + n)) atTop (𝓝 0) := by
    have h1 := (tendsto_transform_zero_of_ae_neg hl τ (bR τ (by simp)).1 hn).sub (tendsto_transform_zero_of_ae_neg hl τ (vN τ) hn)
    simp only [sub_zero] at h1
    exact h1.congr fun n => (eR _ (by simp)).symm
  have hc0 : c = 0 := by
    have h1 : Tendsto (fun n : ℕ => G ((τ : ℂ) + n)) atTop (𝓝 c) := by
      simp only [hc]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 hlim
  have G0 : ∀ s, G s = 0 := fun s => (hc s).trans hc0
  have f1 := hfu X (μ.restrict Sᶜ) l (fun x => u x - v x) τ a b hl
    (psub τ (bR τ (by simp)).1 (bQ τ τ (by simp)).1).1 (fun t => by
      have hs : τ ≤ ((τ : ℂ) + t * I).re := by simp
      rw [(psub _ (bR _ hs).1 (bQ τ _ hs).1).2, ← eR _ hs, G0])
  have f2 := hfu X (μ.restrict S) l (fun x => u x - v x) (-τ) a b hl
    (psub _ (bP (-τ) _ (by simp)).1 (bL _ (by simp)).1).1 (fun t => by
      have hs : (((-τ : ℝ) : ℂ) + t * I).re ≤ -τ := by simp
      rw [(psub _ (bP (-τ) _ hs).1 (bL _ hs).1).2, ← neg_sub, ← eL _ hs, G0, neg_zero])
  by_cases hi : IntegrableOn (fun x => u x - v x) {x | l x ∈ Set.Icc a b} μ
  · rw [← integral_add_compl (μ := μ.restrict {x | l x ∈ Set.Icc a b}) hS hi,
      Measure.restrict_comm hS, Measure.restrict_comm hS.compl, f2, f1, add_zero]
  · exact integral_undef hi

end GeneralLinearForms.Proofs₂.MellinInversionPair
