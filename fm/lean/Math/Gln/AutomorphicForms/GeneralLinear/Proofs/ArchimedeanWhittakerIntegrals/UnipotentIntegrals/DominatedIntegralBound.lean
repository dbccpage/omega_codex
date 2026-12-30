import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.InductiveIdentity

open Filter Complex Matrix MeasureTheory Set Function
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n l : ℕ}

theorem fc : FirstCountableTopology (GL (Fin n) 𝕜) :=
by
  have h1 : FirstCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (FirstCountableTopology (Fin n → Fin n → 𝕜))
  have h2 : FirstCountableTopology (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) 𝕜)).symm.isInducing.firstCountableTopology
  exact (Units.isEmbedding_embedProduct (M := Matrix (Fin n) (Fin n) 𝕜)).isInducing.firstCountableTopology

theorem haar (μ : Measure 𝕜) [μ.IsAddHaarMeasure] : (μ.prod (Measure.pi fun _ : Fin l => μ)).IsAddHaarMeasure := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : SigmaFinite μ := inferInstance
  have : (Measure.pi fun _ : Fin l => μ).IsAddHaarMeasure := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin l => μ) := inferInstance
  infer_instance

def rho (g : GL (Fin n) 𝕜) : ℝ := 1 + ‖(fun a b => g.val a b : Mx n 𝕜)‖ + ‖(fun a b => g.inv a b : Mx n 𝕜)‖

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem rho_cont : Continuous (rho : GL (Fin n) 𝕜 → ℝ) := by
  have c1 : Continuous (fun g : GL (Fin n) 𝕜 => (g.val : Matrix (Fin n) (Fin n) 𝕜)) := Units.continuous_val
  have c2 : Continuous (fun g : GL (Fin n) 𝕜 => ((g⁻¹).val : Matrix (Fin n) (Fin n) 𝕜)) := Units.continuous_coe_inv
  have c1' : Continuous (fun g : GL (Fin n) 𝕜 => (fun a b => g.val a b : Mx n 𝕜)) := c1
  have c2' : Continuous (fun g : GL (Fin n) 𝕜 => (fun a b => g.inv a b : Mx n 𝕜)) := c2
  exact (continuous_const.add c1'.norm).add c2'.norm

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem one_le_rho (g : GL (Fin n) 𝕜) : 1 ≤ rho g := by
  unfold rho; linarith [norm_nonneg (fun a b => g.val a b : Mx n 𝕜), norm_nonneg (fun a b => g.inv a b : Mx n 𝕜)]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem entryBound_of_rho_le (g : GL (Fin n) 𝕜) {R : ℝ} (h : rho g ≤ R) : HasEntriesBoundedBy R g := by
  intro a b
  have h1 := (norm_le_pi_norm ((fun a b => g.val a b : Mx n 𝕜) a) b).trans (norm_le_pi_norm (fun a b => g.val a b : Mx n 𝕜) a)
  have h2 := (norm_le_pi_norm ((fun a b => g.inv a b : Mx n 𝕜) a) b).trans (norm_le_pi_norm (fun a b => g.inv a b : Mx n 𝕜) a)
  have := norm_nonneg (fun a b => g.val a b : Mx n 𝕜)
  have := norm_nonneg (fun a b => g.inv a b : Mx n 𝕜)
  unfold rho at h
  exact ⟨by linarith, by linarith⟩

def WeightedTranslateIntegrand (W : GL (Fin n) 𝕜 → ℂ) (X : 𝕜 × (Fin l → 𝕜) → GL (Fin n) 𝕜) (κ : 𝕜 → ℂ) (s g : GL (Fin n) 𝕜) (p : 𝕜 × (Fin l → 𝕜)) : ℂ :=
  W (X p * (s * g)) * κ p.1

theorem gen (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (W : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W)
    (hdec : ∀ N : ℕ, ∃ (M : ℕ) (C : ℝ), ∀ (g X : GL (Fin n) 𝕜) (R : ℝ), 1 ≤ R → HasEntriesBoundedBy R g →
      IsLowerTriangularBlockSum X → ‖W (X * g)‖ * (1 + ‖(fun a b => X.val a b : Mx n 𝕜)‖) ^ N ≤ C * (R * ∏ i, max ‖X.val i i‖ ‖X.val i i‖⁻¹) ^ M)
    (X : 𝕜 × (Fin l → 𝕜) → GL (Fin n) 𝕜) (hX1 : ContinuousOn X {p | p.1 ≠ 0}) (hX2 : ∀ p, p.1 ≠ 0 → IsLowerTriangularBlockSum (X p))
    (hX3 : ∀ p, p.1 ≠ 0 → ∏ i, max ‖(X p).val i i‖ ‖(X p).val i i‖⁻¹ = max ‖p.1‖ ‖p.1‖⁻¹)
    (hX4 : ∀ p, p.1 ≠ 0 → ‖p‖ ≤ ‖(fun a b => (X p).val a b : Mx n 𝕜)‖)
    (κ : 𝕜 → ℂ) (hκ0 : κ 0 = 0) (hκc : ContinuousOn κ {t | t ≠ 0})
    (hκb : ∀ M : ℕ, ∃ D, ∀ t, t ≠ 0 → ‖κ t‖ * (max ‖t‖ ‖t‖⁻¹) ^ M ≤ D)
    (s : GL (Fin n) 𝕜) (hs : ∀ R g, HasEntriesBoundedBy R g → HasEntriesBoundedBy R (s * g)) :
    ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ (∀ g, Integrable (WeightedTranslateIntegrand W X κ s g) (μ.prod (Measure.pi fun _ => μ))) ∧
      Continuous (fun g => ∫ p, WeightedTranslateIntegrand W X κ s g p ∂μ.prod (Measure.pi fun _ => μ)) ∧
      ∀ g R, 1 ≤ R → HasEntriesBoundedBy R g → ‖∫ p, WeightedTranslateIntegrand W X κ s g p ∂μ.prod (Measure.pi fun _ => μ)‖ ≤ C * R ^ M := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have := haar (l := l) μ
  have := fc (𝕜 := 𝕜) (n := n)
  set ν := μ.prod (Measure.pi fun _ : Fin l => μ)
  obtain ⟨M, C, hC⟩ := hdec (Module.finrank ℝ (𝕜 × (Fin l → 𝕜)) + 1)
  set N := Module.finrank ℝ (𝕜 × (Fin l → 𝕜)) + 1 with hN
  obtain ⟨D, hD⟩ := hκb M
  set b : 𝕜 × (Fin l → 𝕜) → ℝ := fun p => ((1 + ‖p‖) ^ N)⁻¹ with hb
  have hbi : Integrable b ν := by
    have := integrable_one_add_norm (μ := ν) (r := (N : ℝ)) (by rw [hN]; push_cast; linarith)
    refine this.congr (ae_of_all _ fun p => ?_)
    simp only [hb]; rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hpt : ∀ g R, 1 ≤ R → HasEntriesBoundedBy R g → ∀ p, ‖WeightedTranslateIntegrand W X κ s g p‖ ≤ |C| * |D| * R ^ M * b p := by
    intro g R hR hg p
    have hR0 : 0 ≤ R := by linarith
    unfold WeightedTranslateIntegrand
    by_cases hp : p.1 = 0
    · rw [hp, hκ0, mul_zero, norm_zero]; simp only [hb]; positivity
    · have h1 := hC (s * g) (X p) R hR (hs R g hg) (hX2 p hp)
      rw [hX3 p hp] at h1
      have h2 := hD p.1 hp
      set mx := max ‖p.1‖ ‖p.1‖⁻¹
      have hmx : 0 ≤ mx := le_max_of_le_left (norm_nonneg _)
      set w := ‖W (X p * (s * g))‖
      have hw : 0 ≤ w := norm_nonneg _
      have h3 : (1 + ‖p‖) ^ N ≤ (1 + ‖(fun a b => (X p).val a b : Mx n 𝕜)‖) ^ N := by
        gcongr; exact hX4 p hp
      have h4 : w * (1 + ‖p‖) ^ N ≤ |C| * (R * mx) ^ M :=
        (mul_le_mul_of_nonneg_left h3 hw).trans (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
      rw [norm_mul]; simp only [hb]
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc w * ‖κ p.1‖ * (1 + ‖p‖) ^ N = (w * (1 + ‖p‖) ^ N) * ‖κ p.1‖ := by ring
        _ ≤ |C| * (R * mx) ^ M * ‖κ p.1‖ := by gcongr
        _ = |C| * R ^ M * (‖κ p.1‖ * mx ^ M) := by rw [mul_pow]; ring
        _ ≤ |C| * R ^ M * |D| := by gcongr; exact h2.trans (le_abs_self D)
        _ = _ := by ring
  have hme : ∀ g, AEStronglyMeasurable (WeightedTranslateIntegrand W X κ s g) ν := by
    intro g
    have e : WeightedTranslateIntegrand W X κ s g = {p : 𝕜 × (Fin l → 𝕜) | p.1 ≠ 0}.piecewise (WeightedTranslateIntegrand W X κ s g) 0 := by
      funext p
      by_cases hp : p.1 = 0 <;> simp [Set.piecewise, hp, WeightedTranslateIntegrand, hκ0]
    rw [e]
    refine (ContinuousOn.measurable_piecewise ?_ continuousOn_const ?_).aestronglyMeasurable
    · exact (hW.comp_continuousOn (hX1.mul continuousOn_const)).mul (hκc.comp continuousOn_fst (fun p hp => hp))
    · exact (isOpen_ne_fun continuous_fst continuous_const).measurableSet
  refine ⟨|C| * |D| * ∫ p, b p ∂ν, M, ?_, fun g => ?_, ?_, fun g R hR hg => ?_⟩
  · have : 0 ≤ ∫ p, b p ∂ν := integral_nonneg fun p => by simp only [hb]; positivity
    positivity
  · exact (hbi.const_mul _).mono' (hme g) (ae_of_all _ (hpt g (rho g) (one_le_rho g) (entryBound_of_rho_le g le_rfl)))
  · refine continuous_iff_continuousAt.2 fun g0 => continuousAt_of_dominated (bound := fun p => |C| * |D| * (rho g0 + 1) ^ M * b p)
      (Eventually.of_forall hme) ?_ (hbi.const_mul _) (ae_of_all _ fun p => ?_)
    · have : ∀ᶠ g in 𝓝 g0, rho g < rho g0 + 1 := (rho_cont.tendsto g0).eventually_lt_const (by linarith)
      filter_upwards [this] with g hg
      exact ae_of_all _ (hpt g _ (by linarith [one_le_rho g0]) (entryBound_of_rho_le g hg.le))
    · unfold WeightedTranslateIntegrand
      exact ((hW.comp (continuous_const.mul (continuous_const.mul continuous_id))).mul continuous_const).continuousAt
  · refine (norm_integral_le_of_norm_le (hbi.const_mul _) (ae_of_all _ (hpt g R hR hg))).trans (le_of_eq ?_)
    rw [integral_const_mul]; ring

end GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth
