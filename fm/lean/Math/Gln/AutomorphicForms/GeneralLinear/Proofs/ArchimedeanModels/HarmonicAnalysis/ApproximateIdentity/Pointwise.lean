import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.HarmonicAnalysis.ApproximateIdentity.OrbitBound

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PointwiseApproximateIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.ConvolutionIntegralFormula

theorem avg {X : Type} [MeasurableSpace X] (π : Measure X) (p : X → ℝ) (W : X → ℂ) (c : ℂ) (ε : ℝ) (hp0 : ∀ y, 0 ≤ p y)
    (hpi : Integrable p π) (h1 : ∫ y, p y ∂π = 1) (hW : Integrable (fun y => (p y : ℂ) * W y) π)
    (hb : ∀ y, p y ≠ 0 → ‖W y - c‖ ≤ ε) : ‖∫ y, (p y : ℂ) * W y ∂π - c‖ ≤ ε := by
  have hc : ∫ y, (p y : ℂ) * c ∂π = c := by
    rw [integral_mul_const, integral_complex_ofReal, h1]; simp
  have hci : Integrable (fun y => (p y : ℂ) * c) π := hpi.ofReal.mul_const c
  conv_lhs => rw [← hc]
  rw [← integral_sub hW hci]
  have h2 : ∫ y, p y * ε ∂π = ε := by rw [integral_mul_const, h1, one_mul]
  rw [← h2]
  refine norm_integral_le_of_norm_le (hpi.mul_const ε) (Eventually.of_forall fun y => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 y)]
  by_cases h : p y = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (hb y h) (hp0 y)

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem ga_nonneg₂ {β : Mx n 𝕜 → ℝ} (h : IsSymmetricBumpKernel β) (x : Mx n 𝕜) : 0 ≤ ga β x :=
  div_nonneg (h.2.2.1 x) (pow_nonneg (pow_nonneg (norm_nonneg _) _) _)

theorem hasCompactSupport_normalisedKernel {β : Mx n 𝕜 → ℝ} (h : IsSymmetricBumpKernel β) : HasCompactSupport (ga β) :=
  HasCompactSupport.intro (hasCompactSupport_of_kernel h) fun x hx => by simp [ga, image_eq_zero_of_notMem_tsupport hx]

theorem integrable_ga (μ : Measure 𝕜) [μ.IsAddHaarMeasure] {β : Mx n 𝕜 → ℝ} (h : IsSymmetricBumpKernel β) : Integrable (ga β) (muM μ n n) := by
  have := isAddHaarMeasure_matrixMeasure (n := n) μ
  exact (contDiff_ga β h.2.1 (tsupport_kernel_subset_isUnit h)).continuous.integrable_of_hasCompactSupport (hasCompactSupport_normalisedKernel h)

theorem nrm (μ : Measure 𝕜) [μ.IsAddHaarMeasure] {β : Mx n 𝕜 → ℝ} (h : IsSymmetricBumpKernel β) :
    ∃ b : Mx n 𝕜 → ℝ, IsSymmetricBumpKernel b ∧ ∫ x, ga b x ∂muM μ n n = 1 ∧ ∀ x, b x ≠ 0 → β x ≠ 0 := by
  have := isAddHaarMeasure_matrixMeasure (n := n) μ
  have hc : 0 < ∫ x, ga β x ∂muM μ n n := by
    refine (contDiff_ga β h.2.1 (tsupport_kernel_subset_isUnit h)).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (hasCompactSupport_normalisedKernel h) (ga_nonneg₂ h)
      (x := (1 : GL (Fin n) 𝕜).val) ?_
    have h1 := h.2.2.2.1
    have e : (of ((1 : GL (Fin n) 𝕜).val : Mx n 𝕜)).det = 1 := Matrix.det_one
    unfold ga
    rw [e]
    simpa [md] using h1.ne'
  set c := ∫ x, ga β x ∂muM μ n n with hcd
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  refine ⟨fun x => c⁻¹ * β x, ⟨⟨?_, ?_, ?_⟩, contDiff_const.mul h.2.1, fun x => mul_nonneg hci.le (h.2.2.1 x),
    mul_pos hci h.2.2.2.1, fun x => congrArg (c⁻¹ * ·) (h.2.2.2.2 x)⟩, ?_, fun x hx h0 => hx (by show c⁻¹ * β x = 0; rw [h0, mul_zero])⟩
  · exact continuous_ofReal.comp (continuous_const.mul h.2.1.continuous)
  · exact HasCompactSupport.intro (hasCompactSupport_of_kernel h) fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  · rw [tsupport_ofReal_comp]
    refine (closure_mono fun x hx => ?_).trans (tsupport_kernel_subset_isUnit h)
    intro h0; exact hx (by simp [h0])
  · have : (fun x => ga (fun x => c⁻¹ * β x) x) = fun x => c⁻¹ * ga β x := by
      funext x; unfold ga; rw [mul_div_assoc]
    rw [this, integral_const_mul, ← hcd, inv_mul_cancel₀ hc.ne']

theorem pp (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (A : UniformInfinitePlaces k 𝕜 ι) (β : ι → Mx n 𝕜 → ℝ) (hβ : ∀ i, IsSymmetricBumpKernel (β i)) (h1 : ∀ i, ∫ x, ga (β i) x ∂muM μ n n = 1) :
    (∀ y, 0 ≤ al A β (L A y)) ∧ Integrable (fun y => al A β (L A y)) (Measure.pi fun _ : ι => muM μ n n) ∧
    ∫ y, al A β (L A y) ∂(Measure.pi fun _ : ι => muM μ n n) = 1 := by
  have := isAddHaarMeasure_matrixMeasure (n := n) μ
  have : SigmaFinite (muM μ n n) := inferInstance
  simp only [al_L_eq_prod_ga]
  refine ⟨fun y => Finset.prod_nonneg fun i _ => ga_nonneg₂ (hβ i) _, ?_, ?_⟩
  · exact Integrable.fintype_prod (f := fun i => ga (β i)) fun i => integrable_ga μ (hβ i)
  · rw [integral_fintype_prod_eq_prod (f := fun i => ga (β i))]
    simp [h1]

def one' (n : ℕ) (𝕜 : Type) [RCLike 𝕜] : Mx n 𝕜 := (1 : Matrix (Fin n) (Fin n) 𝕜)
def vv (x : GL (Fin n) 𝕜) : Mx n 𝕜 := x.val

theorem continuous_toMatrixEntries : Continuous (vv : GL (Fin n) 𝕜 → Mx n 𝕜) :=
  (Units.continuous_val : Continuous (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜))

theorem main : InvariantBumpExists → BumpProductPointwiseApproximation := by
  intro hB k _ _ _ _ 𝕜 _ _ _ μ ι _ A f hμ
  have := hμ
  have hU : ∀ m : ℕ, ∃ b : Mx f.n 𝕜 → ℝ, IsSymmetricBumpKernel b ∧ ∫ x, ga b x ∂muM μ f.n f.n = 1 ∧
      ∀ x : GL (Fin f.n) 𝕜, b x.val ≠ 0 → dist (vv x) (one' f.n 𝕜) < 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨β, h1, -, h3⟩ := hB 𝕜 f.n {x | dist (vv x) (one' f.n 𝕜) < 1 / ((m : ℝ) + 1)}
      (isOpen_lt (continuous_toMatrixEntries.dist continuous_const) continuous_const)
      (by
        show dist (vv 1) (one' f.n 𝕜) < _
        rw [show vv (1 : GL (Fin f.n) 𝕜) = one' f.n 𝕜 from rfl, dist_self]; positivity)
    obtain ⟨b, hb1, hb2, hb3⟩ := nrm μ h1
    exact ⟨b, hb1, hb2, fun x hx => h3 x (hb3 _ hx)⟩
  choose b hb1 hb2 hb3 using hU
  refine ⟨fun m _ => b m, fun m _ => hb1 m, fun v hv C hC => ?_⟩
  set v' : AdelicBoundedContinuous k f.n := BoundedContinuousFunction.ofNormedAddCommGroup v hv C hC with hv'
  have hF := fun m g => form μ hμ A (fun _ : ι => b m) (fun _ => hb1 m) v' g
  have hP := fun m => pp μ A (fun _ : ι => b m) (fun _ => hb1 m) (fun _ => hb2 m)
  have hE : ∀ m g, archKernelOperatorProd μ A (fun _ : ι => b m) v g = ∫ y, (al A (fun _ : ι => b m) (L A y) : ℂ) * RankinSelbergDefinitions.orb v' (L A y) g ∂(Measure.pi fun _ : ι => muM μ f.n f.n) :=
    fun m g => (hF m g).2
  refine ⟨fun m g => ?_, fun g => ?_⟩
  · rw [hE]
    have := avg _ _ (fun y => RankinSelbergDefinitions.orb v' (L A y) g) 0 C (hP m).1 (hP m).2.1 (hP m).2.2 (hF m g).1
      (fun y _ => by rw [sub_zero]; exact W_le v' C hC _ g)
    rwa [sub_zero] at this
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.1 (W_cont A v' g) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun m hm => ?_⟩
    rw [hE, dist_eq_norm]
    refine lt_of_le_of_lt (avg _ _ (fun y => RankinSelbergDefinitions.orb v' (L A y) g) (v g) (ε / 2) (hP m).1 (hP m).2.1 (hP m).2.2 (hF m g).1
      fun y hy => ?_) (half_lt_self hε)
    have h1 : dist y y0 < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      rw [al_L_eq_prod_ga] at hy
      have h2 : ga (b m) (y i) ≠ 0 := fun h0 => hy (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      have h3 : b m (y i) ≠ 0 := fun h0 => h2 (by simp [ga, h0])
      have h4 : IsUnit (of (y i)) := tsupport_kernel_subset_isUnit (hb1 m) (subset_tsupport _ h3)
      have h5 := hb3 m h4.unit h3
      refine lt_trans (lt_of_lt_of_le h5 ?_) hN
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have h6 := hc h1
    rw [W_one, dist_eq_norm] at h6
    exact h6.le

end GeneralLinearForms.Proofs₂.PointwiseApproximateIdentity
