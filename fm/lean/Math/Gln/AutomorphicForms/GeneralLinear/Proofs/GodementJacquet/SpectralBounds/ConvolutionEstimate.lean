import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.ProductIntegrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionLowerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem exp2 {X : Type} [MeasurableSpace X] (μ : Measure X) (u v : X → ℂ) (t : ℝ)
    (hu : Integrable (fun x => ‖u x‖ ^ 2) μ) (hv : Integrable (fun x => ‖v x‖ ^ 2) μ)
    (huv : Integrable (fun x => u x * conj (v x)) μ) :
    ∫ x, ‖u x - t * v x‖ ^ 2 ∂μ = ∫ x, ‖u x‖ ^ 2 ∂μ + t ^ 2 * ∫ x, ‖v x‖ ^ 2 ∂μ -
      2 * t * (∫ x, u x * conj (v x) ∂μ).re := by
  have hre : (∫ x, u x * conj (v x) ∂μ).re = ∫ x, (u x * conj (v x)).re ∂μ :=
    (Complex.reCLM.integral_comp_comm huv).symm
  have hr : Integrable (fun x => (u x * conj (v x)).re) μ := huv.re
  have pt : ∀ x, ‖u x - t * v x‖ ^ 2 =
      ‖u x‖ ^ 2 + t ^ 2 * ‖v x‖ ^ 2 - 2 * t * (u x * conj (v x)).re := by
    intro x
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re,
      ofReal_im, conj_re, conj_im]
    ring
  simp_rw [pt]
  have hA : Integrable (fun x => ‖u x‖ ^ 2 + t ^ 2 * ‖v x‖ ^ 2) μ := hu.add (hv.const_mul _)
  rw [integral_sub hA (hr.const_mul _), integral_add hu (hv.const_mul _),
    integral_const_mul, integral_const_mul, hre]

theorem bi {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    (f : X → E) (hf : Continuous f) (B : ℝ)
    (hB : ∀ x, ‖f x‖ ≤ B) : Integrable f μ := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable B (Eventually.of_forall hB)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem core (hb : St_base) (hs : SliceMeasureIntegration) (hm : 0 < n) (α : G k n → ℝ) (hα : Continuous α)
    (hcp : HasCompactSupport α) (h0 : ∀ y, 0 ≤ α y) (φ : G k n → ℂ) (hφ : IsBoundedAutomorphicScalarFixed φ)
    (hw : Continuous (cv α φ))
    (hy : ∀ y, α y ≠ 0 → n2 (fun g => φ (g * y) - φ g) ≤ n2 φ) :
    ((∫ y, α y ∂(Measure.haar : Measure (G k n))) / 2) ^ 2 * n2 φ ≤ n2 (cv α φ) := by
  obtain ⟨hc, ⟨B, hB⟩, hq, hz⟩ := hφ
  have : IsFiniteMeasure (mu0 k n) := (hs k n hm).1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1)
  let ψ : AdelicBoundedContinuous k n := BoundedContinuousFunction.ofNormedAddCommGroup (fun g => conj (φ g))
    (continuous_conj.comp hc) B (fun g => by simpa using hB g)
  have hψ : ∀ g, ψ g = conj (φ g) := fun g => rfl
  have hαr : Integrable α (Measure.haar : Measure (G k n)) := hα.integrable_of_hasCompactSupport hcp
  have hαi : Integrable (fun y => (α y : ℂ)) (Measure.haar : Measure (G k n)) := hαr.ofReal
  have hφi : Integrable φ (mu0 k n) := bi _ φ hc B hB
  have h1 := GeneralLinearForms.Proofs₂.ConvolutionSelfAdjoint.int1 hs hm φ ψ α hc hφi hq hz hα hαi
  have sq : ∀ (f : G k n → ℂ), Continuous f → ∀ C : ℝ, (∀ g, ‖f g‖ ≤ C) →
      Integrable (fun g => ‖f g‖ ^ 2) (mu0 k n) := fun f hf C hC =>
    bi _ _ (hf.norm.pow 2) (C ^ 2) (fun g => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC g) 2)
  have pr : ∀ (f : G k n → ℂ), Continuous f → ∀ C : ℝ, (∀ g, ‖f g‖ ≤ C) →
      Integrable (fun g => f g * conj (φ g)) (mu0 k n) := fun f hf C hC =>
    bi _ _ (hf.mul (continuous_conj.comp hc)) (C * B) (fun g => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hC g) (hB g) (norm_nonneg _) ((norm_nonneg _).trans (hC g)))
  set N := n2 φ with hN
  set I := ∫ y, α y ∂(Measure.haar : Measure (G k n)) with hI
  let J : G k n → ℂ := fun y => ∫ g, φ (g * y) * conj (φ g) ∂mu0 k n
  have hty : ∀ y, Continuous fun g => φ (g * y) := fun y => hc.comp (continuous_id.mul continuous_const)
  have htr : ∀ y, ∫ g, ‖φ (g * y)‖ ^ 2 ∂mu0 k n = N := by
    intro y
    have e := (GeneralLinearForms.Proofs₂.ConvolutionSelfAdjoint.tr hb hs hm (fun g => ((‖φ g‖ ^ 2 : ℝ) : ℂ))
      (continuous_ofReal.comp (hc.norm.pow 2)).measurable
      (fun γ g hγ => by simp only [hq γ g hγ]) (fun x g => by simp only [hz x g]) y).2
    have e1 : ∫ g, ((‖φ (g * y)‖ ^ 2 : ℝ) : ℂ) ∂mu0 k n = ((∫ g, ‖φ (g * y)‖ ^ 2 ∂mu0 k n : ℝ) : ℂ) :=
      integral_ofReal
    have e2 : ∫ g, ((‖φ g‖ ^ 2 : ℝ) : ℂ) ∂mu0 k n = ((∫ g, ‖φ g‖ ^ 2 ∂mu0 k n : ℝ) : ℂ) :=
      integral_ofReal
    rw [e1, e2] at e
    exact Complex.ofReal_injective e
  have hJ : ∀ y, α y * (N / 2) ≤ α y * (J y).re := by
    intro y
    by_cases h : α y = 0
    · simp [h]
    have e := exp2 (mu0 k n) (fun g => φ (g * y)) φ 1 (sq _ (hty y) B fun g => hB _) (sq _ hc B hB)
      (pr _ (hty y) B fun g => hB _)
    have h2 := hy y h
    simp only [n2, ofReal_one, one_mul] at h2 e
    rw [e, htr y] at h2
    have : N / 2 ≤ (J y).re := by
      have : (∫ g, ‖φ g‖ ^ 2 ∂mu0 k n) = N := rfl
      rw [this] at h2
      show N / 2 ≤ (∫ g, φ (g * y) * conj (φ g) ∂mu0 k n).re
      linarith
    exact mul_le_mul_of_nonneg_left this (h0 y)
  have hF : ∫ g, cv α φ g * conj (φ g) ∂mu0 k n = ∫ y, (α y : ℂ) * J y ∂Measure.haar := by
    calc ∫ g, cv α φ g * conj (φ g) ∂mu0 k n
        = ∫ g, ∫ y, (α y : ℂ) * φ (g * y) * ψ g ∂Measure.haar ∂mu0 k n :=
          integral_congr_ae (Eventually.of_forall fun g => (integral_mul_const (ψ g) _).symm)
      _ = ∫ y, ∫ g, (α y : ℂ) * φ (g * y) * ψ g ∂mu0 k n ∂Measure.haar := integral_integral_swap h1
      _ = ∫ y, (α y : ℂ) * J y ∂Measure.haar :=
          integral_congr_ae (Eventually.of_forall fun y => by
            show ∫ g, (α y : ℂ) * φ (g * y) * conj (φ g) ∂mu0 k n = _
            simp only [mul_assoc]
            exact integral_const_mul _ _)
  have hJi : Integrable (fun y => (α y : ℂ) * J y) (Measure.haar : Measure (G k n)) := by
    have := h1.integral_prod_right
    refine this.congr (Eventually.of_forall fun y => ?_)
    show ∫ g, (α y : ℂ) * φ (g * y) * conj (φ g) ∂mu0 k n = _
    simp only [mul_assoc]
    exact integral_const_mul _ _
  have hRe : I * (N / 2) ≤ (∫ g, cv α φ g * conj (φ g) ∂mu0 k n).re := by
    rw [hF, show (∫ y, (α y : ℂ) * J y ∂Measure.haar).re = ∫ y, ((α y : ℂ) * J y).re ∂Measure.haar from
      (Complex.reCLM.integral_comp_comm hJi).symm, hI, ← integral_mul_const]
    refine integral_mono (hαr.mul_const _) hJi.re fun y => ?_
    simpa using hJ y
  have hwB : ∀ g, ‖cv α φ g‖ ≤ I * B := by
    intro g
    rw [hI, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hαr.mul_const _) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 y)]
    exact mul_le_mul_of_nonneg_left (hB _) (h0 y)
  have e := exp2 (mu0 k n) (cv α φ) φ (I / 2) (sq _ hw _ hwB) (sq _ hc B hB) (pr _ hw _ hwB)
  have hp : 0 ≤ ∫ g, ‖cv α φ g - ((I / 2 : ℝ) : ℂ) * φ g‖ ^ 2 ∂mu0 k n :=
    integral_nonneg fun g => by positivity
  rw [e] at hp
  have hI0 : 0 ≤ I := integral_nonneg h0
  have e1 : (∫ g, ‖φ g‖ ^ 2 ∂mu0 k n) = N := rfl
  have e2 : (∫ g, ‖cv α φ g‖ ^ 2 ∂mu0 k n) = n2 (cv α φ) := rfl
  rw [e1, e2] at hp
  nlinarith [mul_le_mul_of_nonneg_left hRe hI0]

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.SliceMeasureIntegration → ConverseTheoremPreliminaries.ConvolutionPairingAdjoint → ConverseTheoremPreliminaries.ConvolutionLevelProperties → ConverseTheoremPreliminaries.GodementBound → St_half := by
  intro hb hs _ hcv _ k _ _ _ n M α hm hK
  refine ⟨((∫ y, α y ∂(Measure.haar : Measure (G k n))) / 2) ^ 2, ?_, fun φ hφ _ hy =>
    core hb hs hm α hK.cont hK.cpt hK.pos.2 φ hφ (hcv k n M α φ hK hφ.1).1 hy⟩
  have : 0 < ∫ y, α y ∂(Measure.haar : Measure (G k n)) :=
    hK.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero hK.cpt hK.pos.2 hK.pos.1.ne'
  positivity

end GeneralLinearForms.GodementJacquet.ConvolutionLowerBound
