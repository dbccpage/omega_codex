import Gln.AutomorphicForms.GeneralLinear.Proofs.DeepCharacters.LaplaceIntegralHolomorphy
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.HolomorphyHalfPlanes
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.BlockMeasures

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem differentiableOn_laplace_integral_halfPlane {X : Type} [MeasurableSpace X] (μ : Measure X) (F : X → ℂ) (l : X → ℝ) (hl : Measurable l) (a : ℝ)
    (hI : ∀ σ : ℝ, a < σ → Integrable (fun x => F x * exp (σ * l x)) μ) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ x, F x * exp (s * l x) ∂μ) {s | a < s.re} := by
  intro s₀ hs₀
  have hs₀' : a < s₀.re := hs₀
  apply DifferentiableAt.differentiableWithinAt
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (s₀.re - a) / 3 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ0.ne'
  have hF : AEStronglyMeasurable F μ := GeneralLinearForms.Proofs₂.DeepCharacterEntireness.aestronglyMeasurable_of_integrable_mul_exp μ F l hl _ (hI s₀.re hs₀')
  have hlc : Measurable fun x => ((l x : ℝ) : ℂ) := Complex.measurable_ofReal.comp hl
  have hG : AEStronglyMeasurable (fun x => F x * exp (s₀.re * l x)) μ := (hI s₀.re hs₀').aestronglyMeasurable
  have nrm : ∀ (σ : ℝ) (x : X), ‖F x * exp (σ * l x)‖ = ‖F x‖ * Real.exp (σ * l x) := fun σ x => by
    rw [norm_mul, Complex.norm_exp]; simp
  have hB : Integrable (fun x => ‖F x * exp (s₀.re * l x)‖ * Real.exp (((1 : ℝ) + 1) * |δ * l x|)) μ := by
    refine ((hI (s₀.re + 2 * δ) (by linarith)).norm.add (hI (s₀.re - 2 * δ) (by rw [hδ]; linarith)).norm).mono'
      (hG.norm.mul (Real.measurable_exp.comp ((hl.const_mul δ).abs.const_mul _)).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    rw [nrm, nrm, nrm, Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.exp_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [abs_mul, abs_of_pos hδ0]
    rcases abs_cases (l x) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, show s₀.re * l x + (1 + 1) * (δ * l x) = (s₀.re + 2 * δ) * l x by ring]
      linarith [Real.exp_pos ((s₀.re - 2 * δ) * l x)]
    · rw [h, show s₀.re * l x + (1 + 1) * (δ * -l x) = (s₀.re - 2 * δ) * l x by ring]
      linarith [Real.exp_pos ((s₀.re + 2 * δ) * l x)]
  have h1 := GeneralLinearForms.Proofs₂.DeepCharacterEntireness.hol μ (fun x => F x * exp (s₀.re * l x)) (fun x => δ * l x) 1 hG (hl.const_mul δ) hB
  have ho : IsOpen {t : ℂ | |t.re| < 1} := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have ht : (s₀ - s₀.re) / δ ∈ {t : ℂ | |t.re| < 1} := by
    show |((s₀ - s₀.re) / (δ : ℂ)).re| < 1
    rw [Complex.div_ofReal_re]; simp
  have h2 := (h1.differentiableAt (ho.mem_nhds ht)).comp s₀ (((differentiableAt_id (x := s₀)).sub_const (s₀.re : ℂ)).div_const (δ : ℂ))
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Function.comp, id]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only []
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def LeftMulLinearEquiv (x : GL (Fin n) 𝕜) : Mx n 𝕜 ≃ₗ[ℝ] Mx n 𝕜 where
  toFun c := of.symm (x.val * of c)
  invFun c := of.symm (x⁻¹.val * of c)
  left_inv c := by
    show of.symm (x⁻¹.val * (x.val * of c)) = c
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]; rfl
  right_inv c := by
    show of.symm (x.val * (x⁻¹.val * of c)) = c
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]; rfl
  map_add' c d := by
    show of.symm (x.val * (of c + of d)) = _
    rw [Matrix.mul_add]; rfl
  map_smul' r c := by
    show of.symm (x.val * (r • of c)) = _
    rw [Matrix.mul_smul]; rfl

theorem tr (Ψ : 𝓢(Mx n 𝕜, ℂ)) (g : GL (Fin n) 𝕜) : ∃ Ψ' : 𝓢(Mx n 𝕜, ℂ), ∀ y : GL (Fin n) 𝕜, Ψ' (g * y).val = Ψ y.val := by
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LeftMulLinearEquiv g⁻¹).toContinuousLinearEquiv Ψ, fun y => ?_⟩
  show Ψ (of.symm (g⁻¹.val * (g * y).val)) = _
  rw [← Units.val_mul, inv_mul_cancel_left]; rfl

lemma extendZero_const_mul_apply (c : ℂ) (F : GL (Fin n) 𝕜 → ℂ) (x : Mx n 𝕜) : ex0 (fun y => c * F y) x = c * ex0 F x := by
  unfold ex0; split_ifs <;> simp

lemma groupIntegral_const_mul₂ [MeasurableSpace 𝕜] (μ : Measure 𝕜) (c : ℂ) (F : GL (Fin n) 𝕜 → ℂ) : GeneralLinearIntegral μ (fun y => c * F y) = c * GeneralLinearIntegral μ F := by
  unfold GeneralLinearIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [extendZero_const_mul_apply]; ring

end GeneralLinearForms.Proofs₂.GodementJacquetHolomorphy
