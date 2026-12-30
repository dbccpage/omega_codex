import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.PointwiseUnfolding
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SplitUnfolding

set_option linter.unusedSectionVars false
variable {B Y Z P : Type} [MeasurableSpace B] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace P]
  {μB : Measure B} {μY : Measure Y} {μZ : Measure Z} {μP : Measure P}
  [SigmaFinite μB] [SigmaFinite μY] [SigmaFinite μZ] [SigmaFinite μP]

theorem cov_lint (φ : Z × P ≃ᵐ B × Y) (κ : ℝ) (hκ : 0 < κ)
    (hφ : (μZ.prod μP).map φ = ENNReal.ofReal κ • (μB.prod μY)) (h : B × Y → ENNReal) :
    ∫⁻ q, h q ∂(μB.prod μY) = ENNReal.ofReal κ⁻¹ * ∫⁻ q, h (φ q) ∂(μZ.prod μP) := by
  rw [← lintegral_map_equiv h φ, hφ, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hκ.ne', ENNReal.ofReal_one, one_mul]

theorem cov_int (φ : Z × P ≃ᵐ B × Y) (κ : ℝ) (hκ : 0 < κ)
    (hφ : (μZ.prod μP).map φ = ENNReal.ofReal κ • (μB.prod μY)) (h : B × Y → ℂ) :
    ∫ q, h q ∂(μB.prod μY) = (κ⁻¹ : ℂ) * ∫ q, h (φ q) ∂(μZ.prod μP) := by
  rw [← integral_map_equiv φ h, hφ, integral_smul_measure, ENNReal.toReal_ofReal hκ.le, Complex.real_smul,
    ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hκ.ne' : (κ : ℂ) ≠ 0), one_mul]

theorem assemble (φ : Z × P ≃ᵐ B × Y) (κ : ℝ) (hκ : 0 < κ)
    (hφ : (μZ.prod μP).map φ = ENNReal.ofReal κ • (μB.prod μY))
    (f : B × Y → ℂ) (g : Z × P → ℂ) (χ : Z → ℂ) (hχ : ∀ z, ‖χ z‖ = 1)
    (hfg : ∀ q, f (φ q) = g q * χ q.1)
    (hf : AEStronglyMeasurable f (μB.prod μY)) (hg : AEStronglyMeasurable g (μZ.prod μP))
    (hχm : AEStronglyMeasurable (fun q : Z × P => χ q.1) (μZ.prod μP)) :
    (∫⁻ b, ∫⁻ y, (‖f (b, y)‖₊ : ENNReal) ∂μY ∂μB) =
        ENNReal.ofReal κ⁻¹ * ∫⁻ z, ∫⁻ p, (‖g (z, p)‖₊ : ENNReal) ∂μP ∂μZ ∧
      ((∫⁻ z, ∫⁻ p, (‖g (z, p)‖₊ : ENNReal) ∂μP ∂μZ) < ⊤ →
        ∫ b, ∫ y, f (b, y) ∂μY ∂μB = (κ⁻¹ : ℂ) * ∫ z, (∫ p, g (z, p) ∂μP) * χ z ∂μZ) := by
  have hfa : AEMeasurable (fun q => (‖f q‖₊ : ENNReal)) (μB.prod μY) := hf.enorm
  have hga : AEMeasurable (fun q => (‖g q‖₊ : ENNReal)) (μZ.prod μP) := hg.enorm
  have e1 : ∀ q, (‖f (φ q)‖₊ : ENNReal) = ‖g q‖₊ := fun q => by
    rw [hfg q, nnnorm_mul]
    have : ‖χ q.1‖₊ = 1 := by ext; simp [hχ]
    simp [this]
  have L : (∫⁻ b, ∫⁻ y, (‖f (b, y)‖₊ : ENNReal) ∂μY ∂μB) =
      ENNReal.ofReal κ⁻¹ * ∫⁻ z, ∫⁻ p, (‖g (z, p)‖₊ : ENNReal) ∂μP ∂μZ := by
    rw [← lintegral_prod (fun q => (‖f q‖₊ : ENNReal)) hfa, ← lintegral_prod (fun q => (‖g q‖₊ : ENNReal)) hga,
      cov_lint φ κ hκ hφ]
    exact congrArg _ (lintegral_congr fun q => e1 q)
  refine ⟨L, fun hfin => ?_⟩
  have hgi : Integrable (fun q : Z × P => g q * χ q.1) (μZ.prod μP) := by
    refine ⟨hg.mul hχm, ?_⟩
    unfold HasFiniteIntegral
    have : ∀ q : Z × P, ‖g q * χ q.1‖ₑ = (‖g q‖₊ : ENNReal) := fun q => by
      rw [enorm_mul, show ‖χ q.1‖ₑ = 1 from by rw [← ofReal_norm, hχ, ENNReal.ofReal_one], mul_one]; rfl
    simp only [this]
    rw [lintegral_prod _ hga]; exact hfin
  have hfi : Integrable f (μB.prod μY) := by
    refine ⟨hf, ?_⟩
    unfold HasFiniteIntegral
    have : (∫⁻ q, ‖f q‖ₑ ∂(μB.prod μY)) = ∫⁻ q, (‖f q‖₊ : ENNReal) ∂(μB.prod μY) := rfl
    rw [this, lintegral_prod _ hfa, L]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  rw [← integral_prod _ hfi, cov_int φ κ hκ hφ]
  simp only [hfg]
  rw [integral_prod _ hgi]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [integral_mul_const]

theorem assemble2 (φ : Z × P → B × Y) (hφm : Measurable φ) (κ : ℝ) (hκ : 0 < κ)
    (hφ : (μZ.prod μP).map φ = ENNReal.ofReal κ • (μB.prod μY))
    (f : B × Y → ℂ) (g : Z × P → ℂ) (χ : Z → ℂ) (hχ : ∀ z, ‖χ z‖ = 1)
    (hfg : ∀ q, f (φ q) = g q * χ q.1)
    (hf : AEStronglyMeasurable f (μB.prod μY)) (hg : AEStronglyMeasurable g (μZ.prod μP))
    (hχm : AEStronglyMeasurable (fun q : Z × P => χ q.1) (μZ.prod μP)) :
    (∫⁻ b, ∫⁻ y, (‖f (b, y)‖₊ : ENNReal) ∂μY ∂μB) =
        ENNReal.ofReal κ⁻¹ * ∫⁻ z, ∫⁻ p, (‖g (z, p)‖₊ : ENNReal) ∂μP ∂μZ ∧
      ((∫⁻ z, ∫⁻ p, (‖g (z, p)‖₊ : ENNReal) ∂μP ∂μZ) < ⊤ →
        ∫ b, ∫ y, f (b, y) ∂μY ∂μB = (κ⁻¹ : ℂ) * ∫ z, (∫ p, g (z, p) ∂μP) * χ z ∂μZ) := by
  have hfa : AEMeasurable (fun q => (‖f q‖₊ : ENNReal)) (μB.prod μY) := hf.enorm
  have hga : AEMeasurable (fun q => (‖g q‖₊ : ENNReal)) (μZ.prod μP) := hg.enorm
  have hfa' : AEMeasurable (fun q => (‖f q‖₊ : ENNReal)) ((μZ.prod μP).map φ) := by
    rw [hφ]; exact hfa.smul_measure _
  have hf' : AEStronglyMeasurable f ((μZ.prod μP).map φ) := by rw [hφ]; exact hf.smul_measure _
  have e1 : ∀ q, (‖f (φ q)‖₊ : ENNReal) = ‖g q‖₊ := fun q => by
    rw [hfg q, nnnorm_mul]
    have : ‖χ q.1‖₊ = 1 := by ext; simp [hχ]
    simp [this]
  have CL : ∀ h : B × Y → ENNReal, AEMeasurable h ((μZ.prod μP).map φ) →
      ∫⁻ q, h q ∂(μB.prod μY) = ENNReal.ofReal κ⁻¹ * ∫⁻ q, h (φ q) ∂(μZ.prod μP) := fun h hh => by
    rw [← lintegral_map' hh hφm.aemeasurable, hφ, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hκ.ne', ENNReal.ofReal_one, one_mul]
  have L : (∫⁻ b, ∫⁻ y, (‖f (b, y)‖₊ : ENNReal) ∂μY ∂μB) =
      ENNReal.ofReal κ⁻¹ * ∫⁻ z, ∫⁻ p, (‖g (z, p)‖₊ : ENNReal) ∂μP ∂μZ := by
    rw [← lintegral_prod (fun q => (‖f q‖₊ : ENNReal)) hfa, ← lintegral_prod (fun q => (‖g q‖₊ : ENNReal)) hga,
      CL _ hfa']
    exact congrArg _ (lintegral_congr fun q => e1 q)
  refine ⟨L, fun hfin => ?_⟩
  have hgi : Integrable (fun q : Z × P => g q * χ q.1) (μZ.prod μP) := by
    refine ⟨hg.mul hχm, ?_⟩
    unfold HasFiniteIntegral
    have : ∀ q : Z × P, ‖g q * χ q.1‖ₑ = (‖g q‖₊ : ENNReal) := fun q => by
      rw [enorm_mul, show ‖χ q.1‖ₑ = 1 from by rw [← ofReal_norm, hχ, ENNReal.ofReal_one], mul_one]; rfl
    simp only [this]
    rw [lintegral_prod _ hga]; exact hfin
  have hfi : Integrable f (μB.prod μY) := by
    refine ⟨hf, ?_⟩
    unfold HasFiniteIntegral
    have : (∫⁻ q, ‖f q‖ₑ ∂(μB.prod μY)) = ∫⁻ q, (‖f q‖₊ : ENNReal) ∂(μB.prod μY) := rfl
    rw [this, lintegral_prod _ hfa, L]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have CI : ∫ q, f q ∂(μB.prod μY) = (κ⁻¹ : ℂ) * ∫ q, f (φ q) ∂(μZ.prod μP) := by
    rw [← integral_map hφm.aemeasurable hf', hφ, integral_smul_measure, ENNReal.toReal_ofReal hκ.le, Complex.real_smul,
      ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hκ.ne' : (κ : ℂ) ≠ 0), one_mul]
  rw [← integral_prod _ hfi, CI]
  simp only [hfg]
  rw [integral_prod _ hgi]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [integral_mul_const]

end ArtinGaloisProofs.SplitUnfolding
