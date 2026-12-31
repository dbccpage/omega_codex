import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.BlockMeasures

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

def SchwartzPartialIntegral : Prop := ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (ν : Measure F) [ν.IsAddHaarMeasure] (X : 𝓢(E × F, ℂ)), (∀ e, Integrable (fun f => X (e, f)) ν) ∧ ∃ Y : 𝓢(E, ℂ), ∀ e, Y e = ∫ f, X (e, f) ∂ν
def SchwartzTensorProduct : Prop := ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (X : 𝓢(E, ℂ)) (Y : 𝓢(F, ℂ)), ∃ Z : 𝓢(E × F, ℂ), ∀ p, Z p = X p.1 * Y p.2
def SchwartzMulCharacter : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (X : 𝓢(E, ℂ)) (lam : E →L[ℝ] ℝ), ∃ Y : 𝓢(E, ℂ), ∀ e, Y e = X e * exp ((lam e : ℂ) * I)
def St_fr : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (p q : ℕ) (G : 𝓢(Fin p → Fin q → 𝕜, ℂ)), ∃ G' : 𝓢(Fin q → Fin p → 𝕜, ℂ),
  (∀ b, G' b = Fr μ G b) ∧ ∀ c, Fr μ G' c = G (-c)
def SchwartzTranslateFourier : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (g : GL (Fin n) 𝕜) (Ψ : 𝓢(Mx n 𝕜, ℂ)), ∃ Ψ₁ Ψ₂ : 𝓢(Mx n 𝕜, ℂ),
  (∀ x, Ψ₁ x = Ψ (of.symm (g.val * of x))) ∧ (∀ y, MatrixFourierTransform₂ μ Ψ₁ y = (((md g.val.det)⁻¹ ^ n : ℝ) : ℂ) * MatrixFourierTransform₂ μ Ψ (of.symm (of y * g⁻¹.val))) ∧
  (∀ x, Ψ₂ x = Ψ (of.symm (of x * g.val))) ∧ ∀ y, MatrixFourierTransform₂ μ Ψ₂ y = (((md g.val.det)⁻¹ ^ n : ℝ) : ℂ) * MatrixFourierTransform₂ μ Ψ (of.symm (g⁻¹.val * of y))
def SchwartzSlices : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (i l : ℕ) (X : 𝓢(Mx i 𝕜 × Mx l 𝕜, ℂ)),
  (∀ m₂, ∃ Y : 𝓢(Mx i 𝕜, ℂ), ∀ m₁, Y m₁ = X (m₁, m₂)) ∧ ∀ m₁, ∃ Y : 𝓢(Mx l 𝕜, ℂ), ∀ m₂, Y m₂ = FirstBlockFourierTransform μ X (m₁, m₂)
def PartialFourierRapidDecay : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (i l : ℕ) (X : 𝓢(Mx i 𝕜 × Mx l 𝕜, ℂ)), IsContinuousRapidlyDecreasing₂ (FirstBlockFourierTransform μ X)
def DoubleFourierSchwartzInversion : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (i l : ℕ) (X : 𝓢(Mx i 𝕜 × Mx l 𝕜, ℂ)), ∃ Z : 𝓢(Mx i 𝕜 × Mx l 𝕜, ℂ),
  (∀ p, Z p = BlockPairFourierTransform μ X p) ∧ ∀ p, BlockPairFourierTransform μ Z p = X (-p)
def SliceLemmaAtZero : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (i l : ℕ) (Ψ : 𝓢(Mx (i + l) 𝕜, ℂ)), ∃ X : 𝓢(Mx i 𝕜 × Mx l 𝕜, ℂ),
  (∀ p, Integrable (fun u => Ψ (cL p.1 u 0 p.2)) (muM μ i l) ∧ X p = ∫ u, Ψ (cL p.1 u 0 p.2) ∂muM μ i l) ∧
  ∀ p, Integrable (fun u => MatrixFourierTransform₂ μ Ψ (cR p.1 u 0 p.2)) (muM μ i l) ∧ ∫ u, MatrixFourierTransform₂ μ Ψ (cR p.1 u 0 p.2) ∂muM μ i l = BlockPairFourierTransform μ X p
def St_sl : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (i l : ℕ) (Ψ : 𝓢(Mx (i + l) 𝕜, ℂ)) (v : Fin l → Fin i → 𝕜), ∃ X : 𝓢(Mx i 𝕜 × Mx l 𝕜, ℂ),
  (∀ p, Integrable (fun u => Ψ (cL p.1 u v p.2)) (muM μ i l) ∧ X p = ∫ u, Ψ (cL p.1 u v p.2) ∂muM μ i l) ∧
  ∀ p, Integrable (fun u => MatrixFourierTransform₂ μ Ψ (cR p.1 u v p.2)) (muM μ i l) ∧ ∫ u, MatrixFourierTransform₂ μ Ψ (cR p.1 u v p.2) ∂muM μ i l = BlockPairFourierTransform μ X p
def GLProductIntegralConvergence : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (i l : ℕ) (X : Mx i 𝕜 × Mx l 𝕜 → ℂ) (θ : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ), IsContinuousRapidlyDecreasing₂ X → HasModerateGrowthTwoVariables θ →
  ∀ ρ₁ ρ₂ : ℝ, ∃ σ₀ : ℝ, ∀ σ₁ σ₂ : ℝ, σ₀ ≤ σ₁ → σ₀ ≤ σ₂ → ∀ e₁ e₂ : Bool, IntegrableOnGLProduct μ fun m₁ m₂ => X (m₁.val, m₂.val) *
    θ (if e₁ then m₁⁻¹ else m₁) (if e₂ then m₂⁻¹ else m₂) * ((md (dt m₁).val ^ (σ₁ + ρ₁) * md (dt m₂).val ^ (σ₂ + ρ₂) : ℝ) : ℂ)
