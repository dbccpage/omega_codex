import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.SliceLemma

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

def WeakEquationOfAtOne : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (kL kR : 𝕜ˣ → ℂ) (φ : GL (Fin n) 𝕜 → ℂ),
  (∀ a Ψ, FEa μ (MonoidHom.id _) kL kR φ a Ψ 1) → FEk μ (MonoidHom.id _) kL kR φ
def St_smear : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ) (kL kR : 𝕜ˣ → ℂ), LG j w → IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR →
  (∀ k, IsRapidDecayAtZeroAndInfinity k → FEk μ j (cvU μ k kL) (cvU μ k kR) w) → FEk μ j kL kR w
def WeakEquationTwoVariables : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (i l : ℕ) (θ : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) (P₁ Q₁ P₂ Q₂ : 𝕜ˣ → ℂ), HasModerateGrowthTwoVariables θ → IsRapidDecayAtZeroAndInfinity P₁ → IsRapidDecayAtZeroAndInfinity Q₁ → IsRapidDecayAtZeroAndInfinity P₂ → IsRapidDecayAtZeroAndInfinity Q₂ →
  (∀ m₂ a Ψ, FEa μ (MonoidHom.id _) P₁ Q₁ (fun m₁ => θ m₁ m₂) a Ψ 1) → (∀ m₁ a Ψ, FEa μ (MonoidHom.id _) P₂ Q₂ (fun m₂ => θ m₁ m₂) a Ψ 1) →
  ∀ (X : 𝓢(Mx i 𝕜 × Mx l 𝕜, ℂ)) (b₁ b₂ : 𝕜ˣ),
    GeneralLinearIntegral μ (fun m₁ => GeneralLinearIntegral μ fun m₂ => X (m₁.val, m₂.val) * θ m₁ m₂ * (P₁ (b₁ * dt m₁) * P₂ (b₂ * dt m₂)) * ((md (dt m₁).val ^ (((i : ℝ) - 1) / 2) : ℝ) * (md (dt m₂).val ^ (((l : ℝ) - 1) / 2) : ℝ))) =
    GeneralLinearIntegral μ fun m₁ => GeneralLinearIntegral μ fun m₂ => BlockPairFourierTransform μ X (m₁.val, m₂.val) * θ m₁⁻¹ m₂⁻¹ * (Q₁ (b₁ / dt m₁) * Q₂ (b₂ / dt m₂)) * ((md (dt m₁).val ^ (((i : ℝ) + 1) / 2) : ℝ) * (md (dt m₂).val ^ (((l : ℝ) + 1) / 2) : ℝ))
def St_two : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (i l : ℕ) (θ : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) (P₁ Q₁ P₂ Q₂ : 𝕜ˣ → ℂ), HasModerateGrowthTwoVariables θ → IsRapidDecayAtZeroAndInfinity P₁ → IsRapidDecayAtZeroAndInfinity Q₁ → IsRapidDecayAtZeroAndInfinity P₂ → IsRapidDecayAtZeroAndInfinity Q₂ →
  (∀ m₂ a Ψ, FEa μ (MonoidHom.id _) P₁ Q₁ (fun m₁ => θ m₁ m₂) a Ψ 1) → (∀ m₁ a Ψ, FEa μ (MonoidHom.id _) P₂ Q₂ (fun m₂ => θ m₁ m₂) a Ψ 1) →
  ∀ (X : 𝓢(Mx i 𝕜 × Mx l 𝕜, ℂ)) (a : 𝕜ˣ),
    GeneralLinearIntegral μ (fun m₁ => GeneralLinearIntegral μ fun m₂ => X (m₁.val, m₂.val) * θ m₁ m₂ * cvU μ P₁ P₂ (a * (dt m₁ * dt m₂)) * ((md (dt m₁).val ^ (((i : ℝ) - 1) / 2) : ℝ) * (md (dt m₂).val ^ (((l : ℝ) - 1) / 2) : ℝ))) =
    GeneralLinearIntegral μ fun m₁ => GeneralLinearIntegral μ fun m₂ => BlockPairFourierTransform μ X (m₁.val, m₂.val) * θ m₁⁻¹ m₂⁻¹ * cvU μ Q₁ Q₂ (a / (dt m₁ * dt m₂)) * ((md (dt m₁).val ^ (((i : ℝ) + 1) / 2) : ℝ) * (md (dt m₂).val ^ (((l : ℝ) + 1) / 2) : ℝ))
def WeakEquationParabolicInduction : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (i l : ℕ) (φ : GL (Fin (i + l)) 𝕜 → ℂ) (P₁ Q₁ P₂ Q₂ : 𝕜ˣ → ℂ), IsRapidDecayAtZeroAndInfinity P₁ → IsRapidDecayAtZeroAndInfinity Q₁ → IsRapidDecayAtZeroAndInfinity P₂ → IsRapidDecayAtZeroAndInfinity Q₂ →
  LG (MonoidHom.id _) φ → (∀ u g, φ (hi u * g) = φ g) →
  (∀ m₂ g, FEk μ (MonoidHom.id _) P₁ Q₁ fun m₁ : GL (Fin i) 𝕜 => φ (bl m₁ m₂ * g) * mp m₁.val.det (-(l : ℂ) / 2)) →
  (∀ m₁ g, FEk μ (MonoidHom.id _) P₂ Q₂ fun m₂ : GL (Fin l) 𝕜 => φ (bl m₁ m₂ * g) * mp m₂.val.det ((i : ℂ) / 2)) →
  FEk μ (MonoidHom.id _) (cvU μ P₁ P₂) (cvU μ Q₁ Q₂) φ
def DiagonalBlockModerateGrowth : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (i l : ℕ) (φ : GL (Fin (i + l)) 𝕜 → ℂ) (s₁ s₂ : ℂ) (g : GL (Fin (i + l)) 𝕜), LG (MonoidHom.id _) φ →
  HasModerateGrowthTwoVariables fun m₁ m₂ => φ (bl m₁ m₂ * g) * mp m₁.val.det s₁ * mp m₂.val.det s₂

end GeneralLinearForms.ArchimedeanRankinSelberg
