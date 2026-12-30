import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.ParabolicInduction
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.IwasawaFlatSections
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

open GeneralLinearForms.JacquetFunctionals

def RankZeroWeakEquation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ f : GL (Fin 0) 𝕜 → ℂ, GG μ (MonoidHom.id _) [] f
def RankOneCharacterWeakEquation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (x : CharacterEntry) (c : ℂ), GG μ (MonoidHom.id _) [x] fun t : GL (Fin 1) 𝕜 => c * ch x (dt t)
def PrincipalSeriesConsTransformation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (l : ℕ) (x : CharacterEntry) (L' : List CharacterEntry), ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := 1 + l) (x :: L'), (∀ u g, f (hi u * g) = f g) ∧
  (∀ (t : GL (Fin 1) 𝕜) m₂ g, f (bl t m₂ * g) * mp t.val.det (-(l : ℂ) / 2) = f (bl 1 m₂ * g) * ch x (dt t)) ∧
  ∀ m₁ g, (fun m₂ : GL (Fin l) 𝕜 => f (bl m₁ m₂ * g) * mp m₂.val.det (((1 : ℕ) : ℂ) / 2)) ∈ NormalisedPrincipalSeries L'
def PrincipalSeriesModerateGrowth : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry), ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, LG (MonoidHom.id _) f
def PrincipalSeriesWeakEquation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (L : List CharacterEntry), L.length = n → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, GG μ (MonoidHom.id _) L f
def LieDerivativeUnderIntegral : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (X : Type) [MeasurableSpace X] (α : Measure X) (F : X → GL (Fin n) 𝕜 → ℂ), (∀ x, Sm (F x)) →
  (∀ w g, AEStronglyMeasurable (fun x => wordDerivative w (F x) g) α) → (∀ w (C : ℝ), ∃ b, Integrable b α ∧ ∀ x g, HasEntriesBoundedBy C g → ‖wordDerivative w (F x) g‖ ≤ b x) →
  Sm (fun g => ∫ x, F x g ∂α) ∧ ∀ w g, wordDerivative w (fun g => ∫ x, F x g ∂α) g = ∫ x, wordDerivative w (F x) g ∂α
def St_lint : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), Ctk (NormalisedPrincipalSeries L) l → ∀ (X : Type) [MeasurableSpace X] (α : Measure X)
  (ξ : X → GL (Fin n) 𝕜) (κ : X → ℂ), Measurable ξ → AEStronglyMeasurable κ α → (∀ r : ℕ, Integrable (fun x => κ x * (sz (ξ x) : ℂ) ^ r) α) → ∀ f ∈ NormalisedPrincipalSeries L,
    (fun g => ∫ x, κ x * f (g * ξ x) ∂α) ∈ NormalisedPrincipalSeries L ∧ l (fun g => ∫ x, κ x * f (g * ξ x) ∂α) = ∫ x, κ x * l (fun g => f (g * ξ x)) ∂α
def WhittakerFunctionWeakEquation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (L : List CharacterEntry), L.length = n → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∀ c : 𝕜, c ≠ 0 → GG μ (MonoidHom.id _) L (Wf μ c L f)
def WhittakerTypeModerateGrowth : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (c : 𝕜) (W : GL (Fin n) 𝕜 → ℂ), IsWhittakerTypeWithGauges c W → LG (MonoidHom.id _) W
def KernelsOfShiftedList : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (i : ℤ) (k₀ : 𝕜ˣ → ℂ) (x : CharacterEntry) (L : List CharacterEntry), IsRapidDecayAtZeroAndInfinity k₀ →
  (leftListKernel μ i k₀ (L.map (· + x)) = fun t => leftListKernel μ (i + x.1) (fun u => k₀ u * ch x u) L t / ch x t) ∧
  rightListKernel μ i k₀ (L.map (· + x)) = fun t => rightListKernel μ (i + x.1) (fun u => k₀ u * ch x u) L t / ch x t

end GeneralLinearForms.ArchimedeanRankinSelberg
