import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Defs

open Filter Complex MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters

def Pol (Z : ℂ → ℂ) (s₁ : ℂ) (p : ℕ) : Prop := ∃ (σ : ℝ) (D E : ℂ → ℂ), Differentiable ℂ D ∧ Differentiable ℂ E ∧
  (∀ s : ℂ, σ < s.re → Z s * D s = E s) ∧ analyticOrderAt E s₁ ≠ ⊤ ∧ analyticOrderAt E s₁ + p ≤ analyticOrderAt D s₁

def PoleIndependentOfEntireQuotient : Prop := ∀ (Z : ℂ → ℂ) (s₁ : ℂ) (p : ℕ) (σ : ℝ) (D E : ℂ → ℂ), Pol Z s₁ p → Differentiable ℂ D → Differentiable ℂ E →
  (∀ s : ℂ, σ < s.re → Z s * D s = E s) → analyticOrderAt D s₁ ≠ ⊤ → analyticOrderAt E s₁ ≠ ⊤ ∧ analyticOrderAt E s₁ + p ≤ analyticOrderAt D s₁
def ProductPoleOrderOfVanishing : Prop := ∀ (ι : Type) [Fintype ι] (Z : ι → ℂ → ℂ) (p : ι → ℕ) (H H₀ : ℂ → ℂ) (s₁ : ℂ) (σ : ℝ), 0 < s₁.re → (∀ i, Pol (Z i) s₁ (p i)) →
  DifferentiableOn ℂ H {s | 0 < s.re} → DifferentiableOn ℂ H₀ {s | 0 < s.re} → (∀ s : ℂ, σ < s.re → ∏ i, Z i s ≠ 0 → H s = (∏ i, Z i s) * H₀ s) →
  ((∑ i, p i : ℕ) : ℕ∞) ≤ analyticOrderAt H₀ s₁
def St_par : Prop := ∀ (X Y : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] (l : Measure X) (S : Set X) (U : Set Y)
  (K : X → Y → ℂ → ℂ), IsCompact S → l S < ⊤ → IsOpen U → ContinuousOn (fun p : X × Y × ℂ => K p.1 p.2.1 p.2.2) (S ×ˢ U ×ˢ Set.univ) →
  (∀ x ∈ S, ∀ y ∈ U, Differentiable ℂ (K x y)) →
  ContinuousOn (fun p : Y × ℂ => ∫ x in S, K x p.1 p.2 ∂l) (U ×ˢ Set.univ) ∧ ∀ y ∈ U, Differentiable ℂ fun s => ∫ x in S, K x y s ∂l
def WeightedIntegralOfEntireFamilyNonzero : Prop := ∀ (Y : Type) [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y] (l : Measure Y) (U : Set Y) (y₀ : Y) (K : Y → ℂ → ℂ) (s₁ : ℂ),
  IsOpen U → y₀ ∈ U → ContinuousOn (fun p : Y × ℂ => K p.1 p.2) (U ×ˢ Set.univ) → (∀ y ∈ U, Differentiable ℂ (K y)) → analyticOrderAt (K y₀) s₁ ≠ ⊤ →
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Y → ℝ, Measurable w → (∀ y, 0 ≤ w y) → (∀ y, w y ≠ 0 → dist y y₀ < ε) → Integrable w l → 0 < ∫ y, w y ∂l →
    Differentiable ℂ (fun s => ∫ y, w y * K y s ∂l) ∧ analyticOrderAt (fun s => ∫ y, w y * K y s ∂l) s₁ ≤ analyticOrderAt (K y₀) s₁

end GeneralLinearForms.ArchimedeanParameters
