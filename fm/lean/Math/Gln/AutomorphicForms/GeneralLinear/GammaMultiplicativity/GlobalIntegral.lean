import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.Defs
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.FourierWhittakerExpansion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def St_lap : Prop := ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (l : X → ℝ) (F : X → ℂ), Measurable l → (∀ σ : ℝ, Integrable (fun x => F x * exp (σ * l x)) μ) →
  Differentiable ℂ fun s : ℂ => ∫ x, F x * exp (s * l x) ∂μ
def DiagonalElementHeightBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ), ∃ e e' : ℕ, ∀ M : (Ad k)ˣ, ∃ C : ℝ, ∀ t : Fin m → (Ad k)ˣ, (∀ i, IsIntegralAdele₂ (M.val * (rt t i).val)) →
  hh (dg t : G k m) ≤ C * ∏ i, ((1 + ‖pinf (rt t i).val‖) ^ e * Real.exp (-e' * ln (rt t i)))
def GaugeLinearCombination : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (A B : G k m → ℂ) (a b : ℂ), IsGaugeDominated A → IsGaugeDominated B → IsGaugeDominated fun h => a * A h + b * B h
def St_hNk : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ), ∃ C : ℝ, ∀ h y : G k m, Uni y → ∃ γ, Uni γ ∧ hh (rat γ * h) ≤ C * hh (y * h)
def GaugeIntegrableFarRight : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (A : G k m → ℂ) (r : ℕ), IsGaugeDominated A → ∃ σ₀ : ℝ, ∀ σ ≥ σ₀,
  ∫⁻ h, ‖A h‖ₑ * ENNReal.ofReal (hN h ^ r * Real.exp (σ * lnd h)) ∂qm k m 0 < ⊤
def WhittakerProductIntegrable : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (A Ξ : G k m → ℂ) (r : ℕ), Measurable A → IsUnipotentEquivariant₃ c A → HasModerateGrowthOfOrder r Ξ → IsInvariantRationalUnipotentFromRow m Ξ →
  ∫⁻ h, ‖A h‖ₑ * ENNReal.ofReal (hN h ^ r) ∂qm k m 0 < ⊤ → Integrable (fun g => A g * Ξ g) (qm k m 0) ∧ Integrable (fun g => A g * co (-c) 0 Ξ g) (qm k m 0) ∧ ∫ g, A g * Ξ g ∂qm k m 0 = ∫ g, A g * co (-c) 0 Ξ g ∂qm k m 0
def GlobalIntegralUnfolding : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (A : G k m → ℂ) (r : ℕ), IsGaugeDominated A → IsUnipotentEquivariant₃ c A → ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → ∀ Ξ : G k m → ℂ, HasModerateGrowthOfOrder r Ξ → IsInvariantRationalUnipotentFromRow m Ξ →
  Integrable (fun g => sumOverUnipotentCosets A g * Ξ g * exp (s * lnd g)) (qm k m m) ∧ ∫ g, sumOverUnipotentCosets A g * Ξ g * exp (s * lnd g) ∂qm k m m = zt (-c) A Ξ s
def GlobalIntegralUnfoldingFarRight : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) χ (r : ℕ) u₁, c ≠ 0 → Gd u₁ c Φ → HasModerateGrowthOfOrder r Ξ → IsInvariantRationalUnipotentFromRow m Ξ → IsChar χ →
  ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Integrable (fun h => Φ (up m.le_succ h) * tw Ξ χ h * exp ((s - 1 / 2) * lnd h)) (qm k m m) ∧
    ∫ h, Φ (up m.le_succ h) * tw Ξ χ h * exp ((s - 1 / 2) * lnd h) ∂qm k m m = UnfoldedPairIntegral c Φ Ξ χ s
def GlobalIntegralFunctionalEquation : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) χ (r : ℕ) u₁, c ≠ 0 → Gd u₁ c Φ → Gd u₁ c (Φ ∘ transposeInverse₃) → HasModerateGrowthOfOrder r Ξ → IsInvariantRationalUnipotentFromRow m Ξ → IsChar χ →
  ∃ (E : ℂ → ℂ) (σ : ℝ), Differentiable ℂ E ∧ ∀ s : ℂ, σ < s.re → E s = UnfoldedPairIntegral c Φ Ξ χ s ∧ E (1 - s) = UnfoldedPairIntegral c (Φ ∘ transposeInverse₃) (Ξ ∘ transposeInverse₃) (ci χ) s
def WhittakerOfDualFunction : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (Φ : G k n → ℂ), Continuous Φ → IsInvariantRationalUnipotentFromRow n Φ →
  ∀ g, co c 0 (Φ ∘ transposeInverse₃) g = co (-c) 0 Φ (wl n * transposeInverse₃ g) ∧ co (-c) 0 Φ g = co c 0 Φ (dg (fun i => (-1) ^ i.val) * g)
def GlobalIntegralFactorisation₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (P : Finset (Pl k)) (ϖ : ∀ u : Pl k, (u.adicCompletion k)ˣ) (F Fo : G k m → ℂ) f, (∀ u, Unif u (ϖ u)) → FactorsOverPlaces P F f Fo → (∀ u ∈ P, SmN u (f u)) →
  Measurable F → Measurable Fo → IsInvariantUnipotentTrivialColumns 0 Fo → Integrable F (qm k m 0) → ∫ h, F h ∂qm k m 0 = (∏ u ∈ P, LocalTorusSeries u (ϖ u) (f u)) * ∫ h in {h | ∀ u ∈ P, NK u h}, Fo h ∂qm k m 0

end GeneralLinearForms.GammaMultiplicativity
