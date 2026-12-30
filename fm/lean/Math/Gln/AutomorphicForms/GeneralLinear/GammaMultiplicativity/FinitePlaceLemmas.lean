import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.SmoothingProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
def Mgl (u : Pl k) (w : GL (Fin n) (u.adicCompletion k) → ℂ) : Prop := ∃ (C : ℝ) (r : ℕ), ∀ g, ‖w g‖ ≤ C * localMatrixSize u g ^ r
def Sph (u : Pl k) (w : GL (Fin n) (u.adicCompletion k) → ℂ) : Prop := ∀ x ∈ KO u n, ∀ g, w (g * x) = w g

def LocalWhittakerSupport : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (n : ℕ) (c : k) ϖ (t : u.adicCompletion k) w, c ≠ 0 → Unif u ϖ → t ≠ 0 → IsLocalWhittakerType u c w → IsCongruenceRightInvariant u t w →
  ∃ C : ℤ, ∀ (l : Fin n → ℤ), ∀ κ ∈ KO u n, w (dg (fun j => ϖ ^ l j) * κ) ≠ 0 → ∀ i j : Fin n, i.val + 1 = j.val → -C ≤ l i - l j
def ExistsCutoffVector : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (u : Pl k) (m : ℕ) (c : k) ϖ (t₀ : u.adicCompletion k), c ≠ 0 → 0 < m → Unif u ϖ → t₀ ≠ 0 → ‖t₀‖ ≤ 1 →
  (∀ x : u.adicCompletion k, ‖x‖ ≤ ‖t₀‖ → psi (algebraMap k _ c * ev u x) = 1) → ∃ (μ : GL (Fin (m + 1)) (u.adicCompletion k) →₀ ℂ) (V : ℂ), LocalIntegralIsConstantMultiple u ϖ c t₀ μ V
def RamifiedTwistLocalIntegralEntire : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (u : Pl k) (m : ℕ) (c : k) ϖ sh sh' χ (μ : GL (Fin (m + 1)) (u.adicCompletion k) →₀ ℂ) (μ' : GL (Fin m) (u.adicCompletion k) →₀ ℂ), c ≠ 0 → 0 < m → Unif u ϖ →
  IsLocalWhittakerType u c sh → Sph u sh → IsLocalWhittakerType u (-c) sh' → Sph u sh' → IsChar χ → Ram u m χ → ∃ j : ℂ → ℂ, Differentiable ℂ j ∧ ∀ s, LocalTorusSeries u ϖ (lf u (act μ sh) (act μ' sh') (cu χ u) s) = j s
def LocalSeriesHolomorphicExtension : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (u : Pl k) (m : ℕ) (c : k) ϖ (t : u.adicCompletion k) (w : GL (Fin (m + 1)) (u.adicCompletion k) → ℂ) (w' : GL (Fin m) (u.adicCompletion k) → ℂ), c ≠ 0 → 0 < m → Unif u ϖ → t ≠ 0 → IsLocalWhittakerType u c w → IsCongruenceRightInvariant u t w → Mgl u w → IsLocalWhittakerType u (-c) w' → IsCongruenceRightInvariant u t w' → Mgl u w' →
  ∃ (K : ℕ) (ρ : ℝ) (f : ℂ → ℂ), 0 < ρ ∧ DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧ (∀ x, x ≠ 0 → ‖x‖ < ρ → f x = x ^ K * LocalPairPowerSeries u ϖ w w' (fun _ => 1) x) ∧
    ∀ χ e (s : ℂ), IsUnramifiedWithValueAt χ u e → ‖e * (q u : ℂ) ^ (-(s - 1 / 2))‖ < ρ → LocalTorusSeries u ϖ (lf u w w' (cu χ u) s) = LocalPairPowerSeries u ϖ w w' (fun _ => 1) (e * (q u : ℂ) ^ (-(s - 1 / 2)))
def LocalWhittakerFactorModerateGrowth : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (n r : ℕ) (c : k) (Φ : G k n → ℂ) w κ, HasModerateGrowthOfOrder r Φ → WhittakerFactorsAtPlace₂ v c Φ w κ → κ ≠ 0 → Mgl v w
def InvolutionPreservesLocalWhittaker : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (n : ℕ) (c : k) (t : u.adicCompletion k) w, (IsLocalWhittakerType u c w → IsLocalWhittakerType u c (w ∘ th)) ∧ (IsCongruenceRightInvariant u t w → IsCongruenceRightInvariant u t (w ∘ th)) ∧ (Mgl u w → Mgl u (w ∘ th)) ∧ (Sph u w → Sph u (w ∘ th)) ∧
  ∀ μ : GL (Fin n) (u.adicCompletion k) →₀ ℂ, act (μ.mapDomain transposeInverse₃) w ∘ th = act μ (w ∘ th)
def TranslatesPreserveLocalWhittaker : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (n : ℕ) (c : k) (t : u.adicCompletion k) w (μ : GL (Fin n) (u.adicCompletion k) →₀ ℂ), t ≠ 0 → (IsLocalWhittakerType u c w → IsLocalWhittakerType u c (act μ w)) ∧ (Mgl u w → Mgl u (act μ w)) ∧
  (IsCongruenceRightInvariant u t w → ∃ t', t' ≠ 0 ∧ ‖t'‖ ≤ ‖t‖ ∧ IsCongruenceRightInvariant u t' (act μ w))

end GeneralLinearForms.GammaMultiplicativity
