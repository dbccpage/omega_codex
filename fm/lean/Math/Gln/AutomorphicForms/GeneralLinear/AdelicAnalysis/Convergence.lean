import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

def H0 (k : Type) [Field k] [NumberField k] : Set (Ad k)ˣ := {a | ∀ v, ‖pv v a.val‖ = 1}

def IdelesWithGivenOrders : Prop := ∀ (k : Type) [Field k] [NumberField k], ∃ t : (Pl k →₀ ℤ) → (Ad k)ˣ, ∀ n, pinf (t n).val = 1 ∧
  ∀ v, ‖pv v (t n).val‖ = q v ^ (-n v)
def FinitePlacesEulerSumConverges : Prop := ∀ (k : Type) [Field k] [NumberField k] (σ : ℝ), 1 < σ → ∀ m : Pl k →₀ ℤ,
  Summable fun n : Pl k →₀ ℤ => if ∀ v, m v ≤ n v then Real.exp (-σ * n.sum fun v j => (j : ℝ) * Real.log (q v)) else 0
def DyadicProductSummable : Prop := ∀ (P : Type) [Fintype P] (σ : ℝ) (c : P → ℕ), 0 < σ → (∀ w, 1 ≤ c w ∧ c w ≤ 2) → ∃ N₀ : ℕ,
  Summable fun j : P → ℤ => ∏ w, (2 : ℝ) ^ (σ * c w * ((j w : ℝ) + 1)) / (1 + (2 : ℝ) ^ (j w)) ^ N₀
def ArchimedeanDecayIntegralFinite : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (σ : ℝ), 0 < σ → ∃ N : ℕ,
  ∫⁻ a in H0 k, ENNReal.ofReal (((1 + ‖pinf a.val‖) ^ N)⁻¹ * Real.exp (σ * ln a)) ∂Measure.haar < ⊤

end GeneralLinearForms.AdelicAnalysis
