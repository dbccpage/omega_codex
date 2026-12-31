import Gln.AutomorphicForms.GeneralLinear.CharacterExtension.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.TwistsAndSmoothing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SmoothVectors₃
section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
def ht0 (y : GL (Fin n) (EE k)) : ℝ := ‖y.val‖ + ‖y.inv‖
def Mod (φ : G k n → ℂ) : Prop := ∀ g, ∃ (C : ℝ) (N : ℕ), ∀ y, ‖φ (jE y * g)‖ ≤ C * ht0 y ^ N
end
def DetTwistPreservesCuspForms : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (φ : G k n → ℂ) (x : ℝ), (IsCuspidalFunction₂ φ → IsCuspidalFunction₂ fun g => φ g * Real.exp (-x * lnd g)) ∧
  (∀ v a, Sat v φ a → Sat v (fun g => φ g * Real.exp (-x * lnd g)) (a.map (· * ((q v ^ x : ℝ) : ℂ)))) ∧
  (∀ M, Lev Set.univ M φ → Lev Set.univ M fun g => φ g * Real.exp (-x * lnd g)) ∧
  (0 < n → Mod φ → Mod fun g => φ g * Real.exp (-x * lnd g))
def SmoothingByConvolution : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) η (S : Set (Pl k)) (a : Sys k) (φ : G k n → ℂ) M, Continuous φ → φ ≠ 0 → In η S a φ →
  Lev Set.univ M φ → ∃ (ψ : G k n → ℂ) (K : Set (GL (Fin n) (EE k))) (ε : ℝ), Continuous ψ ∧ ψ ≠ 0 ∧ In η S a ψ ∧ Lev Set.univ M ψ ∧
    IsCompact K ∧ 0 < ε ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ g (B : ℝ) (c : GL (Fin n) (EE k)), (∀ y ∈ K, ‖φ (g * jE y)‖ ≤ B) →
      (c.val - 1) * (c.val - 1) = 0 → N * ‖c.val - 1‖ ≤ ε →
      ‖∑ j ∈ Finset.range (N + 1), (-1) ^ j * (N.choose j : ℂ) * ψ (g * jE (c ^ j))‖ ≤ C * B * ‖c.val - 1‖ ^ N

end GeneralLinearForms.TwistsAndSmoothing
