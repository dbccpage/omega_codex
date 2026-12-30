import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Defs
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

def DecompletedCocycleOperatorsAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime], 2 ≤ p → ForAllCompleteActionRings fun G E _ _ _ => ∀ [NormedAlgebra ℚ_[p] E] κ χ k e H 𝒩 (δ : ℝ) (u : G → E) (g : G), TateSenConditions p (⊤ : Subring E) κ χ k e H 𝒩 → δ * p ^ 6 ≤ 1 →
  (∀ s t, u (s * t) = u s * s • u t) → IsContinuousAtOne 𝒩 u → (∀ s, ‖u s - 1‖ ≤ δ) → (∀ s ∈ H, u s = 1) → (∀ s, ∀ t ∈ χ.ker, t • u s = u s) → κ g = 0 → (χ g : ℤ_[p]) = 1 + e → g • u g = u g →
  ∃ θ Θ, IsDecompletedCocycleAtEveryPrime p (fun s x => s • x) κ χ e u 1 θ Θ ∧ ‖θ‖ ≤ p ^ k * δ ∧ ‖Θ‖ ≤ p ^ k * δ

def ExponentialIntertwinersAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [NormedRing E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E], 2 ≤ p → ‖(1 : E)‖ ≤ 1 →
  ∀ x : E, ‖x‖ ≤ ((p : ℝ)⁻¹ ^ 2) → (∀ y b : E, ‖y‖ ≤ ((p : ℝ)⁻¹ ^ 2) → ‖b * exp x - exp y * b‖ = ‖b * x - y * b‖) ∧
    ∀ (E' : Type) [Ring E'] [Algebra ℚ_[p] E'] [TopologicalSpace E'] [IsTopologicalRing E'] [T2Space E'] (f : E →+* E'), Continuous f → f (exp x) = exp (f x)

end ProPGrothendieck.SenTheoryCharts
