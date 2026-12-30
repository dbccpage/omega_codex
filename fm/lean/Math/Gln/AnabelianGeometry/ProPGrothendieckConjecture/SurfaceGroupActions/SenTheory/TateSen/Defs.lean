import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
def TMb : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ForAllCompleteActionRings fun G E _ _ _ => ∀ [NormedAlgebra ℚ_[p] E] κ χ k e H 𝒩 (δ : ℝ) (u : G → E) (g : G), TateSenConditions p (⊤ : Subring E) κ χ k e H 𝒩 → δ * p ^ 6 ≤ 1 →
  (∀ s t, u (s * t) = u s * s • u t) → IsContinuousAtOne 𝒩 u → (∀ s, ‖u s - 1‖ ≤ δ) → (∀ s ∈ H, u s = 1) → (∀ s, ∀ t ∈ χ.ker, t • u s = u s) → κ g = 0 → (χ g : ℤ_[p]) = 1 + e → g • u g = u g →
  ∃ θ Θ, IsDecompletedCocycle p (fun s x => s • x) κ χ e u 1 θ Θ ∧ ‖θ‖ ≤ p ^ k * δ ∧ ‖Θ‖ ≤ p ^ k * δ
def GeneratorPowersDense : Prop := ∀ (p : ℕ) [Fact p.Prime] (G E : Type) [Group G] [NormedRing E] [MulSemiringAction G E] (X : Subring E) (κ : G → ℤ_[p]) χ k e H 𝒩, TateSenConditions p X κ χ k e H 𝒩 →
  H.Normal ∧ (∃ t, κ t = p ^ k ∧ χ t = 1) ∧ (∃ g, κ g = 0 ∧ (χ g : ℤ_[p]) = 1 + e) ∧ ∀ t g s : G, κ t = p ^ k → χ t = 1 → κ g = 0 → (χ g : ℤ_[p]) = 1 + e → ∀ N ∈ 𝒩, ∀ ε > (0 : ℝ),
    ∃ i j : ℕ, ∃ a ∈ H, ∃ n ∈ N, s = t ^ i * g ^ j * a * n ∧ (χ s = 1 → j = 0) ∧ (κ s = 0 → i = 0) ∧ ‖κ s - i * p ^ k‖ ≤ ε ∧ ‖(χ s : ℤ_[p]) - (1 + e) ^ j‖ ≤ ε
def ExponentialIntertwiners : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [NormedRing E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E], p ≠ 2 → ‖(1 : E)‖ ≤ 1 →
  ∀ x : E, ‖x‖ ≤ (p : ℝ)⁻¹ → (∀ y b : E, ‖y‖ ≤ (p : ℝ)⁻¹ → ‖b * exp x - exp y * b‖ = ‖b * x - y * b‖) ∧
    ∀ (E' : Type) [Ring E'] [Algebra ℚ_[p] E'] [TopologicalSpace E'] [IsTopologicalRing E'] [T2Space E'] (f : E →+* E'), Continuous f → f (exp x) = exp (f x)
def IntegralEigenbasisCriterion : Prop := ∀ (C : Type) [Field C] [CharZero C] (n : ℕ) (w : Fin n → ℤ) (Θ : Matrix (Fin n) (Fin n) C),
  (∃ P : GL (Fin n) C, Θ * P = P * Matrix.diagonal fun i => (w i : C)) ↔ Θ.charpoly = ∏ i, (X - (w i : C[X])) ∧ aeval Θ (∏ k ∈ Finset.univ.image w, (X - (k : C[X]))) = 0
end ProPGrothendieck.SenTheoryCharts
