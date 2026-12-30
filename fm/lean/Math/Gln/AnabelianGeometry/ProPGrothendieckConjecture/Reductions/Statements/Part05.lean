import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HilbertEigenformVarieties.Part01

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions
open Filter Topology HilbertEigenformVarieties
def TorusEmbeddingLifting : Prop := ∀ (g N : ℕ) (Λ : AddSubgroup (TorusAmbientSpace g)) (Θ : TorusAmbientSpace g → Fin N → ℂ) (B : Module.Basis (Fin (2 * g)) ℝ (TorusAmbientSpace g)), (Submodule.span ℤ (Set.range B)).toAddSubgroup = Λ → ContDiff ℂ 1 Θ →
  (∀ z, Θ z ≠ 0 ∧ (∀ w, (∃ c : ℂ, Θ w = c • Θ z) ↔ w - z ∈ Λ) ∧ ∀ v (c : ℂ), fderiv ℂ Θ z v = c • Θ z → v = 0) → ∀ y₀ ≠ 0, (∃ᶠ y in 𝓝 y₀, ∃ z, ∃ c : ℂ, Θ z = c • y) →
    ∃ R : (Fin N → ℂ) → TorusAmbientSpace g, ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℂ R y ∧ ∀ z (c : ℂ), Θ z = c • y → R y - z ∈ Λ
def AdditiveDifferentiableLiftLinear : Prop := ∀ (g : ℕ) (Λ : AddSubgroup (TorusAmbientSpace g)) [DiscreteTopology Λ] (a : TorusAmbientSpace g →+ TorusAmbientSpace g ⧸ Λ) (R : TorusAmbientSpace g → TorusAmbientSpace g), (∀ᶠ x in 𝓝 0, DifferentiableAt ℂ R x ∧ a x = R x) →
  ∃ f : Module.End ℂ (TorusAmbientSpace g), ∀ x, a x = (f x : TorusAmbientSpace g)
def TA : Prop := ∀ F g (A : AV F g), A.to.IsAlgebraicAction
def OfA : Prop := TorusEmbeddingLifting → AdditiveDifferentiableLiftLinear → TA
end ProPGrothendieck.GrothendieckReductions
