import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EisensteinKroneckerDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Filter Topology

namespace ArtinAllFieldsProofs.WittBasisExpansion
open ArtinSoluble.L.Op (Witt)

def NodeRetractW : Prop := ∀ {p : ℕ} [Fact p.Prime] {Λ A B : Type} (D : Λ → A → Witt p) (D' : Λ → B → Witt p),
  (∀ t : B →₀ Witt p, (∃ β, IsUnit (t β)) → ∃ l, ‖t.sum fun β c => (c : ℂ_[p]) * D' l β‖ = 1) →
  ∃ γ : B → A → Witt p, (∀ α, Tendsto (γ · α) cofinite (𝓝 0)) ∧
    ∀ (t : A → ℂ_[p]) (t' : B → ℂ_[p]), (∀ α, t α ∈ Witt p) → (∀ β, t' β ∈ Witt p) →
      Tendsto t cofinite (𝓝 0) → Tendsto t' cofinite (𝓝 0) →
      (∀ l, ∑' α, (D l α : ℂ_[p]) * t α = ∑' β, (D' l β : ℂ_[p]) * t' β) → ∀ β, ∑' α, (γ β α : ℂ_[p]) * t α = t' β

end ArtinAllFieldsProofs.WittBasisExpansion
