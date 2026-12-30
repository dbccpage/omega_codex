import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.HodgeTateDecomposition

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.BothWeights
open Descent Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism
open scoped TensorProduct

section
variable {k L G : Type} [Field k] [Field L] [Algebra k L] [Group G] (t r : L)

def differentialFormAction (γ : L ≃ₐ[k] L) : Module.End k L := .mulRight k (r * derivative k t (γ t) / γ r) ∘ₗ γ.toLinearMap

theorem differentialFormAction_apply (γ : L ≃ₐ[k] L) (y : L) : differentialFormAction t r γ y = γ y * (r * derivative k t (γ t) / γ r) := rfl

def eigenforms (ρ : G →* L ≃ₐ[k] L) (ψ : G →* kˣ) : Submodule k L :=
  polar k t ⊓ ⨅ γ, (differentialFormAction t r (ρ γ)).eigenspace (ψ γ)

theorem mem_eigenforms {t r y : L} {ρ : G →* L ≃ₐ[k] L} {ψ : G →* kˣ} :
    y ∈ eigenforms t r ρ ψ ↔ y ∈ polar k t ∧ ∀ γ, differentialFormAction t r (ρ γ) y = (ψ γ : k) • y := by
  simp [eigenforms]

end

structure HodgeTateMap {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
    (Y : Curve p (PadicAlgCl p) P) (t r : Y.F) where
  map : (P → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] ⊗[PadicAlgCl p] Y.F
  mem {β} : IsCharacter ⊤ β → map β ∈ (polar (PadicAlgCl p) t).baseChange ℂ_[p]
  surjective {y} : y ∈ polar (PadicAlgCl p) t → ∃ β, IsCharacter ⊤ β ∧ map β = 1 ⊗ₜ y
  eq_zero_iff {β} : IsCharacter ⊤ β → (map β = 0 ↔ β ∈ weightZero (localAut Y) ⊤)
  equivariant (γ : Y.F ≃ₐ[PadicAlgCl p] Y.F) (ε : Y.E ≃ₐ[PadicAlgCl p] Y.E) (α : MulAut P) {β} : Continuous α →
    (∀ y : Y.F, ε y = γ y) → (∀ x y, ε (x • y) = α x • ε y) → IsCharacter ⊤ β →
    map β = (differentialFormAction t r γ).baseChange ℂ_[p] (map (β ∘ α))

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.BothWeights
