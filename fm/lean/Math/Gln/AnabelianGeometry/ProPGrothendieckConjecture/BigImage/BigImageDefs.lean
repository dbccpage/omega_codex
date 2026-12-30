import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CohomologyStatements

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix Multiplicative
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries)
open scoped Kronecker
def HasBigAdjointSpan {K m : Type} [Field K] [Fintype m] [DecidableEq m] (S : Set (Matrix m m K)) : Prop := (Fintype.card m ^ 2 - 1) ^ 2 + 1 ≤ Module.finrank K (Submodule.span K ((fun a => a ⊗ₖ a.adjugateᵀ) '' S))
section
variable (p : ℕ) [Fact p.Prime] {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] (α : G →* MulAut Q)
def KernelOfAllForms (Q : Type) [Group Q] [TopologicalSpace Q] : Set Q := {y | ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → l y = 1}
def ActsByTorelliElements (N : Subgroup G) : Prop := ∀ g ∈ N, ∀ y, y⁻¹ * α g y ∈ KernelOfAllForms p Q
def HasRootOfInnerSeenByFixedForm : Prop := ∃ (a : G) (y : Q) (l : Q →* Multiplicative ℤ_[p]), Continuous l ∧ α a ^ p = MulAut.conj y ∧ (∀ z, l (α a z) = l z) ∧ ¬ (p : ℤ_[p]) ∣ (l y).toAdd
variable {p}
def IsTwistedCohomologyAction {N : Subgroup G} {r : ℕ} (ψ : Q →* ℂ_[p]) (ρ : N →* Matrix (Fin r) (Fin r) ℂ_[p]) : Prop := ∃ θ : (Q → ℂ_[p]) →ₗ[ℂ_[p]] Fin r → ℂ_[p], (ContinuousTwistedCocycles ψ).map θ = ⊤ ∧ ∀ c ∈ ContinuousTwistedCocycles ψ, (θ c = 0 ↔ c ∈ TwistedCoboundaries ψ) ∧ ∀ n : N, θ (c ∘ α n⁻¹) = ρ n *ᵥ θ c
variable (p)
def BigImageAtGeneralCharacters : Prop := ∀ N : Subgroup G, ActsByTorelliElements p α N → (∀ N', ActsByTorelliElements p α N' → N' ≤ N) → ∃ S : Finset Q, (∀ y ∈ S, y ∉ KernelOfAllForms p Q) ∧ ∀ ψ : Q →* ℂ_[p], IsLocallyConstant ψ → (∀ y ∈ S, ψ y ≠ 1) → ∀ r (ρ : N →* Matrix (Fin r) (Fin r) ℂ_[p]), IsTwistedCohomologyAction α ψ ρ → HasBigAdjointSpan (Set.range ρ)
def NoLineKeepsTraces : Prop := ∀ (N : Subgroup G) (l : Q →* Multiplicative ℤ_[p]), N.Normal → ActsByTorelliElements p α N → Continuous l → (∃ ψ : Q →* ℂ_[p], IsLocallyConstant ψ ∧ ψ ≠ 1 ∧ ∃ (r : ℕ) (ρ : N →* Matrix (Fin r) (Fin r) ℂ_[p]), IsTwistedCohomologyAction α ψ ρ ∧ Submodule.span ℂ_[p] (Set.range ρ) = ⊤) →
  (∀ η ψ : Q →* ℂ_[p], IsLocallyConstant η → IsLocallyConstant ψ → l.ker ≤ η.ker → ψ ≠ 1 → η * ψ ≠ 1 → ∀ r (ρ ρ' : N →* Matrix (Fin r) (Fin r) ℂ_[p]), IsTwistedCohomologyAction α ψ ρ → IsTwistedCohomologyAction α (η * ψ) ρ' → ∀ n, (ρ n).trace = (ρ' n).trace) → l = 1
end
end ProPGrothendieck.BigImage₂
