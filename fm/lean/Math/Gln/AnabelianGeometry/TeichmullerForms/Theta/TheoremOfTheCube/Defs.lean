import Gln.AnabelianGeometry.TeichmullerForms.Theta.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open Filter MeasureTheory Nil Siegel

variable {p : ℕ} [Fact p.Prime] {U : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]

structure IsLagrangian {n : Type} [Fintype n] (δ : ℚ_[p]) (ι : U →ₗ[ℚ_[p]] n ⊕ n → ℚ_[p]) : Prop where
  injective : Function.Injective ι
  card_eq : Fintype.card n = Module.finrank ℚ_[p] U
  pairing_eq : ∀ y z, pairing (ι y) (ι z) = 0
  independent : LinearIndependent ℚ fun i => LinearMap.proj i ∘ₗ ι
  smul_mem : ∀ ξ ∈ coordSpan ι, δ • ξ ∈ coordSpan ι

structure IsPureComponent (δ : ℚ_[p]) (F : U → Qbar) : Prop where
  isFraction : IsFraction p F
  ne_zero : ∀ᶠ y in conull U, F y ≠ 0
  limit : ∀ᵐ σ : Embedding, ∃ (n : Type) (_ : Fintype n) (ι : U →ₗ[ℚ_[p]] n ⊕ n → ℚ_[p]) (G : U → ℂ),
    IsLagrangian δ ι ∧ IsNilsequence (thetaCurvature ι) G ∧ HasBase (coordSpan ι) (thetaCurvature ι) G ∧
      HasLimit σ F G

end MainClauses.AnabelianReciprocity.Forms.Theta
