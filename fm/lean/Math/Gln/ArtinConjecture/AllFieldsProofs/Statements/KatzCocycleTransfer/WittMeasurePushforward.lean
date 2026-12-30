import Mathlib
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Statement
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.PartialFourierDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.Z.X

def HeadDistPush : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [NumberField E] (n : Type) [Fintype n] (Y : Type) [TopologicalSpace Y]
    (g : (n → ArtinSoluble.Z.K.Af E) → Y), IsHomeomorph g → ∀ μ : ArtinSoluble.Z.K.AdelicDistribution E p n, ArtinSoluble.Z.K.IsDist μ →
    ∀ w ∈ ArtinSoluble.Z.K.Witt p, ∃ ν : (Y → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ArtinSoluble.X.Katz.IsDist ν ∧ ∀ f, ν f = w * μ (f ∘ g)

end ArtinAllFieldsProofs.Z.X
