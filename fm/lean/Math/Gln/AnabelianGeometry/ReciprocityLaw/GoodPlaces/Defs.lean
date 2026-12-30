import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open Matrix

def rootPart {k : Type} [Field k] {N : ℕ} (A : Matrix (Fin N) (Fin N) k) :
    Submodule k (Fin N → k) :=
  ⨆ n : ℕ+, Module.End.maxGenEigenspace (toLin' (A ^ (n : ℕ))) 1

namespace Extension
variable {K : Type} [Field K]

def Nondegenerate (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (Y : X.Level) (V : Y.Layer ℓ), ∃ σ, rootPart (V.ρ σ).val = ⊥

def Level.Layer.ExtendsTo {X : Extension K} {Y : X.Level} {ℓ : ℕ} [Fact ℓ.Prime] (V : Y.Layer ℓ)
    (ρ : X.E →ₜ* GL (Fin V.N) ℚ_[ℓ]) : Prop :=
  ∀ e, ∀ x ∈ Y.geom, V.cls (e * x * e⁻¹) = (ρ e).val *ᵥ V.cls x

end Extension
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
