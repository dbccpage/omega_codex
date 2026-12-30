import Gln.AnabelianGeometry.ReciprocityLaw.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField Filter Matrix

def HasCoinvariants {K : Type} [Field K] {ℓ N : ℕ} [Fact ℓ.Prime]
    (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]) : Prop :=
  ∃ f : Fin N → ℚ_[ℓ], f ≠ 0 ∧ ∀ σ, f ᵥ* (ρ σ).val = f

namespace Extension
variable {K : Type} [Field K] (X : Extension K)

abbrev withCusps (C : Set (Subgroup X.E)) : Extension K := { X with cuspGroups := C }

def HodgeTateAt (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Y : (X.withCusps ∅).Level) (V : Y.Layer p) (ι : AlgebraicClosure Y.L →+* ℂ_[p]),
    hodgeTatePart V.ρ ι 0 ⊔ hodgeTatePart V.ρ ι 1 = ⊤

def IsHodgeTate : Prop := ∀ᶠ p : ℕ in cofinite, ∀ [Fact p.Prime], X.HodgeTateAt p

def HasWeightOneAt (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (Y : (X.withCusps ∅).Level) (V : Y.Layer p) (ι : AlgebraicClosure Y.L →+* ℂ_[p]),
    hodgeTatePart V.ρ ι 1 ≠ ⊥

end Extension
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
