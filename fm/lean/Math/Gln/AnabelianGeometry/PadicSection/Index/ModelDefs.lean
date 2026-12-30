import Gln.AnabelianGeometry.PadicSection.Defs
import Gln.AnabelianGeometry.PadicSection.Index.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index
open AbsoluteGrothendieck.CurvePicardCorrespondences

variable {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)}

structure GaloisModel.IsModelOf (M : GaloisModel Y) (X : Curve p) (K : X.Cover) (j : Y.F →+* X.Ω) :
    Prop where
  le : K ≤ X.geometric
  finite : FiniteDimensional X.F K
  range : ∀ a : X.Ω, a ∈ X.geometric ↔ ∃ f, j f = a
  constants : ∀ a : X.Ω, IsAlgebraic X.k a ↔ ∃ c, j (algebraMap (PadicAlgCl p) Y.F c) = a
  descend : ∀ σ ∈ K.fixingSubgroup, ∃ γ, ∀ f, σ (j f) = j (M.ρ γ f)
  lift : ∀ γ, ∃ σ ∈ K.fixingSubgroup, ∀ f, σ (j f) = j (M.ρ γ f)

end MainClauses.AnabelianReciprocity.PadicSection.Index
