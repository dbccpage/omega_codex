import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Specialisation

variable {k L : Type} [Field k] [Field L] (C : FieldCurve k) (C' : FieldCurve L)

def HasRank (p : ℕ) [Fact p.Prime] (r : ℕ) : Prop :=
  ∃ a : Fin r → C.geometric, (∀ v : Fin r → ℚ_[p], ∃ f ∈ Reduction.cohomology C p, f ∘ a = v) ∧
    ∀ U : Subgroup C.geometric, IsOpen (U : Set C.geometric) → (∀ i, a i ∈ U) →
      (∀ V ∈ C.places, ∀ s : C.geometric, s.1 ∈ C.inertia V → s ∈ U) → U = ⊤

structure Matches (Y : Finset C.Ω) (φ : C.Ω → C'.Ω) : Prop where
  stable : ∀ s : C.Ω ≃ₐ[C.F] C.Ω, ∀ y ∈ Y, s y ∈ Y
  injOn : Set.InjOn φ Y
  forth : ∀ s ∈ C.geometric, ∃ t ∈ C'.geometric, ∀ y ∈ Y, t (φ y) = φ (s y)
  back : ∀ t ∈ C'.geometric, ∃ s ∈ C.geometric, ∀ y ∈ Y, t (φ y) = φ (s y)
  inertia : ∀ V' ∈ C'.places, ∀ t ∈ C'.inertia V', ∃ V ∈ C.places, ∃ s ∈ C.inertia V,
    ∀ y ∈ Y, t (φ y) = φ (s y)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Specialisation
