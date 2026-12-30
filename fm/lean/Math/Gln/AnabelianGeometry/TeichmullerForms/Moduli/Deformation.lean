import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Cover

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial

variable {G : Type} [Group G] {n : ℕ} {A : Type} [CommRing A]

structure Cover.IsDeformation (W : Cover G n A) (c : Series G n A →ₗ[A] Series G n A) : Prop where
  coord_mem : c coord ∈ W.ring
  leibniz : ∀ v ∈ W.ring, ∀ w ∈ W.ring, c (v * w) - v * c w - w * c v ∈ W.ring
  equivariant : ∀ (γ : G), ∀ w ∈ W.ring, c (γ • w) - γ • c w ∈ W.ring

end MainClauses.AnabelianReciprocity.Forms.Moduli
