import Gln.AnabelianGeometry.TeichmullerForms.Hecke.ComplexPoints

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Hecke

variable {F : Type} [Field F] [Algebra Qbar F] {ι : Qbar →+* ℂ} {K : IntermediateField Qbar F} {t : Set F}

def IsCentre (y : ComplexPoint ι K t) (z : Point F) : Prop := ∀ f ∈ y.ring, f ∈ z.ring ∧ y f = ι (z f)

variable (ι K t) in
def Near (r : ℝ) (z z' : Point F) : Prop :=
  ∃ (s : F) (V : Set (ComplexPoint ι K t)), IsPreconnected V ∧ (∃ y ∈ V, IsCentre y z) ∧ (∃ y ∈ V, IsCentre y z') ∧
    (∀ s' ∈ t, ‖ι (z (s' / s))‖ ≤ 1) ∧ ∀ y ∈ V, y.InChart s ∧ ∀ s' ∈ t, ‖y (s' / s) - ι (z (s' / s))‖ ≤ r

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
