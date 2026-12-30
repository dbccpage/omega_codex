import Gln.AnabelianGeometry.TeichmullerForms.Hecke.ComplexPoints
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open Transfer

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F]

def IsZariskiOpen (K : IntermediateField Qbar F) (t : Set F) (U : Set (Point F)) : Prop :=
  ∀ z ∈ U, ∃ s, z.InChart t s ∧ ∃ h ∈ chart K t s, z h ≠ 0 ∧ ∀ z' : Point F, z'.InChart t s → z' h ≠ 0 → z' ∈ U

structure IsAbove (A' A : Transfer.PeriodMap p F) : Prop where
  le : A.X ≤ A'.X
  stalk_eq : ∀ z : Point F, z.stalk A'.X A'.t = z.stalk A'.X A.t

structure IsInterior (A : Transfer.PeriodMap p F) (U : Set (Point F)) : Prop where
  isOpen : IsZariskiOpen A.X A.t U
  free : ∀ z ∈ U, ∀ σ : F ≃ₐ[A.X] F, z.IsFixedBy ⊤ A.t σ → σ = 1
  ramified : ∀ z ∉ U, {σ : F ≃ₐ[A.X] F | z.IsFixedBy ⊤ A.t σ}.Infinite

def complexPoints (ι : Qbar →+* ℂ) (K : IntermediateField Qbar F) (t : Set F) (U : Set (Point F)) :
    Set (ComplexPoint ι K t) :=
  {x | ∃ z ∈ U, z.stalk K t ⊆ x.ring}

end MainClauses.AnabelianReciprocity.Forms.Hecke
