import Gln.AnabelianGeometry.TeichmullerForms.Transfer.DivisionStatement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open MeasureTheory

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F]

def Tower.RootSeparation (T : Tower p F) : Prop :=
  ∀ z₀ ∈ T.interior, ∃ (u : Set F) (h : Place → ℝ), u.Finite ∧ z₀ ∈ T.domain u ∧ Integrable h ∧
    ∀ K : IntermediateField Qbar F, T.X ≤ K → ∀ w : Place, w.IsAway p →
      ∀ z ∈ T.domain u, ∀ S ⊆ T.domain u, S.Finite →
        ∀ (u' : Set F) (c : ℝ), u'.Finite → z ∈ T.domain u' →
          (∀ N : ℕ, ∃ G ∈ K, Dominated w.abs u' c G ∧ z G = 1 ∧
            ∀ z' ∈ S, G ∈ Submodule.span Qbar {f | f ∈ z'.stalk ⊤ T.t ∧ z' f = 0} ^ (N + 1)) →
          Separates w.abs u (Real.exp (h w)) K z S

end MainClauses.AnabelianReciprocity.Forms.Transfer
