import Gln.AnabelianGeometry.TeichmullerForms.Theta.ZhangInequality.Degree
import Gln.AnabelianGeometry.TeichmullerForms.Theta.ZhangInequality.GaussGenericTranslate

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Theta
open Filter Nil

variable {p : ℕ} [Fact p.Prime] {U : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U] [FiniteDimensional ℚ_[p] U]

theorem IsPureComponent.eventually_translate_mem {δ : ℚ_[p]} {F G : MomentField p U} (hF : IsPureComponent δ F)
    (hδ : IsWeilUnit δ) (O : ValuationSubring (MomentField p U)) (hO : ∀ c, algebraMap Qbar _ c ∈ O)
    (hG : G ∈ F.cocycleField) : ∀ᶠ a in conull U, MomentField.translate a G ∈ O := by
  obtain ⟨z, hz, -⟩ := Transfer.Point.exists_ring_le O hO Set.finite_empty (Set.empty_subset _)
  obtain ⟨Λ, ω, h, hω⟩ := hF.exists_isSection
  obtain ⟨ε, hε, hι⟩ := Zhang.exists_shrinks U hδ
  obtain ⟨P, hP, h0, hL⟩ := Zhang.exists_mem_residueField z h.hasCurvature hF.germ_ne_zero
  have : FinTrdeg Qbar F.cocycleField :=
    Zhang.finTrdeg_of_isAlgebraic hF.cubeField_fg fun _ => MomentField.isAlgebraic_of_mem_cocycleField hF.germ_ne_zero
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 Qbar F.cocycleField)
  by_contra H
  have h₁ := (Zhang.trdeg_residueField h.hasCurvature hG fun h => H (h.mono fun _ h => hz h)).trans_eq ht
  have h₂ := ht.ge.trans <| Zhang.trdeg_le hP h0 hL (le_self_add.trans h₁) hε
    (hω.mono fun σ ⟨n, _, ι, h, e, e'⟩ => by rw [Pi.add_apply, e, e']; exact (hι n ι h).add_self)
    h.hasCurvature.cocycleField_le
  exact t.lt_add_one.not_ge (by exact_mod_cast (add_le_add h₂ le_rfl).trans h₁)

end MainClauses.AnabelianReciprocity.Forms.Theta
