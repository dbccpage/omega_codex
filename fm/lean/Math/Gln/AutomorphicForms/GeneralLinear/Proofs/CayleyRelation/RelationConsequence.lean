import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.RelationUniqueness

open Filter Complex
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyRelationConsequence

theorem main : CayleyRelation.CayleyRelationCongrFarRight := by
  rintro H H' J J' m σ₁ hJ ⟨U, V, C, σ, dU, dV, hC, hV, h1, h2⟩
  refine ⟨U, V, C, max σ (σ₁ + 2), dU, dV, hC, hV, ?_, ?_⟩
  · intro s hs
    have a1 : σ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have a2 : σ₁ + 2 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    have b1 : σ₁ < s.re := by linarith
    have b2 : σ₁ < (s - 2).re := by simp; linarith
    rw [← (hJ s b1).1, ← (hJ (s - 2) b2).1]
    exact h1 s a1
  · intro s hs
    have a1 : σ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have a2 : σ₁ + 2 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    have b1 : σ₁ < s.re := by linarith
    have b2 : σ₁ < (s + 2).re := by simp; linarith
    rw [← (hJ s b1).2, ← (hJ (s + 2) b2).2]
    exact h2 s a1

end GeneralLinearForms.Proofs₂.CayleyRelationConsequence
