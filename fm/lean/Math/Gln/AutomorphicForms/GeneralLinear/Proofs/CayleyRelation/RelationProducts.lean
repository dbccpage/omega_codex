import Gln.AutomorphicForms.GeneralLinear.Proofs.CayleyRelation.ShiftUniquenessKey

open Filter Complex
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyRelationProducts
open GeneralLinearForms.CayleyRelation

theorem main : CayleyRelationMul := by
  intro H H' J J' m m'
  rintro ⟨U, V, C, σ₀, hU, hV, hC, ⟨s₁, h1⟩, hR, hL⟩ ⟨U', V', C', σ₀', hU', hV', hC', ⟨s₂, h2⟩, hR', hL'⟩
  obtain ⟨s₃, h31, h32⟩ := GeneralLinearForms.Proofs₂.CayleyShiftUniquenessKey.mul_ne_zero_of_differentiable hV hV' h1 h2
  refine ⟨fun s => U s * U' s, fun s => V s * V' s, C * C', max σ₀ σ₀', hU.mul hU', hV.mul hV', mul_ne_zero hC hC', ⟨s₃, mul_ne_zero h31 h32⟩, fun s hs => ?_, fun s hs => ?_⟩
  · have e1 := hR s (lt_of_le_of_lt (le_max_left _ _) hs)
    have e2 := hR' s (lt_of_le_of_lt (le_max_right _ _) hs)
    rw [Multiset.map_add, Multiset.prod_add]
    calc U s * U' s * (H (s - 2) * J (s - 2)) = (U s * H (s - 2)) * (U' s * J (s - 2)) := by ring
      _ = _ := by rw [e1, e2]; ring
  · have e1 := hL s (lt_of_le_of_lt (le_max_left _ _) hs)
    have e2 := hL' s (lt_of_le_of_lt (le_max_right _ _) hs)
    calc U (1 - s) * U' (1 - s) * (H' (s + 2) * J' (s + 2)) = (U (1 - s) * H' (s + 2)) * (U' (1 - s) * J' (s + 2)) := by ring
      _ = _ := by rw [e1, e2]; ring

end GeneralLinearForms.Proofs₂.CayleyRelationProducts
