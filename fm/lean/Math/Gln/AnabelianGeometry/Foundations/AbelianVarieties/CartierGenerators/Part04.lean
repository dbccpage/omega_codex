import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.GeneratorAtPoint

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem generatorValuesInCompositum_holds (h0 : N0a) : GeneratorValuesInCompositum := by
  intro p K k Ω _ _ _ _ _ _ _ hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ x
  have hpn : 1 ≤ p * n := Nat.mul_pos hp.pos hn
  have hN := h0 p K k Ω hp hum h T hT C₁ C₂ S U hS hGd (p * n) hpn
  obtain ⟨m, f, γ, hsum⟩ := Submodule.mem_span_set'.1 (hN.1.2 L Ψ hΨ)
  have hx := congrFun hsum x
  rw [Finset.sum_apply] at hx
  rw [← hx]
  refine IntermediateField.sum_mem _ fun j _ => ?_
  change (f j : Ω) * (γ j : S.X → Ω) x ∈ _
  exact IntermediateField.mul_mem _ (le_sup_left (a := L) (f j).2)
    (le_sup_right (a := L) ((hN.1.1 _ (γ j).2).1 x))

end PadicSections.G.Mv
