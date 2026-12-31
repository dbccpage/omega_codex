import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.Clauses

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem divisorClassFieldSixthClause_of_Ra (hRa : PlaceDivisorFifthStatement) : DivisorClassFieldSixthClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC X Y hX hY
  obtain ⟨G, -, -, hG⟩ := hRa p K k Ω hp hU C hC (C.fl X ⊔ C.fl Y)
  obtain ⟨y, hy, hXy⟩ := ((hG X hX).1).1 le_sup_left
  obtain ⟨y', hy', hYy⟩ := ((hG Y hY).1).1 le_sup_right
  refine ((hG (X - Y) (sub_mem hX hY)).1).2 ⟨y - y', sub_mem hy hy', ?_⟩
  have e : X - Y + (y - y') = (X + y) - (Y + y') := by abel
  rw [e]; exact sub_mem hXy hYy

end PadicSections.G.ThetaVarieties
