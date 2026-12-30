import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.LevelsIsobaricSums

open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.GammaOneCount

theorem one_count (x : ℂ) : (([1] : List ℂ).count x : ℤ) = if x = 1 then 1 else 0 := by
  by_cases h : x = 1
  · simp [h]
  · have : (1 : ℂ) ≠ x := fun e => h e.symm
    simp [h, List.count_cons, this]

theorem main : MultiplicityDifferenceSum := by
  intro β t Q hβ hQ
  induction β with
  | nil => simp
  | cons b β ih =>
    have hb : b ≠ 0 := fun h => hβ (by simp [h])
    have hβ' : (0 : ℂ) ∉ β := fun h => hβ (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.sum_cons, ih hβ', one_count, one_count, List.count_cons, List.count_cons]
    have e1 : (t / b = 1) ↔ (b = t) := by
      rw [div_eq_one_iff_eq hb]; exact eq_comm
    have e2 : (t / b / Q = 1) ↔ (b = t / Q) := by
      rw [div_eq_one_iff_eq hQ, div_eq_iff hb, eq_div_iff hQ, mul_comm]; exact eq_comm
    simp only [e1, e2, beq_iff_eq]
    push_cast
    split_ifs <;> ring

end GeneralLinearForms.Proofs₂.GammaOneCount
