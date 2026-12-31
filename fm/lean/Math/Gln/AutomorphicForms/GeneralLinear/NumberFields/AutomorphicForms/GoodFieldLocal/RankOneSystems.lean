import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Statement

open NumberField Filter Complex RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top

theorem s_member : St_member := by
  intro K _ _ γ L ⟨_, tm⟩ r1 h
  have := (numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨r, f, b, l, x, a1, a2, a3, rfl⟩ := Proofs₂.ExactTransferIsobaricSums.dec h
  obtain ⟨v, ⟨⟨s, e⟩, c⟩, -, u⟩ := ((((eventually_all.2 a1).and a3).and r1).and tm).exists
  have c' : ∑ i, (f i).n = 1 := by
    rw [← c, e, Multiset.card_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Multiset.card_map, (s i).1]
  obtain rfl : r = 1 := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (f i).n) 1 fun i _ => (f i).pos
    rw [c'] at this
    rcases r with _ | r
    · simp at c'
    · simpa using this
  simp only [Fin.sum_univ_one] at a3 e c' ⊢
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 ((s 0).1.trans c')
  obtain ⟨η, -, -, hη⟩ := (adelic_analysis_character_statement K).1 (f 0)
  have n1 := (hη v _ (s 0)).2
  have q2 := (numberFieldPlaces_residueCard_holds K).1 v
  have x0 : x 0 = 0 := by
    rw [hz, Multiset.prod_singleton] at n1
    have := u _ (by rw [e, hz, Multiset.map_singleton]; exact Multiset.mem_singleton_self _)
    rw [norm_mul, n1, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), ← Real.rpow_zero (q v),
      Real.rpow_right_inj (by linarith) (by linarith)] at this
    exact neg_eq_zero.1 this
  refine ⟨f 0, ((a1 0).and a3).mono fun w h => ?_, fun τ => ?_⟩
  · rw [h.2, x0]; simpa using h.1
  · rw [x0]; simpa using a2 0 τ

end GeneralLinearForms.GoodFieldModel
