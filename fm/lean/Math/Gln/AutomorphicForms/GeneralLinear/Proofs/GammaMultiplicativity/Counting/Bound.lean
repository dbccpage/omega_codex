import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.LevelsIsobaricSums

open NumberField IsDedekindDomain RamanujanSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.TorusPointEntrySplit

theorem q_pos {k : Type} [Field k] [NumberField k] (v : Pl k) : 0 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero h0
  unfold q
  exact_mod_cast this

theorem main : TorusPointEntrySumSplit := by
  intro k _ _ v n A βd z G hn h0
  subst hn
  have hq0 := q_pos v
  have e1 : ∀ i : Fin βd.length, (bj v βd z (Fin.castAdd A i) : ℂ) = βd[i] := by
    intro i
    unfold bj
    rw [Fin.val_castAdd, List.getD_append _ _ _ _ i.2, List.getD_eq_getElem _ _ i.2]
    rfl
  have e2 : ∀ j : Fin A, (bj v βd z (Fin.natAdd βd.length j) : ℂ) = (((q v) ^ (-z j) : ℝ) : ℂ) := by
    intro j
    unfold bj
    rw [Fin.val_natAdd, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  constructor
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [e1]
      intro h
      exact h0 (h ▸ List.getElem_mem i.2)
    · rw [e2]
      have : (0 : ℝ) < (q v) ^ (-z j) := Real.rpow_pos_of_pos hq0 _
      exact_mod_cast this.ne'
  · rw [Fin.sum_univ_add]
    simp only [e1, e2]
    congr 1
    exact Fin.sum_univ_fun_getElem βd G

end GeneralLinearForms.Proofs₂.TorusPointEntrySplit
