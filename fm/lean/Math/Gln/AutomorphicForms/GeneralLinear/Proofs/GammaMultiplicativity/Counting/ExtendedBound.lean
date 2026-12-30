import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.IndexDependentSum

open NumberField IsDedekindDomain RamanujanSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.TorusPointIndexedSplit

theorem main : TorusPointIndexedSumSplit := by
  intro k _ _ v n A βd z G hn
  subst hn
  have e1 : ∀ i : Fin βd.length, (bj v βd z (Fin.castAdd A i) : ℂ) = βd[i] := by
    intro i
    unfold bj
    rw [Fin.val_castAdd, List.getD_append _ _ _ _ i.2, List.getD_eq_getElem _ _ i.2]
    rfl
  have e2 : ∀ j : Fin A, (bj v βd z (Fin.natAdd βd.length j) : ℂ) = (((q v) ^ (-z j) : ℝ) : ℂ) := by
    intro j
    unfold bj
    rw [Fin.val_natAdd, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rw [Fin.sum_univ_add]
  simp only [e1, e2, Fin.val_castAdd, Fin.val_natAdd]

end GeneralLinearForms.Proofs₂.TorusPointIndexedSplit
