import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RepresentationTheory.SchurLemma.ScalarCommutant

namespace GeneralLinearForms.Proofs₂.SchurLemmaEigenvalue

theorem list_eig {U : Type} [AddCommGroup U] [Module ℂ U] {ι : Type} [DecidableEq ι] (Tj : ι → Module.End ℂ U) (c : ι → ℂ) (i : ι) (v : U)
    (h1 : ∀ j, j ≠ i → Tj j v = c j • v) (h2 : ∀ j, j ≠ i → Tj j (Tj i v) = c j • Tj i v) (l : List ι) (hn : l.Nodup) :
    (l.map Tj).prod v = ((l.filter (· ≠ i)).map c).prod • (if i ∈ l then Tj i v else v) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have ih := ih hn.of_cons
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
    by_cases hj : j = i
    · subst hj
      have : j ∉ l := (List.nodup_cons.1 hn).1
      simp [this]
    · have hm : (i ∈ j :: l) ↔ i ∈ l := by simp [Ne.symm hj]
      rw [List.filter_cons_of_pos (by simpa using hj), List.map_cons, List.prod_cons, map_smul]
      simp only [hm]
      split_ifs
      · rw [h2 j hj, smul_smul, mul_comm]
      · rw [h1 j hj, smul_smul, mul_comm]

end GeneralLinearForms.Proofs₂.SchurLemmaEigenvalue
