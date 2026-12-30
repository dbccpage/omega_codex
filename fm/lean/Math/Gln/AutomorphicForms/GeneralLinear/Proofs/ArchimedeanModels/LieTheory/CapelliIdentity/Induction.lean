import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliIdentity

open Equiv

namespace GeneralLinearForms.Proofs₂.CapelliIdentityInduction
open GeneralLinearForms.ArchimedeanModels

theorem main : CapelliOneColumnStep → ColumnDeterminantNormalOrdering := by
  intro cpS R _ n x d hW
  set Mx : Fin n → Fin n → R := fun a b => PolarisationOperator x d a b + if a = b then ((n - 1 - b.val : ℕ) : R) else 0 with hM
  have key : ∀ (suf pre : List (Fin n)), pre ++ suf = List.finRange n →
      ∑ σ : Perm (Fin n), (σ.sign : ℤ) • ((pre.map fun b => Mx (σ b) b).prod * nrm d (fun b k => x k (σ b)) suf 1) = columnDeterminant Mx := by
    intro suf
    induction suf with
    | nil =>
      intro pre h
      rw [List.append_nil] at h
      subst h
      simp [columnDeterminant, nrm]
    | cons c l ih =>
      intro pre h
      have hnd : (pre ++ c :: l).Nodup := h ▸ List.nodup_finRange n
      have hcl : (c :: l).Nodup := (List.nodup_append.1 hnd).2.1
      have hdis : ∀ a ∈ pre, ∀ b ∈ c :: l, a ≠ b := (List.nodup_append.1 hnd).2.2
      have hlen : pre.length + (l.length + 1) = n := by
        have := congrArg List.length h
        simpa using this
      have hc : c.val = pre.length := by
        have h1 : (List.finRange n)[pre.length]? = some c := by rw [← h]; simp
        obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 h1
        rw [← he]; simp
      have h2 := cpS R n x d hW l c (fun σ => (pre.map fun b => Mx (σ b) b).prod) hcl (by
        intro σ b hb
        refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
        have h3 : swap c b a = a := swap_apply_of_ne_of_ne (hdis a ha c (List.mem_cons_self)) (hdis a ha b (List.mem_cons_of_mem _ hb))
        rw [Perm.mul_apply, h3])
      rw [← h2, ← ih (pre ++ [c]) (by rw [List.append_assoc]; exact h)]
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_assoc]
      congr 2
      have : n - 1 - c.val = l.length := by omega
      simp only [hM, this]
  have := key (List.finRange n) [] rfl
  simp only [List.map_nil, List.prod_nil, one_mul] at this
  exact this.symm

end GeneralLinearForms.Proofs₂.CapelliIdentityInduction
