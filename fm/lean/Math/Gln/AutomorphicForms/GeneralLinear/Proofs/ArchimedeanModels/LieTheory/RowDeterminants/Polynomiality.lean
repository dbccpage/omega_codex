import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliIdentity

open Equiv Polynomial

namespace GeneralLinearForms.Proofs₂.RowDeterminantPolynomiality
open GeneralLinearForms.ArchimedeanModels
variable {R : Type} [Ring R]

theorem lm [Nontrivial R] (l : List R) : ((l.map fun r => (C r + X : R[X])).prod).Monic ∧ ((l.map fun r => (C r + X : R[X])).prod).natDegree = l.length := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have h1 : (C r + X : R[X]).Monic := by rw [add_comm]; exact monic_X_add_C r
    have h2 : (C r + X : R[X]).natDegree = 1 := by rw [add_comm]; exact natDegree_X_add_C r
    rw [List.map_cons, List.prod_cons]
    refine ⟨h1.mul ih.1, ?_⟩
    rw [h1.natDegree_mul ih.1, h2, ih.2, List.length_cons, add_comm]

theorem cm (T : R) (l : List R[X]) (h : ∀ p ∈ l, ∀ k, Commute (p.coeff k) T) : ∀ k, Commute (l.prod.coeff k) T := by
  induction l with
  | nil =>
    intro k
    rw [List.prod_nil, coeff_one]
    split_ifs
    · exact Commute.one_left T
    · exact Commute.zero_left T
  | cons p l ih =>
    intro k
    rw [List.prod_cons, coeff_mul]
    refine Commute.sum_left _ _ _ fun x _ => ?_
    exact (h p List.mem_cons_self _).mul_left (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _)

theorem main : St_pol := by
  intro R _ n A
  classical
  rcases subsingleton_or_nontrivial R with hs | hn
  · exact ⟨fun _ => 1, rfl, fun T _ => Subsingleton.elim _ _⟩
  let fac : Perm (Fin n) → Fin n → R[X] := fun σ a => C (A a (σ a)) + if a = σ a then X else 0
  let P : Perm (Fin n) → R[X] := fun σ => ((List.finRange n).map (fac σ)).prod
  let Q : R[X] := ∑ σ : Perm (Fin n), (σ.sign : ℤ) • P σ
  have hfd : ∀ σ a, (fac σ a).natDegree ≤ if a = σ a then 1 else 0 := by
    intro σ a
    by_cases h : a = σ a
    · simp only [fac, if_pos h]
      exact (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
    · simp [fac, if_neg h]
  have hPd : ∀ σ, (P σ).natDegree ≤ ∑ a, if a = σ a then 1 else 0 := by
    intro σ
    refine (natDegree_list_prod_le _).trans ?_
    rw [List.map_map, Fin.sum_univ_def]
    exact List.sum_le_sum fun a _ => hfd σ a
  have hPn : ∀ σ, (P σ).natDegree ≤ n := fun σ => (hPd σ).trans (by
    calc (∑ a : Fin n, if a = σ a then 1 else 0) ≤ ∑ _a : Fin n, 1 := Finset.sum_le_sum fun a _ => by split_ifs <;> simp
      _ = n := by simp)
  have hQd : Q.natDegree < n + 1 := by
    refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_)
    exact (natDegree_smul_le _ _).trans (hPn σ)
  refine ⟨fun j => Q.coeff j, ?_, fun T hT => ?_⟩
  · show Q.coeff n = 1
    rw [finset_sum_coeff, Finset.sum_eq_single 1]
    · have h1 : P 1 = (((List.finRange n).map fun a => A a a).map fun r => (C r + X : R[X])).prod := by
        simp [P, fac, List.map_map, Function.comp_def]
      have h2 := lm ((List.finRange n).map fun a => A a a)
      rw [← h1] at h2
      have h3 : (P 1).natDegree = n := by rw [h2.2]; simp
      have h4 := h2.1.coeff_natDegree
      rw [h3] at h4
      simp [coeff_smul, h4]
    · intro σ _ hσ
      obtain ⟨a₀, ha₀⟩ : ∃ a, σ a ≠ a := by
        by_contra hc; push_neg at hc; exact hσ (Equiv.ext hc)
      have : (P σ).natDegree < n := lt_of_le_of_lt (hPd σ) (by
        calc (∑ a : Fin n, if a = σ a then 1 else 0) < ∑ _a : Fin n, 1 :=
              Finset.sum_lt_sum (fun a _ => by split_ifs <;> simp) ⟨a₀, Finset.mem_univ _, by simp [Ne.symm ha₀]⟩
          _ = n := by simp)
      rw [coeff_smul, coeff_eq_zero_of_natDegree_lt this, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hfc : ∀ σ, ∀ p ∈ (List.finRange n).map (fac σ), ∀ k, Commute (p.coeff k) T := by
      intro σ p hp k
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hp
      have hA : Commute (A a (σ a)) T := (hT a (σ a)).symm
      by_cases h : a = σ a
      · simp only [fac, if_pos h, coeff_add, coeff_C, coeff_X]
        refine Commute.add_left ?_ ?_ <;> split_ifs <;> first | exact hA | exact Commute.zero_left T | exact Commute.one_left T
      · simp only [fac, if_neg h, add_zero, coeff_C]
        split_ifs
        · exact hA
        · exact Commute.zero_left T
    have hev : ∀ σ, (P σ).eval T = ((List.finRange n).map fun a => A a (σ a) + if a = σ a then T else 0).prod := by
      intro σ
      show eval₂ (RingHom.id R) T ((List.finRange n).map (fac σ)).prod = _
      rw [eval₂_list_prod_noncomm (RingHom.id R) T ((List.finRange n).map (fac σ)) (fun p hp k => hfc σ p hp k), List.map_map]
      refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
      show (fac σ a).eval T = _
      by_cases h : a = σ a
      · simp only [fac, if_pos h, eval_add, eval_C, eval_X]
      · simp only [fac, if_neg h, add_zero, eval_C]
    have hQe : Q.eval T = rdt fun a b => A a b + if a = b then T else 0 := by
      simp only [Q, eval_finset_sum, rdt]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [eval_smul, hev]
    rw [← hQe, eval_eq_sum_range' hQd]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : Commute (Q.coeff j) T := by
      rw [finset_sum_coeff]
      refine Commute.sum_left _ _ _ fun σ _ => ?_
      rw [coeff_smul]
      rw [zsmul_eq_mul]
      exact (Int.cast_commute _ T).mul_left (cm T _ (hfc σ) j)
    exact (hc.pow_right j).eq

end GeneralLinearForms.Proofs₂.RowDeterminantPolynomiality
