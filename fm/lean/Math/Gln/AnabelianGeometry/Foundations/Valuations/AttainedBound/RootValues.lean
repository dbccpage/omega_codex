import Mathlib

namespace PadicSections
namespace G

open Polynomial

theorem GrdNineARootVal_upper {k : Type} [Field k] (O : ValuationSubring k) {m : ℕ} (c : Fin m → k) (α : k)
    (hc : ∀ i : Fin m, O.valuation (c i) ≤ O.valuation α ^ (m - i)) (ρ : k)
    (hρ : ρ ^ m + ∑ i, c i * ρ ^ (i : ℕ) = 0) : O.valuation ρ ≤ O.valuation α := by
  by_contra hlt
  rw [not_le] at hlt
  have hρ0 : ρ ≠ 0 := by
    rintro rfl; simp at hlt
  have hm : ∑ i, c i * ρ ^ (i : ℕ) = -ρ ^ m := by linear_combination hρ
  have hsum : O.valuation (∑ i, c i * ρ ^ (i : ℕ)) < O.valuation ρ ^ m := by
    by_cases hm0 : m = 0
    · subst hm0; simp
    apply Valuation.map_sum_lt _ (by simp [hρ0])
    intro i _
    rw [map_mul, map_pow]
    calc O.valuation (c i) * O.valuation ρ ^ (i : ℕ) ≤ O.valuation α ^ (m - i) * O.valuation ρ ^ (i : ℕ) :=
          by gcongr; exact hc i
      _ < O.valuation ρ ^ (m - i) * O.valuation ρ ^ (i : ℕ) := by
          apply mul_lt_mul_of_pos_right
          · exact pow_lt_pow_left₀ hlt zero_le (by omega)
          · exact pow_pos ((Valuation.pos_iff _).2 hρ0) _
      _ = O.valuation ρ ^ m := by rw [← pow_add]; congr 1; omega
  rw [hm, Valuation.map_neg, map_pow] at hsum
  exact lt_irrefl _ hsum

theorem valuation_multiset_sum_le₂ {k : Type} [Field k] (O : ValuationSubring k) (S : Multiset k) (g)
    (h : ∀ x ∈ S, O.valuation x ≤ g) : O.valuation S.sum ≤ g := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.sum_cons]
    exact Valuation.map_add_le _ (h a (Multiset.mem_cons_self _ _))
      (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))

theorem GrdNineARootVal_lower {k : Type} [Field k] [IsAlgClosed k] (O : ValuationSubring k) {m : ℕ} (c : Fin m → k)
    (i : Fin m) : ∃ ρ : k, ρ ^ m + ∑ j, c j * ρ ^ (j : ℕ) = 0 ∧
      O.valuation (c i) ≤ O.valuation ρ ^ (m - i) := by
  classical
  set f : k[X] := X ^ m + ∑ j : Fin m, C (c j) * X ^ (j : ℕ) with hf
  have hlow : (∑ j : Fin m, C (c j) * X ^ (j : ℕ)).degree < (X ^ m : k[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j _
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast j.2)
  have hmon : f.Monic := by
    rw [hf]; exact monic_X_pow_add (by rwa [degree_X_pow] at hlow)
  have hdeg : f.natDegree = m := by
    rw [hf, natDegree_add_eq_left_of_degree_lt hlow, natDegree_X_pow]
  have heval : ∀ x, f.eval x = x ^ m + ∑ j, c j * x ^ (j : ℕ) := by
    intro x; simp [hf, eval_finsetSum]
  have hcoeff : f.coeff i = c i := by
    rw [hf, coeff_add, coeff_X_pow, if_neg (by omega), zero_add, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro j _ hj; rw [if_neg]; intro h; exact hj (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcard : f.roots.card = f.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hne : f.roots ≠ 0 := by
    intro h; rw [h, hdeg, Multiset.card_zero] at hcard; have := i.2; omega
  obtain ⟨ρ, hρR, hmax⟩ := f.roots.toFinset.exists_max_image O.valuation
    (Multiset.toFinset_nonempty.mpr hne)
  have hρ0 : f.IsRoot ρ := (mem_roots hmon.ne_zero).1 (Multiset.mem_toFinset.1 hρR)
  refine ⟨ρ, by rw [← heval]; exact hρ0, ?_⟩
  have hes := coeff_eq_esymm_roots_of_card hcard (k := i) (by omega)
  rw [hcoeff, hmon.leadingCoeff, one_mul, hdeg] at hes
  rw [hes, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
  apply valuation_multiset_sum_le₂
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  rw [Multiset.mem_powersetCard] at ht
  rw [map_multiset_prod, ← ht.2, ← Multiset.card_map O.valuation t]
  apply Multiset.prod_le_pow_card
  intro w hw
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hw
  exact hmax u (Multiset.mem_toFinset.2 (Multiset.mem_of_le ht.1 hu))

end G
end PadicSections
