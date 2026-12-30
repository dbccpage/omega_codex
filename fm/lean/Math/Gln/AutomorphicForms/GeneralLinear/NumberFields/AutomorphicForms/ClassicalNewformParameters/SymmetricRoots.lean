import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Statement

open Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Symm
def H {α : Type} [Fintype α] [DecidableEq α] (x : α → ℂ) (j : ℕ) : Multiset ℂ := ∑ s : Sym α j, {(s.1.map x).prod}
lemma H_equiv {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] (e : α ≃ γ) (x : γ → ℂ) (j : ℕ) : H (x ∘ e) j = H x j :=
  Fintype.sum_equiv (Sym.equivCongr e) _ _ fun s => by simp [Sym.equivCongr, Sym.map]
lemma H_option {α : Type} [Fintype α] [DecidableEq α] (x : Option α → ℂ) (j : ℕ) : H x (j + 1) = (H x j).map (x none * ·) + H (x ∘ some) (j + 1) := by
  rw [H, ← (symOptionSuccEquiv (α := α) (n := j)).symm.sum_comp, Fintype.sum_sum_type, H, H, ← Multiset.coe_mapAddMonoidHom (x none * ·), map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_
  · exact congrArg singleton ((congrArg _ (Multiset.map_cons _ _ _)).trans (Multiset.prod_cons _ _))
  · simp [symOptionSuccEquiv, Sym.map]
lemma sym_eq (β : Multiset ℂ) (j : ℕ) : sym j β = H (fun x : β.ToType => x.1) j := by
  rw [sym, H, Finset.sum_eq_multiset_sum, ← Multiset.sum_map_singleton (Multiset.map _ _), Multiset.map_map]; rfl
lemma zero (β : Multiset ℂ) : sym 0 β = {1} := by rw [sym_eq, H, Fintype.sum_unique]; rfl
lemma nil (j : ℕ) : sym (j + 1) 0 = 0 := by rw [sym_eq, H]; exact Fintype.sum_empty _
lemma cons (a : ℂ) (β : Multiset ℂ) (j : ℕ) : sym (j + 1) (a ::ₘ β) = (sym j (a ::ₘ β)).map (a * ·) + sym (j + 1) β := by
  simp only [sym_eq, ← H_equiv (Multiset.consEquiv (m := β) (v := a)).symm]
  rw [H_option]; rfl
lemma one (β : Multiset ℂ) : sym 1 β = β := by
  induction β using Multiset.induction_on with
  | empty => exact nil 0
  | cons a β ih => rw [cons, zero, zero_add, ih]; simp
lemma single (x : ℂ) (m : ℕ) : sym m {x} = {x ^ m} := by
  induction m with
  | zero => simp [zero]
  | succ m ih => rw [← Multiset.cons_zero, cons, nil, Multiset.cons_zero, ih]; simp [pow_succ']
lemma pair (x y : ℂ) (m : ℕ) : sym m {x, y} = (Finset.HasAntidiagonal.antidiagonal m).val.map fun i => x ^ i.1 * y ^ i.2 := by
  induction m with
  | zero => simp [zero]
  | succ m ih =>
    rw [Multiset.insert_eq_cons] at ih ⊢
    rw [cons, ih, single, Finset.Nat.antidiagonal_succ, add_comm]
    simp [pow_succ', mul_assoc]
lemma pair_range (x y : ℂ) (m : ℕ) : sym m {x, y} = (Multiset.range (m + 1)).map fun i => x ^ i * y ^ (m - i) := by
  rw [pair, Finset.Nat.antidiagonal_eq_map, Finset.map_val, Multiset.map_map]; rfl
lemma pair_prod {x y : ℂ} (h : x * y = 1) (m : ℕ) : (sym m {x, y}).prod = 1 := by
  rw [pair, ← Finset.prod_eq_multiset_prod, Finset.prod_mul_distrib, ← Finset.Nat.prod_antidiagonal_swap (f := fun i => y ^ i.2), ← Finset.prod_mul_distrib]
  simp [← mul_pow, h]

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ) {p : ℕ}
lemma roots_of {x y : ℂ} (s : x + y = b p) (m : x * y = χ p) : roots χ b p = ({x, y} : Multiset ℂ).filter (· ≠ 0) := by
  have : (X ^ 2 - C (b p) * X + C (χ p) : ℂ[X]) = (({x, y} : Multiset ℂ).map (X - C ·)).prod := by rw [← s, ← m]; simp; ring
  rw [roots, this, roots_multiset_prod_X_sub_C]
lemma roots_good (h : χ p ≠ 0) : ∃ x y, x + y = b p ∧ x * y = χ p ∧ roots χ b p = {x, y} := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (b p ^ 2 - 4 * χ p)
  have m : (b p + d) / 2 * ((b p - d) / 2) = χ p := by linear_combination hd / 4
  refine ⟨_, _, by ring, m, (roots_of χ b (by ring) m).trans (Multiset.filter_eq_self.2 fun z hz => ?_)⟩
  rw [← m] at h
  rcases Multiset.mem_cons.1 hz with rfl | hz
  · exact left_ne_zero_of_mul h
  · rw [Multiset.mem_singleton.1 hz]; exact right_ne_zero_of_mul h
lemma roots_bad (h : χ p = 0) : roots χ b p = if b p = 0 then 0 else {b p} := by
  rw [roots_of χ b (add_zero _) (by rw [h, mul_zero])]
  split_ifs with c <;> simp [c, Multiset.filter_singleton]

end GeneralLinearForms.ClassicalNewforms.Symm
