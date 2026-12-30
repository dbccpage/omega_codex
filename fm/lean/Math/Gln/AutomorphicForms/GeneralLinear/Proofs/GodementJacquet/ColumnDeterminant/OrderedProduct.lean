import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.CapelliOperator

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ColumnDeterminantExpansion

variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ}

def P (M : Fin n → Fin n → Fin n → R) (c d : Fin n → Fin n) : R :=
  ((List.finRange n).map fun k => M k (c k) (d k)).prod

def F (M : Fin n → Fin n → Fin n → R) (a b : Fin n → Fin n) : R :=
  ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • P M (a ∘ σ) b

theorem two_zero {x : R} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; simp
  have := congrArg (fun z => (2 : ℂ)⁻¹ • z) h2
  simpa [smul_smul] using this

theorem F_left (M : Fin n → Fin n → Fin n → R) (a b : Fin n → Fin n) (τ : Equiv.Perm (Fin n)) :
    F M (a ∘ τ) b = (τ.sign : ℤ) • F M a b := by
  unfold F
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  have : (a ∘ τ) ∘ σ = a ∘ ⇑(τ * σ) := by ext; simp
  simp only [Equiv.coe_mulLeft, this, smul_smul, Equiv.Perm.sign_mul, Units.val_mul]
  rw [← mul_assoc]
  have : ((τ.sign : ℤ)) * (τ.sign : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self]; rfl
  rw [this, one_mul]

theorem F_left_zero (M : Fin n → Fin n → Fin n → R) (a b : Fin n → Fin n)
    (h : ¬ Function.Injective a) : F M a b = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, hne⟩ := h
  have h1 : a ∘ (Equiv.swap i j) = a := by
    ext k
    by_cases hi : k = i
    · subst hi; simp [hij]
    by_cases hj : k = j
    · subst hj; simp [hij]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have h2 := F_left M a b (Equiv.swap i j)
  rw [h1, Equiv.Perm.sign_swap hne] at h2
  exact two_zero (by simpa using h2)

theorem split (i i' : Fin n) (h : i'.val = i.val + 1) :
    ∃ l1 l2 : List (Fin n), List.finRange n = l1 ++ (i :: i' :: l2) ∧ i ∉ l1 ∧ i' ∉ l1 ∧ i ∉ l2 ∧ i' ∉ l2 := by
  have hl : (List.finRange n).length = n := List.length_finRange
  have e1 : List.finRange n = (List.finRange n).take i.val ++ (i :: i' :: (List.finRange n).drop (i.val + 1 + 1)) := by
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange n)]
    congr 1
    rw [List.drop_eq_getElem_cons (by rw [hl]; exact i.2), List.drop_eq_getElem_cons (by rw [hl, ← h]; exact i'.2)]
    have a1 : (List.finRange n)[i.val]'(by rw [hl]; exact i.2) = i := Fin.ext (by simp)
    have a2 : (List.finRange n)[i.val + 1]'(by rw [hl, ← h]; exact i'.2) = i' := Fin.ext (by simp [h])
    rw [a1, a2]
  refine ⟨_, _, e1, ?_⟩
  have nd := List.nodup_finRange n
  rw [e1] at nd
  rw [List.nodup_append] at nd
  obtain ⟨_, n2, n3⟩ := nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at n2
  refine ⟨fun hm => n3 _ hm _ (by simp) rfl, fun hm => n3 _ hm _ (by simp) rfl, n2.1.2, n2.2.1⟩

theorem P_split (i i' : Fin n) (h : i'.val = i.val + 1) : ∃ l1 l2 : List (Fin n),
    (i ∉ l1 ∧ i' ∉ l1 ∧ i ∉ l2 ∧ i' ∉ l2) ∧ ∀ f : Fin n → R,
    ((List.finRange n).map f).prod = (l1.map f).prod * (f i * f i') * (l2.map f).prod := by
  obtain ⟨l1, l2, e, hh⟩ := split i i' h
  refine ⟨l1, l2, hh, fun f => ?_⟩
  rw [e]; simp [mul_assoc]

end GeneralLinearForms.GodementJacquet.ColumnDeterminantExpansion
