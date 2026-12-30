import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AlgebraicAnalyticLemmas

open Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFractionsVieta
open GeneralLinearForms.EigenvectorFromZeros

theorem hs_eq (e U : ℕ → ℂ) (M : ℕ) (h0 : ∀ r, r < M → U r = 0) (h1 : U M = 1)
    (hr : ∀ k, U (k + M + 1) = ∑ i ∈ Finset.range (M + 1), (-1) ^ i * e (i + 1) * U (k + M - i)) :
    ∀ n, hs e (M + 1) n = U (n + M) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [hs, h1]
    | succ n =>
      rw [hs, Finset.sum_fin_eq_sum_range, show n + 1 + M = n + M + 1 by omega, hr n]
      have e1 : ∀ i ∈ Finset.range (n + 1), (if h : i < n + 1 then
          (if (⟨i, h⟩ : Fin (n + 1)).val < M + 1 then (-1) ^ (⟨i, h⟩ : Fin (n + 1)).val * e ((⟨i, h⟩ : Fin (n + 1)).val + 1) * hs e (M + 1) (n - (⟨i, h⟩ : Fin (n + 1)).val) else 0) else 0)
          = if i < M + 1 then (-1) ^ i * e (i + 1) * U (n + M - i) else 0 := by
        intro i hi
        have hi' : i < n + 1 := Finset.mem_range.1 hi
        rw [dif_pos hi']
        simp only
        rw [ih (n - i) (by omega), show n - i + M = n + M - i by omega]
      rw [Finset.sum_congr rfl e1]
      have e2 : ∀ i ∈ Finset.range (M + 1), (-1) ^ i * e (i + 1) * U (n + M - i)
          = if i < n + 1 then (-1) ^ i * e (i + 1) * U (n + M - i) else 0 := by
        intro i hi
        have hi' : i < M + 1 := Finset.mem_range.1 hi
        split_ifs with h
        · rfl
        · rw [h0 _ (by omega), mul_zero]
      rw [Finset.sum_congr rfl e2, ← Finset.sum_filter, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      tauto

def w {m : ℕ} (β : Fin m → ℂ) (j : Fin m) : ℂ := (∏ i ∈ Finset.univ.erase j, (β j - β i))⁻¹

theorem lag {M : ℕ} (β : Fin (M + 1) → ℂ) (hβ : Function.Injective β) (r : ℕ) (hr : r ≤ M) :
    ∑ j, w β j * β j ^ r = if r = M then 1 else 0 := by
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := β) hβ.injOn (P := (X : ℂ[X]) ^ r)
    (by rw [degree_X_pow, Finset.card_univ, Fintype.card_fin]; exact_mod_cast Nat.lt_succ_of_le hr)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, coeff_X_pow, eval_pow, eval_X] at h
  rw [show (∑ j, w β j * β j ^ r) = ∑ i, β i ^ r / ∏ j ∈ Finset.univ.erase i, (β i - β j) from
    Finset.sum_congr rfl fun j _ => by rw [w, div_eq_mul_inv, mul_comm], ← h]
  simp only [eq_comm]

theorem vieta {M : ℕ} (β : Fin (M + 1) → ℂ) (j : Fin (M + 1)) (k : ℕ) :
    β j ^ (k + M + 1) = ∑ i ∈ Finset.range (M + 1),
      (-1) ^ i * (Finset.univ.val.map β).esymm (i + 1) * β j ^ (k + M - i) := by
  have h := congrArg (eval (β j)) (Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map β))
  have hz : eval (β j) ((Finset.univ.val.map β).map fun t => X - C t).prod = 0 := by
    rw [Multiset.map_map, eval_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_zero
    rw [Multiset.mem_map]
    exact ⟨j, Finset.mem_univ_val j, by simp⟩
  have he0 : (Finset.univ.val.map β).esymm 0 = 1 := by simp [Multiset.esymm]
  rw [hz, eval_finsetSum, Finset.sum_range_succ'] at h
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, eval_mul, eval_pow,
    eval_neg, eval_one, eval_C, eval_X, pow_zero, he0, one_mul, Nat.sub_zero] at h
  have h2 : β j ^ (M + 1) = ∑ i ∈ Finset.range (M + 1),
      (-1) ^ i * (Finset.univ.val.map β).esymm (i + 1) * β j ^ (M - i) := by
    rw [eq_comm, ← sub_eq_zero, ← neg_eq_zero, h, neg_sub, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show M + 1 - (i + 1) = M - i by omega]
    ring
  rw [show k + M + 1 = k + (M + 1) by omega, pow_add, h2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < M + 1 := Finset.mem_range.1 hi
  rw [show k + M - i = k + (M - i) by omega, pow_add]
  ring

theorem hs_sum {M : ℕ} (β : Fin (M + 1) → ℂ) (hβ : Function.Injective β) (n : ℕ) :
    hs (fun i => (Finset.univ.val.map β).esymm i) (M + 1) n = ∑ j, w β j * β j ^ (n + M) := by
  apply hs_eq (fun i => (Finset.univ.val.map β).esymm i) (fun k => ∑ j, w β j * β j ^ k) M
  · intro r hr
    rw [lag β hβ r hr.le, if_neg hr.ne]
  · rw [lag β hβ M le_rfl, if_pos rfl]
  · intro k
    rw [Finset.sum_congr rfl fun j _ => by rw [vieta β j k, Finset.mul_sum], Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

end GeneralLinearForms.Proofs₂.PartialFractionsVieta
