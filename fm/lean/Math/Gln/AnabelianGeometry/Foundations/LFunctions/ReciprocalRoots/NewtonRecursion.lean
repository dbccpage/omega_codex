import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace EsymmNewtonRecursion

open Polynomial

variable {K : Type*} [Field K]

theorem esymm_zero' (s : Multiset K) : s.esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

theorem esymm_cons' (a : K) (s : Multiset K) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem coeff_prod (s : Multiset K) : ∀ k : ℕ,
    ((s.map fun a => (1 - C a * X : K[X])).prod).coeff k = (-1) ^ k * s.esymm k := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => simp [esymm_zero']
    | succ k => simp [Multiset.esymm, coeff_one, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    intro k
    rw [Multiset.map_cons, Multiset.prod_cons]
    cases k with
    | zero => rw [mul_coeff_zero, ih 0]; simp [esymm_zero']
    | succ k =>
      rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul, ih, ih, esymm_cons',
        pow_succ]
      ring

theorem coeff_fin_prod {r : ℕ} (α : Fin r → K) (k : ℕ) :
    (∏ i, (1 - C (α i) * X : K[X])).coeff k = (-1) ^ k * (Finset.univ.val.map α).esymm k := by
  rw [Finset.prod_eq_multiset_prod, ← coeff_prod, Multiset.map_map]
  rfl

theorem newton_aeval {r : ℕ} (α : Fin r → K) (N : ℕ) :
    (N : K) * (Finset.univ.val.map α).esymm N = (-1) ^ (N + 1) *
      ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal N : Finset (ℕ × ℕ)) with a.1 < N,
        (-1) ^ a.1 * (Finset.univ.val.map α).esymm a.1 * ∑ j, α j ^ a.2 := by
  have h := congrArg (MvPolynomial.aeval α) (MvPolynomial.mul_esymm_eq_sum (Fin r) K N)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] at h
  exact h

theorem newton_rec {r : ℕ} (α : Fin r → K) (N : ℕ) (hN : 1 ≤ N) :
    (N : K) * (∏ i, (1 - C (α i) * X : K[X])).coeff N =
      ∑ m ∈ Finset.Icc 1 N, (-(∑ j, α j ^ m)) * (∏ i, (1 - C (α i) * X : K[X])).coeff (N - m) := by
  simp only [coeff_fin_prod]
  have hS : ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal N : Finset (ℕ × ℕ)) with a.1 < N,
        (-1) ^ a.1 * (Finset.univ.val.map α).esymm a.1 * ∑ j, α j ^ a.2 =
      ∑ m ∈ Finset.Icc 1 N, (-1 : K) ^ (N - m) * (Finset.univ.val.map α).esymm (N - m) *
        ∑ j, α j ^ m := by
    refine Finset.sum_nbij' (fun a => a.2) (fun m => (N - m, m)) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp at ha ⊢
      omega
    · intro m hm
      simp at hm ⊢
      omega
    · intro a ha
      simp at ha
      ext <;> simp <;> omega
    · intro m hm
      rfl
    · intro a ha
      simp at ha
      have : a.1 = N - a.2 := by omega
      rw [this]
  have hn := newton_aeval α N
  rw [hS] at hn
  have hsign : (-1 : K) ^ N * (-1) ^ (N + 1) = -1 := by
    rw [← pow_add]
    exact Odd.neg_one_pow ⟨N, by ring⟩
  calc (N : K) * ((-1) ^ N * (Finset.univ.val.map α).esymm N)
        = (-1) ^ N * ((N : K) * (Finset.univ.val.map α).esymm N) := by ring
    _ = (-1) ^ N * ((-1) ^ (N + 1) *
          ∑ m ∈ Finset.Icc 1 N, (-1 : K) ^ (N - m) * (Finset.univ.val.map α).esymm (N - m) *
            ∑ j, α j ^ m) := by rw [hn]
    _ = -∑ m ∈ Finset.Icc 1 N, (-1 : K) ^ (N - m) * (Finset.univ.val.map α).esymm (N - m) *
            ∑ j, α j ^ m := by
          rw [← mul_assoc, hsign, neg_one_mul]
    _ = _ := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring

end EsymmNewtonRecursion
end G
end PadicSections
