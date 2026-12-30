import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.NormCondition

namespace PadicSections
namespace G

open Polynomial

open Classical in
theorem card_fixed_points_quadraticFamily {K : Type} [Field K] [IsAlgClosed K] (p N m : ℕ) [Fact p.Prime]
    [CharP K p] (hpN : N + 1 = p ^ 2) (hm : 1 ≤ m) (ζ ζi t a : K) (hζ : ζ ≠ 0) (hζN : ζ ^ N = 1)
    (hζi : ζi = ζ⁻¹) (A : Prop) [Decidable A] (hA : a = 0 ↔ A) :
    Set.ncard {P : K × K | P.2 ^ p - P.2 = P.1 ^ (2 * N) + t * P.1 ^ N ∧
      ζ * P.1 ^ ((N + 1) ^ m) = P.1 ∧ P.2 ^ ((N + 1) ^ m) + a = P.2} =
    (if A then p else 0) + N * p *
      (((X ^ ((N + 1) ^ m) - X : K[X]).roots.toFinset).filter (fun x => x ≠ 0 ∧
        ∏ i ∈ Finset.range m, x ^ ((N + 1) ^ i) = ζi ∧
        ∑ i ∈ Finset.range m, (x ^ 2 + t * x) ^ ((N + 1) ^ i) +
          (∑ i ∈ Finset.range m, (x ^ 2 + t * x) ^ ((N + 1) ^ i)) ^ p = -a)).card := by
  have hp : p.Prime := Fact.out
  have h2 := hp.two_le
  have hN0 : N ≠ 0 := by
    intro h; rw [h] at hpN; nlinarith
  have hNK : (N : K) ≠ 0 := by
    have e : ((N + 1 : ℕ) : K) = 0 := by rw [hpN]; push_cast; simp [CharP.cast_eq_zero]
    intro h; push_cast at e; rw [h, zero_add] at e; exact one_ne_zero e
  have hQ0 : (N + 1) ^ m ≠ 0 := pow_ne_zero _ (Nat.succ_ne_zero _)
  have hQ1 : 1 < (N + 1) ^ m := Nat.one_lt_pow (by omega) (by omega)
  have hXQ : (X ^ ((N + 1) ^ m) - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hQ1
  have hY : ∀ y w b : K, y ^ p - y = w → (y ^ ((N + 1) ^ m) + b = y ↔
      ∑ i ∈ Finset.range m, w ^ ((N + 1) ^ i) + (∑ i ∈ Finset.range m, w ^ ((N + 1) ^ i)) ^ p = -b) := by
    intro y w b h; rw [hpN]; exact pow_add_eq_self_iff_trace_eq_neg p y w b h m
  have hByMem : ∀ w y : K, y ∈ (X ^ p - X - C w : K[X]).roots.toFinset ↔ y ^ p - y = w := by
    intro w y
    rw [mem_roots_toFinset_iff_eval_eq_zero (separable_artinSchreier_poly p w).ne_zero]
    simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  have hBy : ∀ w : K, (X ^ p - X - C w : K[X]).roots.toFinset.card = p := by
    intro w; rw [card_roots_toFinset_eq_natDegree_of_separable (separable_artinSchreier_poly p w), natDegree_artinSchreier_poly p hp]
  have hAzMem : ∀ x z : K, z ∈ (X ^ N - C x : K[X]).roots.toFinset ↔ z ^ N = x := by
    intro x z
    rw [mem_roots_toFinset_iff_eval_eq_zero (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hN0) x)]
    simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  have hAz : ∀ x : K, x ≠ 0 → (X ^ N - C x : K[X]).roots.toFinset.card = N := by
    intro x hx; rw [card_roots_toFinset_eq_natDegree_of_separable (separable_X_pow_sub_C x hNK hx), natDegree_X_pow_sub_C]
  have h0sum : ∀ k : ℕ, ∑ i ∈ Finset.range k, (0 : K) ^ ((N + 1) ^ i) = 0 := fun k =>
    Finset.sum_eq_zero (fun i _ => zero_pow (pow_ne_zero _ (Nat.succ_ne_zero _)))
  set Fi := ((X ^ ((N + 1) ^ m) - X : K[X]).roots.toFinset).filter (fun x => x ≠ 0 ∧
        ∏ i ∈ Finset.range m, x ^ ((N + 1) ^ i) = ζi ∧
        ∑ i ∈ Finset.range m, (x ^ 2 + t * x) ^ ((N + 1) ^ i) +
          (∑ i ∈ Finset.range m, (x ^ 2 + t * x) ^ ((N + 1) ^ i)) ^ p = -a) with hFi
  set S0 : Finset (K × K) := if A then ({0} : Finset K) ×ˢ (X ^ p - X - C 0 : K[X]).roots.toFinset
    else ∅ with hS0
  set S1 : Finset (K × K) := Fi.biUnion (fun x => (X ^ N - C x : K[X]).roots.toFinset ×ˢ
    (X ^ p - X - C (x ^ 2 + t * x) : K[X]).roots.toFinset) with hS1
  have hset : {P : K × K | P.2 ^ p - P.2 = P.1 ^ (2 * N) + t * P.1 ^ N ∧
      ζ * P.1 ^ ((N + 1) ^ m) = P.1 ∧ P.2 ^ ((N + 1) ^ m) + a = P.2} = ↑(S0 ∪ S1) := by
    ext ⟨z, y⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_union, Set.mem_union, Finset.mem_coe, hS1,
      Finset.mem_biUnion, Finset.mem_product, hFi, Finset.mem_filter, hAzMem, hByMem]
    by_cases hz : z = 0
    · subst hz
      rw [zero_pow (by omega), zero_pow hN0, zero_pow hQ0]
      simp only [mul_zero, add_zero, true_and]
      constructor
      · rintro ⟨h1, h3⟩
        left
        rw [hS0]
        have e := (hY y 0 a h1).1 h3
        rw [h0sum, zero_pow hp.ne_zero, add_zero, zero_eq_neg] at e
        rw [if_pos (hA.1 e)]
        simp only [Finset.mem_product, Finset.mem_singleton, true_and, hByMem]; exact h1
      · rintro (h | ⟨x, ⟨_, hx0, _⟩, hzx, _⟩)
        swap
        · exact absurd hzx.symm hx0
        rw [hS0] at h
        by_cases hAA : A
        · rw [if_pos hAA] at h
          simp only [Finset.mem_product, Finset.mem_singleton, true_and, hByMem] at h
          refine ⟨h, ?_⟩
          rw [hY y 0 a h, h0sum, zero_pow hp.ne_zero, add_zero, hA.2 hAA, neg_zero]
        · rw [if_neg hAA] at h; exact absurd h (Finset.notMem_empty _)
    · have hno : (z, y) ∉ S0 := by
        rw [hS0]; split_ifs
        · intro h; rw [Finset.mem_product, Finset.mem_singleton] at h; exact hz h.1
        · exact Finset.notMem_empty _
      simp only [hno, false_or]
      have hzN : z ^ (2 * N) = (z ^ N) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hzN]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hnm := (mul_pow_eq_self_iff_norm_eq_inv N m ζ z hz hζ).1 h2
        refine ⟨z ^ N, ⟨?_, pow_ne_zero _ hz, by rw [hζi]; exact hnm, (hY y _ a h1).1 h3⟩, rfl, h1⟩
        rw [mem_roots_toFinset_iff_eval_eq_zero hXQ]
        simp only [eval_sub, eval_pow, eval_X, sub_eq_zero]
        exact pow_pow_succ_pow_eq_self_of_prod_eq_inv N m ζ z hζN hnm
      · rintro ⟨x, ⟨_, _, hnm, htr⟩, hzx, hyx⟩
        subst hzx
        refine ⟨hyx, (mul_pow_eq_self_iff_norm_eq_inv N m ζ z hz hζ).2 (by rw [← hζi]; exact hnm), (hY y _ a hyx).2 htr⟩
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    rintro ⟨z, y⟩ h0 h1
    rw [hS1, Finset.mem_biUnion] at h1
    obtain ⟨x, hx, hzy⟩ := h1
    rw [Finset.mem_product, hAzMem] at hzy
    rw [hFi, Finset.mem_filter] at hx
    rw [hS0] at h0
    split_ifs at h0
    · rw [Finset.mem_product, Finset.mem_singleton] at h0
      have := hzy.1; rw [h0.1, zero_pow hN0] at this; exact hx.2.1 this.symm
    · exact Finset.notMem_empty _ h0
  have hpd : (Fi : Set K).PairwiseDisjoint (fun x => (X ^ N - C x : K[X]).roots.toFinset ×ˢ
      (X ^ p - X - C (x ^ 2 + t * x) : K[X]).roots.toFinset) := by
    intro x1 _ x2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨z, y⟩ h1 h2
    rw [Finset.mem_product, hAzMem] at h1 h2
    exact hne (h1.1.symm.trans h2.1)
  rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, hS1, Finset.card_biUnion hpd]
  congr 1
  · rw [hS0]; split_ifs
    · rw [Finset.card_product, Finset.card_singleton, hBy, one_mul]
    · rfl
  · rw [Finset.sum_congr rfl (g := fun _ => N * p), Finset.sum_const, smul_eq_mul]
    · ring
    · intro x hx
      rw [hFi, Finset.mem_filter] at hx
      rw [Finset.card_product, hAz x hx.2.1, hBy]

end G
end PadicSections
