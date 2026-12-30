import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.VerticalDivisors
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.LocalIntersectionNumbers

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology Set

variable {d m : ℕ} {P : Type} [Meets d P] {D c A M H K Q : P → ℝ} {l : Filter P} {S : Set P} {x : Graph.Cycle P}

theorem rees_split (T : Local l D) (mem : c ∈ under D) (pos : ∀ p, 0 ≤ c p) (hA : IsConvex A) (hM : IsConvex M) {y : Fin (m + 1) → P → ℝ}
    (flat : ∀ i, FlatOn S (y i)) (aff : Graph.IsAffine S) (h : ∀ᶠ p in l, 0 < c p → p ∈ S ∧ c p = -(A p + M p) ∧ IsLeast (range (y · p)) (-M p))
    (zero : T.B c (cl A ^ m * (cl M + cl A) ^ m) = 0) (poly : Graph.IsPoly H) : T.B c (cl H ^ (m + m)) ≤ 0 := by
  obtain ⟨U, f, le⟩ := aff.poly poly
  refine T.rees mem pos (hA.add hM) poly.convex f (h.mono fun p h z => ⟨(h z).1, (h z).2.1, le p (h z).1⟩) ?_
  have on : ∀ᶠ p in l, c p ≠ 0 → p ∈ {p | 0 < c p} := .of_forall fun p => (pos p).lt_of_ne'
  have e := T.res_congr (S := {p | 0 < c p}) mem.1 (hA.add hM).isDivisor.neg (h.mono fun p h z => (h z).2.1)
  have nil := T.res_pow (S := {p | 0 < c p}) hM.isDivisor.neg flat (h.mono fun p h z => ⟨(h z).1, (h z).2.2⟩)
  rw [cl_neg, map_neg, Fintype.card_fin, neg_pow, (isUnit_one.neg.pow _).mul_right_eq_zero] at nil
  rw [T.eq_of_res mem on (y := (cl M + cl A) ^ (m + m)) (by simp only [map_pow, map_neg, e, cl_neg, cl_add, neg_neg, add_comm])]
  simp only [add_pow, Finset.mul_sum, map_sum, ← nsmul_eq_mul', mul_smul_comm, map_nsmul] at zero ⊢
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => nsmul_nonneg (T.nonneg mem (.of_forall pos) ((Made.pow hA _).mul ((Made.pow hM _).mul (.pow hA _)))) _] at zero
  refine Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ ?_
  obtain k | k := le_or_gt i m
  · rw [Nat.add_sub_assoc k, pow_add, mul_left_comm]
    exact (smul_eq_zero.1 (zero i (Finset.mem_range_succ_iff.2 k))).resolve_left (Nat.choose_ne_zero k)
  · rw [T.eq_of_res mem on (y := 0) (by rw [map_mul, map_pow, pow_eq_zero_of_le k nil, zero_mul, map_zero]), map_zero]

theorem Hodge.reverse (h : Hodge P) (n : Nef x) (q : IsConvex Q) (a : IsConvex H) (b : IsConvex K) (pH : 0 < dot x Q H) (pK : 0 < dot x Q K) :
    dot x Q Q * dot x H K ≤ 2 * dot x Q H * dot x Q K := by
  have l := h.index n q (u := dot x Q K • H + dot x Q H • K) ((a.isDivisor.const_mul _).add (b.isDivisor.const_mul _))
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, dot_comm K H] at l
  refine le_of_mul_le_mul_left ?_ (mul_pos pH pK)
  linarith [mul_nonneg (dot_nonneg n q q) (mul_nonneg (sq_nonneg (dot x Q K)) (dot_nonneg n a a)),
    mul_nonneg (dot_nonneg n q q) (mul_nonneg (sq_nonneg (dot x Q H)) (dot_nonneg n b b))]

end FormsAsCovers.Infinity.Phase
