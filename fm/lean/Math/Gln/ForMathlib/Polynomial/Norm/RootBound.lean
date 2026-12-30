import Gln.ForMathlib.LinearAlgebra.Determinant.Bounds

open Finset

namespace Polynomial

variable {K : Type*} [NormedField K] {p : K[X]} {a x y : K} {ε : ℝ}

theorem IsRoot.norm_leadingCoeff_mul_le (root : p.IsRoot a) :
    ‖p.leadingCoeff * a‖ ≤ ∑ i ∈ range (p.natDegree + 1), ‖p.coeff i‖ := by
  obtain rfl | hp := eq_or_ne p 0
  · simp
  let B := ∑ i ∈ range p.natDegree, ‖p.coeff i‖₊
  have sup_le : (range p.natDegree).sup (‖p.coeff ·‖₊) ≤ B :=
    Finset.sup_le fun i hi ↦ single_le_sum (f := (‖p.coeff ·‖₊)) (fun _ _ ↦ zero_le) hi
  have cauchy : ‖a‖₊ ≤ B / ‖p.leadingCoeff‖₊ + 1 := by
    grw [root.norm_lt_cauchyBound hp, cauchyBound, sup_le]
  have leading_ne : ‖p.leadingCoeff‖ ≠ 0 := by simpa using hp
  calc ‖p.leadingCoeff * a‖ ≤ ‖p.leadingCoeff‖ * (B / ‖p.leadingCoeff‖ + 1) :=
        norm_mul_le_of_le le_rfl cauchy
    _ = B + ‖p.leadingCoeff‖ := by field
    _ = _ := by simp [B, sum_range_succ]

theorem Monic.norm_le_sum_of_isRoot (monic : p.Monic) (root : p.IsRoot a) :
    ‖a‖ ≤ ∑ i ∈ range p.natDegree, ‖p.coeff i‖ + 1 := by
  simpa [sum_range_succ, monic.leadingCoeff] using root.norm_leadingCoeff_mul_le

theorem Monic.exists_norm_pow_le_of_isRoot (hp : p.Monic) (hy : p.IsRoot y) :
    ∃ j < p.natDegree, ‖y‖ ^ (p.natDegree - j) ≤ 2 ^ (p.natDegree - j) * ‖p.coeff j‖ := by
  by_contra! small
  set n := p.natDegree
  have hn : 0 < n := natDegree_pos_iff_degree_pos.2 (degree_pos_of_root hp.ne_zero hy)
  have pos : 0 < ‖y‖ ^ n := (small 0 hn).trans_le' (by positivity)
  have term_le (j) (hj : j ∈ range n) : 2 ^ n * ‖p.coeff j * y ^ j‖ ≤ 2 ^ j * ‖y‖ ^ n := by
    grw [← pow_sub_mul_pow 2 (mem_range_le hj), ← pow_sub_mul_pow ‖y‖ (mem_range_le hj),
      ← small j (mem_range.1 hj), norm_mul, norm_pow]
    exact le_of_eq (by ring)
  rw [IsRoot, eval_eq_sum_range, sum_range_succ, hp.coeff_natDegree, one_mul,
    add_eq_zero_iff_neg_eq] at hy
  have le : 2 ^ n * ‖y‖ ^ n ≤ (∑ j ∈ range n, 2 ^ j) * ‖y‖ ^ n := by
    grw [sum_mul, ← sum_le_sum term_le, ← mul_sum, ← norm_sum_le, ← norm_pow, ← hy, norm_neg]
  rw [geom_sum_eq (by norm_num)] at le
  linarith

section IsAlgClosed

variable [IsAlgClosed K]

theorem norm_eval_eq_prod_roots (p : K[X]) (x : K) :
    ‖p.eval x‖ = ‖p.leadingCoeff‖ * (p.roots.map (‖x - ·‖)).prod := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul]
  exact congrArg _ (Multiset.prod_hom' _ (normHom (α := K)) _).symm

theorem Monic.exists_isRoot_norm_sub_lt (monic : p.Monic) (hε : 0 ≤ ε)
    (small : ‖p.eval x‖ < ε ^ p.natDegree) : ∃ r, p.IsRoot r ∧ ‖x - r‖ < ε := by
  contrapose! small with far
  grw [norm_eval_eq_prod_roots p x, ← Multiset.prod_map_le_prod_map₀ (fun _ ↦ ε) _ (fun _ _ ↦ hε)
    fun r hr ↦ far r (isRoot_of_mem_roots hr)]
  simp [monic.leadingCoeff, (IsAlgClosed.splits p).natDegree_eq_card_roots]

end IsAlgClosed

end Polynomial
