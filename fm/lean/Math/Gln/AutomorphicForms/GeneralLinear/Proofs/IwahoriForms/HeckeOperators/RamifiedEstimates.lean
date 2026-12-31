import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.HeckeOperators.CosetPermutation

open Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriOperatorCharacter
open GeneralLinearForms.Proofs₂.TypeSubgroup GeneralLinearForms.Proofs₂.IwahoriOperatorFixedVectors

variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}

def IsLowerEntriesBounded (r : ℝ) (M : Matrix (Fin n) (Fin n) K) : Prop := ∀ a b, b < a → ‖M a b‖ ≤ r

theorem norm_sum_le_of_forall_norm_le₂ {ι : Type*} (s : Finset ι) (f : ι → K) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr h

theorem mul_LT {r : ℝ} (hr : 0 ≤ r) {y z : Matrix (Fin n) (Fin n) K} (hy : IsIntegralMatrix₁₄ y) (hyl : IsLowerEntriesBounded r y) (hz : IsIntegralMatrix₁₄ z)
    (hzl : IsLowerEntriesBounded r z) : IsLowerEntriesBounded r (y * z) := fun a b hab => by
  rw [mul_apply]
  refine norm_sum_le_of_forall_norm_le₂ _ _ hr fun c _ => ?_
  rw [norm_mul]
  rcases lt_or_ge b c with h | h
  · exact (mul_le_of_le_one_left (norm_nonneg _) (hy _ _)).trans (hzl _ _ h)
  · exact (mul_le_of_le_one_right (norm_nonneg _) (hz _ _)).trans (hyl _ _ (lt_of_le_of_lt h hab))

theorem norm_mul_diag_sub_le_of_isLowerEntriesBounded {r : ℝ} (hr : 0 ≤ r) {y z : Matrix (Fin n) (Fin n) K} (hy : IsIntegralMatrix₁₄ y) (hyl : IsLowerEntriesBounded r y) (hz : IsIntegralMatrix₁₄ z)
    (hzl : IsLowerEntriesBounded r z) (a : Fin n) : ‖(y * z) a a - y a a * z a a‖ ≤ r := by
  rw [mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_sub_cancel_left]
  refine norm_sum_le_of_forall_norm_le₂ _ _ hr fun c hc => ?_
  rw [norm_mul]
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hc) with h | h
  · exact (mul_le_of_le_one_right (norm_nonneg _) (hz _ _)).trans (hyl _ _ h)
  · exact (mul_le_of_le_one_left (norm_nonneg _) (hy _ _)).trans (hzl _ _ h)

theorem blk_low {i : ℕ} (β : Blk n i → K) (a b : Fin n) (h : b ≤ a) : blk β a b = 0 := by
  have h1 : ¬(a.val < i ∧ i ≤ b.val) := fun h' => by have : b.val ≤ a.val := h; omega
  simp [blk, h1]

theorem LT_one_sub_blk {r : ℝ} (hr : 0 ≤ r) {i : ℕ} (β : Blk n i → K) : IsLowerEntriesBounded r (1 - blk β) := fun a b hab => by
  rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hab), blk_low β a b hab.le]; simpa

theorem up_LT {r : ℝ} (hr : 0 ≤ r) {i : ℕ} (β : Blk n i → K) : IsLowerEntriesBounded r (1 + blk β) := fun a b hab => by
  rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hab), blk_low β a b hab.le]; simpa

theorem wT {r : ℝ} (hr : 0 ≤ r) {i : ℕ} (τ : Kˣ) (hτ : ‖(τ : K)‖ ≤ 1) (x : GL (Fin n) K) (h1 : IsIntegralMatrix₁₄ x.val)
    (h3 : IsLowerEntriesBounded r x.val) {β β' : Blk n i → K} (lb : ∀ p, ‖β p‖ ≤ 1) (lb' : ∀ p, ‖β' p‖ ≤ 1) :
    IsLowerEntriesBounded r (W i τ β' (x * uni β)).val ∧ ∀ a, ‖(W i τ β' (x * uni β)).val a a - x.val a a‖ ≤ r := by
  have e1 : (x * uni β).val = x.val * (1 + blk β) := rfl
  have c1 : ∀ x : K, (↑τ⁻¹ : K) * x * τ = x := fun x => by
    rw [mul_right_comm, Units.inv_mul, one_mul]
  have I1 := isIntegralMatrix_mul h1 (integral_one_add_block lb)
  have L1 := mul_LT hr h1 h3 (integral_one_add_block lb) (up_LT hr β)
  have L2 := mul_LT hr (Ig_one_sub_blk lb') (LT_one_sub_blk hr β') I1 L1
  have D1 := fun a => norm_mul_diag_sub_le_of_isLowerEntriesBounded hr h1 h3 (integral_one_add_block lb) (up_LT hr β) a
  have D2 := fun a => norm_mul_diag_sub_le_of_isLowerEntriesBounded hr (Ig_one_sub_blk lb') (LT_one_sub_blk hr β') I1 L1 a
  constructor
  · intro a b hab
    have hab' : b.val < a.val := hab
    rw [W_val, partialDiagonal_inv_mul_mul_apply, e1]
    by_cases ha : a.val < i <;> by_cases hb : b.val < i
    · rw [if_pos ha, if_pos hb, c1]; exact L2 a b hab
    · omega
    · rw [if_neg ha, if_pos hb, one_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hτ).trans (L2 a b hab)
    · rw [if_neg ha, if_neg hb, one_mul, mul_one]; exact L2 a b hab
  · intro a
    have ew : (W i τ β' (x * uni β)).val a a = ((1 - blk β') * (x.val * (1 + blk β))) a a := by
      rw [W_val, partialDiagonal_inv_mul_mul_apply, e1]
      by_cases ha : a.val < i
      · rw [if_pos ha, if_pos ha, c1]
      · rw [if_neg ha, if_neg ha, one_mul, mul_one]
    have d1 := D1 a
    have d2 := D2 a
    rw [Matrix.add_apply, Matrix.one_apply_eq, blk_low β a a le_rfl, add_zero, mul_one] at d1
    rw [Matrix.sub_apply, Matrix.one_apply_eq, blk_low β' a a le_rfl, sub_zero, one_mul] at d2
    rw [ew, ← sub_add_sub_cancel _ ((x.val * (1 + blk β)) a a)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le d2 d1)

theorem dg1 (x : GL (Fin n) K) (h1 : IsIntegralMatrix₁₄ x.val) (h2 : IsIntegralMatrix₁₄ x.inv) (h3 : Lw x.val) (a : Fin n) : ‖x.val a a‖ = 1 := by
  have dy := nd1 h1 h2 x.inv_val
  have zl : Lw x.inv := lowerSmall_of_mul_eq_one_of_norm_det_eq_one h1 h3 dy x.inv_val
  have := mul_diag h1 h3 h2 zl a
  rw [x.val_inv, Matrix.one_apply_eq, norm_sub_rev] at this
  have n1 := norm_eq_one this norm_one
  rw [norm_mul] at n1
  refine le_antisymm (h1 a a) ?_
  calc 1 = ‖x.val a a‖ * ‖x.inv a a‖ := n1.symm
    _ ≤ ‖x.val a a‖ * 1 := mul_le_mul_of_nonneg_left (h2 a a) (norm_nonneg _)
    _ = _ := mul_one _

theorem wEq {H : Type} [Group H] {t u x b w : H} (e : x * (b * t) = u * t * w) : w = t⁻¹ * u⁻¹ * (x * b) * t := by
  have : w = (u * t)⁻¹ * (x * (b * t)) := by rw [e]; group
  rw [this]; group

end GeneralLinearForms.Proofs₂.IwahoriOperatorCharacter
