import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Lat

open Matrix

noncomputable section

variable {K : Type} [NormedField K] [IsUltrametricDist K]

def closedUnitBallSubring (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

def openUnitBallIdeal (K : Type) [NormedField K] [IsUltrametricDist K] : Ideal (closedUnitBallSubring K) where
  carrier := {x | ‖(x : K)‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [smul_eq_mul, Set.mem_ofPred_eq, Subring.coe_mul, norm_mul] at *
    calc ‖(c : K)‖ * ‖(x : K)‖ ≤ 1 * ‖(x : K)‖ :=
          mul_le_mul_of_nonneg_right c.2 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

theorem norm_matrix_mul_entry_le_one {m : ℕ} (A B : Matrix (Fin m) (Fin m) K)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) : ∀ i j, ‖(A * B) i j‖ ≤ 1 := by
  intro i j
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro k _
  rw [norm_mul]
  exact mul_le_one₀ (hA i k) (norm_nonneg _) (hB k j)

theorem norm_det_eq_one_of_norm_sub_one_lt_one₂ {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) (hE : ∀ i j, ‖(M - 1) i j‖ < 1) : ‖M.det‖ = 1 := by
  let M' : Matrix (Fin m) (Fin m) (closedUnitBallSubring K) := fun i j => ⟨M i j, hM i j⟩
  have hmap : M'.map (Ideal.Quotient.mk (openUnitBallIdeal K)) = 1 := by
    ext i j
    rw [Matrix.map_apply, Matrix.one_apply]
    split_ifs with h
    · rw [← map_one (Ideal.Quotient.mk (openUnitBallIdeal K)), Ideal.Quotient.eq]
      show ‖M i j - 1‖ < 1
      have := hE i j
      rwa [Matrix.sub_apply, Matrix.one_apply, if_pos h] at this
    · rw [← map_zero (Ideal.Quotient.mk (openUnitBallIdeal K)), Ideal.Quotient.eq]
      show ‖M i j - 0‖ < 1
      have := hE i j
      rwa [Matrix.sub_apply, Matrix.one_apply, if_neg h] at this
  have hdet : Ideal.Quotient.mk (openUnitBallIdeal K) M'.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, Matrix.det_one]
  have hcoe : ((M'.det : closedUnitBallSubring K) : K) = M.det := by
    rw [show ((M'.det : closedUnitBallSubring K) : K) = (closedUnitBallSubring K).subtype M'.det from rfl, RingHom.map_det]
    rfl
  rw [← map_one (Ideal.Quotient.mk (openUnitBallIdeal K)), Ideal.Quotient.eq] at hdet
  have h1 : ‖M.det - 1‖ < 1 := by
    have : ‖((M'.det - 1 : closedUnitBallSubring K) : K)‖ < 1 := hdet
    rwa [AddSubgroupClass.coe_sub, hcoe, OneMemClass.coe_one] at this
  have : M.det = 1 + (M.det - 1) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h1.ne'),
    norm_one]
  exact max_eq_left h1.le

def inverseEntryBound {m : ℕ} (g : Matrix (Fin m) (Fin m) K) : ℝ := 1 + ∑ i, ∑ j, ‖g⁻¹ i j‖

theorem inverseEntryBound_pos {m : ℕ} (g : Matrix (Fin m) (Fin m) K) : 0 < inverseEntryBound g := by
  unfold inverseEntryBound
  have : 0 ≤ ∑ i, ∑ j, ‖g⁻¹ i j‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  linarith

theorem entry_le_bound {m : ℕ} (g : Matrix (Fin m) (Fin m) K) (i k : Fin m) :
    ‖g⁻¹ i k‖ ≤ inverseEntryBound g := by
  unfold inverseEntryBound
  have h1 : ‖g⁻¹ i k‖ ≤ ∑ j, ‖g⁻¹ i j‖ :=
    Finset.single_le_sum (f := fun j => ‖g⁻¹ i j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ k)
  have h2 : ∑ j, ‖g⁻¹ i j‖ ≤ ∑ i', ∑ j, ‖g⁻¹ i' j‖ :=
    Finset.single_le_sum (f := fun i' => ∑ j, ‖g⁻¹ i' j‖)
      (fun i' _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
  linarith

theorem norm_inv_mul_sub_one_entry_lt_one_of_close {m : ℕ} (g g1 : Matrix (Fin m) (Fin m) K) (hg : g.det ≠ 0)
    (hclose : ∀ i j, ‖g1 i j - g i j‖ < 1 / inverseEntryBound g) :
    (∀ i j, ‖(g⁻¹ * g1 - 1) i j‖ < 1) ∧ (∀ i j, ‖(g⁻¹ * g1) i j‖ ≤ 1) := by
  have hB := inverseEntryBound_pos g
  have hsplit : g⁻¹ * g1 - 1 = g⁻¹ * (g1 - g) := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.2 hg)]
  have hE : ∀ i j, ‖(g⁻¹ * g1 - 1) i j‖ < 1 := by
    intro i j
    have : Nonempty (Fin m) := ⟨i⟩
    rw [hsplit, Matrix.mul_apply]
    obtain ⟨k, -, hk⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.univ : Finset (Fin m))
      (fun k => g⁻¹ i k * (g1 - g) k j)
    refine lt_of_le_of_lt hk ?_
    rw [norm_mul, Matrix.sub_apply]
    calc ‖g⁻¹ i k‖ * ‖g1 k j - g k j‖ ≤ inverseEntryBound g * ‖g1 k j - g k j‖ :=
          mul_le_mul_of_nonneg_right (entry_le_bound g i k) (norm_nonneg _)
      _ < inverseEntryBound g * (1 / inverseEntryBound g) := mul_lt_mul_of_pos_left (hclose k j) hB
      _ = 1 := by field_simp
  refine ⟨hE, fun i j => ?_⟩
  have : (g⁻¹ * g1) i j = (g⁻¹ * g1 - 1) i j + (1 : Matrix (Fin m) (Fin m) K) i j := by
    rw [Matrix.sub_apply]; ring
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hE i j).le ?_)
  rw [Matrix.one_apply]; split_ifs <;> simp

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Lat
