import Gln.ArtinConjecture.GaloisFields.TraceFormula.TestData.DiagonalConjugation
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Matrix MeasureTheory Topology ArtinGalois.EllipticWhittakerLocal
noncomputable section
namespace ArtinGaloisProofs.TestFunctionNeighbourhoods

section gen
variable {K : Type} [Field K]

theorem Yg_Lp_apply_superdiagonal {N r' : ℕ} (h2 : 2 * (r' + 1) ≤ N) (mid : Fin N → Fin N → K) (b : QL.OffBlockIndex N (r' + 1) → K)
    (p : Matrix (Fin (r' + 1)) (Fin (r' + 1)) K)
    (hl : ∀ j, p (Fin.last r') j = if j = Fin.last r' then 1 else 0) {i j : Fin N} (hij : i.val + 1 = j.val) :
    UnipotentOfCoordinates₂ N (r' + 1) mid (DiagonalConjugateRows p b) i j = UnipotentOfCoordinates₂ N (r' + 1) mid b i j := by
  by_cases hi : i.val < r' + 1
  · by_cases hj : j.val < r' + 1
    · rw [Yg_apply_of_col_lt _ _ hj, Yg_apply_of_col_lt _ _ hj]
    · rw [Yg_Lp_apply_eq_sum_of_row_lt h2 mid b p hi hj, Yg_apply_eq_ext_of_row_lt h2 mid b hi hj]
      have t : ∀ k : Fin N, upperLeftCornerMatrix N p i k = if i = k then 1 else 0 := by
        intro k
        by_cases hk : k.val < r' + 1
        · rw [upperLeftCornerMatrix_apply_of_lt p hi hk]
          have hi' : (⟨i, hi⟩ : Fin (r' + 1)) = Fin.last r' := Fin.ext (by simp only [Fin.val_last]; omega)
          rw [hi', hl]
          by_cases e : i = k
          · rw [if_pos e, if_pos (Fin.ext (by simp only [Fin.val_last]; rw [← e]; omega))]
          · rw [if_neg e, if_neg]; intro e'; apply e; apply Fin.ext
            have := congrArg Fin.val e'; simp only [Fin.val_last] at this; omega
        · rw [upperLeftCornerMatrix_topRight_eq_zero p hi hk, if_neg]; intro e; rw [e] at hi; exact hk hi
      simp_rw [t, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq Finset.univ i, if_pos (Finset.mem_univ _)]
  · exact Yg_Lp_apply_of_not_row_lt mid b p hi

theorem super_sum {N r' : ℕ} (h2 : 2 * (r' + 1) ≤ N) (mid : Fin N → Fin N → K) (b : QL.OffBlockIndex N (r' + 1) → K)
    (p : Matrix (Fin (r' + 1)) (Fin (r' + 1)) K)
    (hl : ∀ j, p (Fin.last r') j = if j = Fin.last r' then 1 else 0) :
    (∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then UnipotentOfCoordinates₂ N (r' + 1) mid (DiagonalConjugateRows p b) i j else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then UnipotentOfCoordinates₂ N (r' + 1) mid b i j else 0 := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · exact Yg_Lp_apply_superdiagonal h2 mid b p hl h
  · rfl

theorem ext_add {N r : ℕ} (b b' : QL.OffBlockIndex N r → K) (k j : Fin N) : ext (b + b') k j = ext b k j + ext b' k j := by
  unfold ext; split_ifs <;> simp

theorem ext_smul {N r : ℕ} (c : K) (b : QL.OffBlockIndex N r → K) (k j : Fin N) : ext (c • b) k j = c * ext b k j := by
  unfold ext; split_ifs <;> simp

theorem Lp_add {N r : ℕ} (p : Matrix (Fin r) (Fin r) K) (b b' : QL.OffBlockIndex N r → K) : DiagonalConjugateRows p (b + b') = DiagonalConjugateRows p b + DiagonalConjugateRows p b' := by
  funext ij
  simp only [DiagonalConjugateRows, Pi.add_apply]
  split_ifs
  · simp only [ext_add, mul_add, Finset.sum_add_distrib]
  · rfl

theorem Lp_smul {N r : ℕ} (p : Matrix (Fin r) (Fin r) K) (c : K) (b : QL.OffBlockIndex N r → K) : DiagonalConjugateRows p (c • b) = c • DiagonalConjugateRows p b := by
  funext ij
  simp only [DiagonalConjugateRows, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; rw [ext_smul]; ring
  · rfl

theorem Lp_one {N r : ℕ} (b : QL.OffBlockIndex N r → K) : DiagonalConjugateRows (1 : Matrix (Fin r) (Fin r) K) b = b := by
  funext ij
  obtain ⟨⟨i, j⟩, h⟩ := ij
  simp only [DiagonalConjugateRows]
  split_ifs with hi
  · rw [upperLeftCornerMatrix_one]
    simp_rw [Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ i, if_pos (Finset.mem_univ _)]
    simp only [ext, dif_pos h]
  · rfl

theorem Lp_comp {N r : ℕ} (h2 : 2 * r ≤ N) (p q : Matrix (Fin r) (Fin r) K) (b : QL.OffBlockIndex N r → K) :
    DiagonalConjugateRows q (DiagonalConjugateRows p b) = DiagonalConjugateRows (q * p) b := by
  funext ij
  obtain ⟨⟨i, j⟩, h⟩ := ij
  have hj : ¬ j.val < r := h.2.1
  simp only [DiagonalConjugateRows]
  split_ifs with hi
  · have t : ∀ k : Fin N, upperLeftCornerMatrix N q i k * ext (DiagonalConjugateRows p b) k j = upperLeftCornerMatrix N q i k * ∑ l : Fin N, upperLeftCornerMatrix N p k l * ext b l j := by
      intro k
      by_cases hk : k.val < r
      · congr 1
        have c3 : k < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ k.val ∧ ¬ (r ≤ k.val ∧ j.val < N - r) := by
          rw [Fin.lt_def]; omega
        simp only [ext, dif_pos c3, DiagonalConjugateRows, if_pos hk]
      · rw [upperLeftCornerMatrix_topRight_eq_zero q hi hk, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun k _ => t k, upperLeftCornerMatrix_mul (by omega)]
    simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · rfl

def LpE {N r : ℕ} (h2 : 2 * r ≤ N) (p q : Matrix (Fin r) (Fin r) K) (hpq : p * q = 1) (hqp : q * p = 1) :
    (QL.OffBlockIndex N r → K) ≃ₗ[K] (QL.OffBlockIndex N r → K) where
  toFun := DiagonalConjugateRows p
  invFun := DiagonalConjugateRows q
  map_add' := Lp_add p
  map_smul' := Lp_smul p
  left_inv b := by show DiagonalConjugateRows q (DiagonalConjugateRows p b) = b; rw [Lp_comp h2, hqp, Lp_one]
  right_inv b := by show DiagonalConjugateRows p (DiagonalConjugateRows q b) = b; rw [Lp_comp h2, hpq, Lp_one]

end gen

section norm
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem norm_upperLeftCornerMatrix_le_one {N r : ℕ} (p : Matrix (Fin r) (Fin r) K) (hp : ∀ i j, ‖p i j‖ ≤ 1) (i k : Fin N) : ‖upperLeftCornerMatrix N p i k‖ ≤ 1 := by
  simp only [upperLeftCornerMatrix, Matrix.of_apply]; split_ifs
  · exact hp _ _
  · simp
  · simp

theorem Lp_ball {N r : ℕ} (p : Matrix (Fin r) (Fin r) K) (hp : ∀ i j, ‖p i j‖ ≤ 1) (b : QL.OffBlockIndex N r → K)
    (hb : ∀ x, ‖b x‖ ≤ 1) (x : QL.OffBlockIndex N r) : ‖DiagonalConjugateRows p b x‖ ≤ 1 := by
  simp only [DiagonalConjugateRows]; split_ifs
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
    rw [norm_mul]
    have : ‖ext b k x.1.2‖ ≤ 1 := by unfold ext; split_ifs <;> simp [hb]
    calc ‖upperLeftCornerMatrix N p x.1.1 k‖ * ‖ext b k x.1.2‖ ≤ 1 * 1 := mul_le_mul (norm_upperLeftCornerMatrix_le_one p hp _ _) this (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · exact hb x

theorem mp_ball {ι : Type} [Fintype ι] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [μ.IsAddHaarMeasure] (L : (ι → K) ≃ₗ[K] (ι → K))
    (hL : ∀ b : ι → K, (∀ i, ‖b i‖ ≤ 1) → ∀ i, ‖L b i‖ ≤ 1)
    (hL' : ∀ b : ι → K, (∀ i, ‖b i‖ ≤ 1) → ∀ i, ‖L.symm b i‖ ≤ 1) :
    MeasurePreserving L (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  set ν := Measure.pi fun _ : ι => μ
  have hc : Continuous L := LinearMap.continuous_of_finiteDimensional L.toLinearMap
  have hc' : Continuous L.symm := LinearMap.continuous_of_finiteDimensional L.symm.toLinearMap
  have hm : Measurable L := hc.measurable
  have : (ν.map L).IsAddHaarMeasure := L.toAddEquiv.isAddHaarMeasure_map ν hc hc'
  have e := Measure.isAddLeftInvariant_eq_smul (ν.map L) ν
  have hpre : L ⁻¹' Metric.closedBall (0 : ι → K) 1 = Metric.closedBall 0 1 := by
    ext b
    simp only [Set.mem_preimage, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    constructor
    · intro h i; have := hL' (L b) h i; simpa using this
    · intro h; exact hL b h
  have hO : (ν.map L) (Metric.closedBall 0 1) = ν (Metric.closedBall 0 1) := by
    rw [Measure.map_apply hm Metric.isClosed_closedBall.measurableSet, hpre]
  have h0 : ν (Metric.closedBall (0 : ι → K) 1) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (Metric.isOpen_ball.measure_pos ν ⟨0, Metric.mem_ball_self one_pos⟩)
      (measure_mono Metric.ball_subset_closedBall))
  have ht : ν (Metric.closedBall (0 : ι → K) 1) ≠ ⊤ := (isCompact_closedBall 0 1).measure_lt_top.ne
  rw [e, Measure.coe_nnreal_smul_apply] at hO
  have hc1 : ((ν.map L).addHaarScalarFactor ν : ENNReal) = 1 := (ENNReal.mul_left_inj h0 ht).1 (by rw [one_mul]; exact hO)
  have hc2 : (ν.map L).addHaarScalarFactor ν = 1 := by exact_mod_cast hc1
  exact ⟨hm, by rw [e, hc2, one_smul]⟩

end norm
end ArtinGaloisProofs.TestFunctionNeighbourhoods
