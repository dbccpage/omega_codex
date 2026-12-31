import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.PositiveMonoid.MatrixBlocks
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonoidActionMultiplicative₂
open ArtinGaloisProofs.AuxiliaryPlaceOperator

section blk3
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {N : ℕ} (k0 : ℕ)

theorem lowerBlockDet_two_diagonal_product_congr (ϖ : L) (hϖ : v ϖ ≤ 1) (hϖ0 : ϖ ≠ 0) (k k' : ℕ) (g a h : Matrix (Fin N) (Fin N) L)
    (hg : ∀ i j, v (g i j) ≤ 1) (ha : ∀ i j, v (a i j) ≤ 1) (hh : ∀ i j, v (h i j) ≤ 1)
    (hgs : ∀ i l : Fin N, k0 ≤ i.val → ¬ k0 ≤ l.val → v (g i l) < 1)
    (has : ∀ i l : Fin N, k0 ≤ i.val → ¬ k0 ≤ l.val → v (a i l) < 1)
    (hdg : v (bS k0 g).det = 1) (hda : v (bS k0 a).det = 1) (hdh : v (bS k0 h).det = 1) :
    ∃ m : ℕ, ∃ E : L, (bS k0 (g * Matrix.diagonal (dd ϖ k) * a * Matrix.diagonal (dd ϖ k') * h)).det = ϖ ^ m * E ∧
      v (E - (bS k0 g).det * (bS k0 a).det * (bS k0 h).det) < 1 := by
  set P := bS k0 g with hP
  have hPu : IsUnit P.det := by
    rw [isUnit_iff_ne_zero]; intro h0; rw [h0, Valuation.map_zero] at hdg; exact zero_ne_one hdg
  have hPi : ∀ i j, v (P⁻¹ i j) ≤ 1 := inv_int v P (valuation_bS_le_one v k0 g hg) hdg
  set σ := Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => (dd ϖ k i.1)⁻¹) * (P⁻¹ * bL k0 g) *
    Matrix.diagonal (fun l : {l : Fin N // ¬ k0 ≤ l.val} => dd ϖ k l.1) with hσd
  have hσ : ∀ i l, v (σ i l) < 1 := valuation_conj_lower_left_block_lt_one v k0 ϖ hϖ hϖ0 k _
    (valuation_integral_mul_small_lt_one v _ _ hPi (fun i l => hgs i.1 l.1 i.2 l.2))
  have hPσ : P * Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => dd ϖ k i.1) * σ =
      bL k0 g * Matrix.diagonal (fun l : {l : Fin N // ¬ k0 ≤ l.val} => dd ϖ k l.1) := by
    have e1 := diag_inv (fun i : {i : Fin N // k0 ≤ i.val} => dd ϖ k i.1) (fun i => diagonal_pattern_entry_ne_zero ϖ hϖ0 k i.1)
    rw [hσd]
    calc P * Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => dd ϖ k i.1) *
          (Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => (dd ϖ k i.1)⁻¹) * (P⁻¹ * bL k0 g) *
            Matrix.diagonal (fun l : {l : Fin N // ¬ k0 ≤ l.val} => dd ϖ k l.1))
        = P * (Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => dd ϖ k i.1) *
          Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => (dd ϖ k i.1)⁻¹)) * P⁻¹ * bL k0 g *
            Matrix.diagonal (fun l : {l : Fin N // ¬ k0 ≤ l.val} => dd ϖ k l.1) := by
          simp only [Matrix.mul_assoc]
      _ = bL k0 g * Matrix.diagonal (fun l : {l : Fin N // ¬ k0 ≤ l.val} => dd ϖ k l.1) := by
          rw [e1, Matrix.mul_one, Matrix.mul_nonsing_inv P hPu, Matrix.one_mul]
  clear_value σ
  set α := bS k0 a + σ * bU k0 a with hα
  set β := bL k0 a + σ * bT k0 a with hβ
  clear_value α β P
  have hG22 : bS k0 (g * Matrix.diagonal (dd ϖ k) * a) =
      P * Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => dd ϖ k i.1) * α := by
    rw [bS_mul_eq_add_bL_mul_bU, bS_mul_diagonal, bL_mul_diagonal, ← hP, ← hPσ, hα, Matrix.mul_add]; simp only [Matrix.mul_assoc]
  have hG21 : bL k0 (g * Matrix.diagonal (dd ϖ k) * a) =
      P * Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => dd ϖ k i.1) * β := by
    rw [bL_mul_eq_add_bL_mul_bT, bS_mul_diagonal, bL_mul_diagonal, ← hP, ← hPσ, hβ, Matrix.mul_add]; simp only [Matrix.mul_assoc]
  have hαs : ∀ i j, v ((σ * bU k0 a) i j) < 1 := valuation_small_mul_integral_lt_one v _ _ hσ (fun i j => ha _ _)
  have hαi : ∀ i j, v (α i j) ≤ 1 := fun i j => by
    rw [hα, Matrix.add_apply]
    exact le_trans (Valuation.map_add _ _ _) (max_le (ha _ _) (hαs i j).le)
  have hαc : v (α.det - (bS k0 a).det) < 1 := by
    refine det_cong v _ _ hαi (valuation_bS_le_one v k0 a ha) fun i j => ?_
    rw [hα, Matrix.add_apply, add_sub_cancel_left]; exact hαs i j
  have hdα : v α.det = 1 := by
    rw [← hda]; apply Valuation.map_eq_of_sub_lt; rw [hda]; exact hαc
  have hαu : IsUnit α.det := by
    rw [isUnit_iff_ne_zero]; intro h0; rw [h0, Valuation.map_zero] at hdα; exact zero_ne_one hdα
  have hβs : ∀ i l, v (β i l) < 1 := fun i l => by
    rw [hβ, Matrix.add_apply]
    exact Valuation.map_add_lt _ (has i.1 l.1 i.2 l.2) (valuation_small_mul_integral_lt_one v _ _ hσ (fun i j => ha _ _) i l)
  set τ := Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => (dd ϖ k' i.1)⁻¹) * (α⁻¹ * β) *
    Matrix.diagonal (fun l : {l : Fin N // ¬ k0 ≤ l.val} => dd ϖ k' l.1) with hτd
  have hτ : ∀ i l, v (τ i l) < 1 := valuation_conj_lower_left_block_lt_one v k0 ϖ hϖ hϖ0 k' _
    (valuation_integral_mul_small_lt_one v _ _ (inv_int v α hαi hdα) hβs)
  have hατ : α * Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => dd ϖ k' i.1) * τ =
      β * Matrix.diagonal (fun l : {l : Fin N // ¬ k0 ≤ l.val} => dd ϖ k' l.1) := by
    have e1 := diag_inv (fun i : {i : Fin N // k0 ≤ i.val} => dd ϖ k' i.1) (fun i => diagonal_pattern_entry_ne_zero ϖ hϖ0 k' i.1)
    rw [hτd]
    calc α * Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => dd ϖ k' i.1) *
          (Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => (dd ϖ k' i.1)⁻¹) * (α⁻¹ * β) *
            Matrix.diagonal (fun l : {l : Fin N // ¬ k0 ≤ l.val} => dd ϖ k' l.1))
        = α * (Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => dd ϖ k' i.1) *
          Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => (dd ϖ k' i.1)⁻¹)) * α⁻¹ * β *
            Matrix.diagonal (fun l : {l : Fin N // ¬ k0 ≤ l.val} => dd ϖ k' l.1) := by
          simp only [Matrix.mul_assoc]
      _ = β * Matrix.diagonal (fun l : {l : Fin N // ¬ k0 ≤ l.val} => dd ϖ k' l.1) := by
          rw [e1, Matrix.mul_one, Matrix.mul_nonsing_inv α hαu, Matrix.one_mul]
  clear_value τ
  set H := bS k0 h with hH
  set H' := H + τ * bU k0 h with hH'
  clear_value H' H
  have hY : bS k0 (g * Matrix.diagonal (dd ϖ k) * a * Matrix.diagonal (dd ϖ k') * h) =
      P * Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => dd ϖ k i.1) *
        (α * Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => dd ϖ k' i.1) * H') := by
    rw [bS_mul_eq_add_bL_mul_bU, bS_mul_diagonal, bL_mul_diagonal, hG22, hG21, ← hH, hH']
    rw [show P * Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => dd ϖ k i.1) * β *
        Matrix.diagonal (fun l : {l : Fin N // ¬ k0 ≤ l.val} => dd ϖ k' l.1) * bU k0 h =
      P * Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => dd ϖ k i.1) *
        (α * Matrix.diagonal (fun i : {i : Fin N // k0 ≤ i.val} => dd ϖ k' i.1) * τ) * bU k0 h by
      rw [hατ]; simp only [Matrix.mul_assoc]]
    simp only [Matrix.mul_assoc, Matrix.mul_add]
  obtain ⟨m1, hm1⟩ := exists_prod_eq_pow_of_eq_or_eq_one ϖ (Finset.univ : Finset {i : Fin N // k0 ≤ i.val}) (fun i => dd ϖ k i.1)
    (fun l => by simp only [dd]; split_ifs <;> simp)
  obtain ⟨m2, hm2⟩ := exists_prod_eq_pow_of_eq_or_eq_one ϖ (Finset.univ : Finset {i : Fin N // k0 ≤ i.val}) (fun i => dd ϖ k' i.1)
    (fun l => by simp only [dd]; split_ifs <;> simp)
  refine ⟨m1 + m2, P.det * α.det * H'.det, ?_, ?_⟩
  · rw [hY, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_diagonal, hm1, hm2, pow_add]
    ring
  · have hPi1 : v P.det ≤ 1 := det_int v P (by rw [hP]; exact valuation_bS_le_one v k0 g hg)
    have hts : ∀ i j, v ((τ * bU k0 h) i j) < 1 := valuation_small_mul_integral_lt_one v _ _ hτ (fun i j => hh _ _)
    have hH'i : ∀ i j, v (H' i j) ≤ 1 := fun i j => by
      rw [hH', Matrix.add_apply]
      exact le_trans (Valuation.map_add _ _ _) (max_le (by rw [hH]; exact hh _ _) (hts i j).le)
    have hH'c : v (H'.det - H.det) < 1 := by
      refine det_cong v _ _ hH'i (by rw [hH]; exact valuation_bS_le_one v k0 h hh) fun i j => ?_
      rw [hH', Matrix.add_apply, add_sub_cancel_left]; exact hts i j
    have hH'1 : v H'.det ≤ 1 := det_int v _ hH'i
    have hai : v (bS k0 a).det ≤ 1 := det_int v _ (valuation_bS_le_one v k0 a ha)
    have e : P.det * α.det * H'.det - P.det * (bS k0 a).det * H.det =
        P.det * (α.det - (bS k0 a).det) * H'.det + P.det * (bS k0 a).det * (H'.det - H.det) := by ring
    rw [e]
    exact Valuation.map_add_lt _ (v_mul_lt v (v_mul_lt' v hPi1 hαc) hH'1) (v_mul_lt' v (v_mul_le1 v hPi1 hai) hH'c)

end blk3
end ArtinGaloisProofs.MonoidActionMultiplicative₂
