import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.PositiveMonoid.BlockDeterminantProduct
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.LocalTerms
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonoidActionMultiplicative₂
open ArtinGalois.Fam ArtinGaloisProofs.AuxiliaryPlaceOperator
open DworkFamily.St (Fld Qb Zb Ql)

variable {B : Base} {D : Datum B} {w : RamanujanSelberg.Pl D.K}

theorem valuation_sub_lt_one_trans₄ {a b c : w.adicCompletion D.K} (h1 : Valued.v (a - b) < 1) (h2 : Valued.v (b - c) < 1) :
    Valued.v (a - c) < 1 := by
  have e : a - c = (a - b) + (b - c) := by ring
  rw [e]; exact Valuation.map_add_lt _ h1 h2

theorem lowerBlockDet_mul_two_positive_diagonals {a1 a2 a3 T T' : GLw D w} (h1 : a1 ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (h1' : a1⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1)
    (h2 : a2 ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (h2' : a2⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1)
    (h3 : a3 ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (h3' : a3⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1)
    (h12 : a1 * a2 ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (h23' : (a2 * a3)⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1)
    (h123 : a1 * a2 * a3 ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (h123' : (a1 * a2 * a3)⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1)
    (ϖ : w.adicCompletion D.K) (hϖ : Valued.v ϖ < 1) (hϖ0 : ϖ ≠ 0) (k k' : ℕ)
    (hT : T.val = Matrix.diagonal fun j : Fin D.N => if j.val < k then (if Str D w then ϖ else ϖ⁻¹) else 1)
    (hT' : T'.val = Matrix.diagonal fun j : Fin D.N => if j.val < k' then (if Str D w then ϖ else ϖ⁻¹) else 1) :
    IsUniformizerPowerCongruent D w (leviLowerBlockDet D w (B.b + 1) (a1 * T * a2 * T' * a3)) (lowerBlockDet D (B.b + 1) (a1 * a2 * a3)) ϖ := by
  unfold leviLowerBlockDet IsUniformizerPowerCongruent
  by_cases hs : Str D w
  · have hd : ∀ (S : GLw D w) (kk : ℕ), S.val = (Matrix.diagonal fun j : Fin D.N =>
        if j.val < kk then (if Str D w then ϖ else ϖ⁻¹) else 1) → S.val = Matrix.diagonal (dd ϖ kk) := by
      intro S kk hS; rw [hS]; congr 1; funext j; simp only [dd, if_pos hs]
    obtain ⟨m, E, hE, hc⟩ := lowerBlockDet_two_diagonal_product_congr Valued.v (B.b + 1) ϖ hϖ.le hϖ0 k k' a1.val a2.val a3.val (valued_apply_le_one_of_mem_parahoric h1) (valued_apply_le_one_of_mem_parahoric h2)
      (valued_apply_le_one_of_mem_parahoric h3) (fun i l hi hl => valued_lowerLeft_lt_one_of_mem_parahoric hs h1 i l hi hl) (fun i l hi hl => valued_lowerLeft_lt_one_of_mem_parahoric hs h2 i l hi hl)
      (valued_blockDet_eq_one_of_mem_parahoric h1 h1') (valued_blockDet_eq_one_of_mem_parahoric h2 h2') (valued_blockDet_eq_one_of_mem_parahoric h3 h3')
    refine ⟨m, E, ?_, ?_⟩
    · rw [if_pos hs, blockDet_eq_det_block]; simp only [Units.val_mul]; rw [hd T k hT, hd T' k' hT']; exact hE
    · rw [if_pos hs]
      have f1 := blockDet_mul_congr_of_mem_parahoric h12 h3
      have f2 := blockDet_mul_congr_of_mem_parahoric h1 h2
      have hd3 : Valued.v (lowerBlockDet D (B.b + 1) a3) ≤ 1 := valued_blockDet_le_one_of_mem_parahoric _ h3
      refine valuation_sub_lt_one_trans₄ (b := lowerBlockDet D (B.b + 1) a1 * lowerBlockDet D (B.b + 1) a2 * lowerBlockDet D (B.b + 1) a3) hc ?_
      have e : lowerBlockDet D (B.b + 1) a1 * lowerBlockDet D (B.b + 1) a2 * lowerBlockDet D (B.b + 1) a3 - lowerBlockDet D (B.b + 1) (a1 * a2 * a3) =
          (lowerBlockDet D (B.b + 1) a1 * lowerBlockDet D (B.b + 1) a2 - lowerBlockDet D (B.b + 1) (a1 * a2)) * lowerBlockDet D (B.b + 1) a3 +
            (lowerBlockDet D (B.b + 1) (a1 * a2) * lowerBlockDet D (B.b + 1) a3 - lowerBlockDet D (B.b + 1) (a1 * a2 * a3)) := by ring
      rw [e]
      refine Valuation.map_add_lt _ (v_mul_lt Valued.v ?_ hd3) ?_
      · rw [← Valuation.map_neg, neg_sub]; exact f2
      · rw [← Valuation.map_neg, neg_sub]; exact f1
  · have hd : ∀ (S : GLw D w) (kk : ℕ), S.val = (Matrix.diagonal fun j : Fin D.N =>
        if j.val < kk then (if Str D w then ϖ else ϖ⁻¹) else 1) → (inverseTransposeHom₄ S).val = Matrix.diagonal (dd ϖ kk) := by
      intro S kk hS
      rw [th_diag S (fun j : Fin D.N => if j.val < kk then ϖ⁻¹ else 1) (fun j => by split_ifs <;> simp [hϖ0])
        (by rw [hS]; congr 1; funext j; rw [if_neg hs])]
      congr 1; funext j; simp only [dd]; split_ifs <;> simp
    have hu : ∀ {a : GLw D w}, a ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 → a⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 →
        Valued.v (bS (B.b + 1) (inverseTransposeHom₄ a).val).det = 1 := fun ha ha' => by
      rw [← blockDet_eq_det_block, blockDet_thetaGL_eq_blockDet_inv]; exact valued_blockDet_eq_one_of_mem_parahoric ha' (by rw [inv_inv]; exact ha)
    obtain ⟨m, E, hE, hc⟩ := lowerBlockDet_two_diagonal_product_congr Valued.v (B.b + 1) ϖ hϖ.le hϖ0 k k' (inverseTransposeHom₄ a1).val (inverseTransposeHom₄ a2).val (inverseTransposeHom₄ a3).val
      (th_int h1) (th_int h2) (th_int h3) (fun i l hi hl => th_str hs h1' i l hi hl)
      (fun i l hi hl => th_str hs h2' i l hi hl) (hu h1 h1') (hu h2 h2') (hu h3 h3')
    refine ⟨m, E, ?_, ?_⟩
    · rw [if_neg hs, blockDet_eq_det_block]; simp only [map_mul, Units.val_mul]; rw [hd T k hT, hd T' k' hT']; exact hE
    · rw [if_neg hs]
      rw [← blockDet_eq_det_block, ← blockDet_eq_det_block, ← blockDet_eq_det_block, blockDet_thetaGL_eq_blockDet_inv, blockDet_thetaGL_eq_blockDet_inv, blockDet_thetaGL_eq_blockDet_inv] at hc
      set P := lowerBlockDet D (B.b + 1) a1⁻¹ * lowerBlockDet D (B.b + 1) a2⁻¹ * lowerBlockDet D (B.b + 1) a3⁻¹ with hP
      set Y := lowerBlockDet D (B.b + 1) (a1 * a2 * a3) with hY
      set c := lowerBlockDet D (B.b + 1) (a1 * a2 * a3)⁻¹ with hc'
      have hYi : Valued.v Y ≤ 1 := valued_blockDet_le_one_of_mem_parahoric _ h123
      have h32 : a3⁻¹ * a2⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 := by rw [← mul_inv_rev]; exact h23'
      have k1 : Valued.v (c - P) < 1 := by
        have e0 : (a1 * a2 * a3)⁻¹ = a3⁻¹ * a2⁻¹ * a1⁻¹ := by simp only [mul_inv_rev, mul_assoc]
        rw [hc', e0]
        have g1 := blockDet_mul_congr_of_mem_parahoric h32 h1'
        have g2 := blockDet_mul_congr_of_mem_parahoric h3' h2'
        have hd1 : Valued.v (lowerBlockDet D (B.b + 1) a1⁻¹) ≤ 1 := valued_blockDet_le_one_of_mem_parahoric _ h1'
        refine valuation_sub_lt_one_trans₄ g1 ?_
        have e : lowerBlockDet D (B.b + 1) (a3⁻¹ * a2⁻¹) * lowerBlockDet D (B.b + 1) a1⁻¹ - P =
            (lowerBlockDet D (B.b + 1) (a3⁻¹ * a2⁻¹) - lowerBlockDet D (B.b + 1) a3⁻¹ * lowerBlockDet D (B.b + 1) a2⁻¹) *
              lowerBlockDet D (B.b + 1) a1⁻¹ := by rw [hP]; ring
        rw [e]; exact v_mul_lt Valued.v g2 hd1
      have k2 : Valued.v (Y * c - 1) < 1 := blockDet_mul_blockDet_inv_congr_one h123 h123'
      have e : E * Y - 1 = (E - P) * Y + (P - c) * Y + (Y * c - 1) := by ring
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (v_mul_lt Valued.v hc hYi) (v_mul_lt Valued.v ?_ hYi))) k2)
      rw [← Valuation.map_neg, neg_sub]; exact k1

end ArtinGaloisProofs.MonoidActionMultiplicative₂
