import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.UnitPartResidue
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryPlaceOperator
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

variable {B : Base} {D : Datum B} {w : RamanujanSelberg.Pl D.K}

abbrev GLw (D : Datum B) (w : RamanujanSelberg.Pl D.K) : Type := GL (Fin D.N) (w.adicCompletion D.K)

theorem blockDet_eq_det_block (k : ℕ) (g : GLw D w) : lowerBlockDet D k g = (bS k g.val).det := rfl

theorem exp_lt : (WithZero.exp (-((1 : ℕ) : ℤ)) : WithZero (Multiplicative ℤ)) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem valued_apply_le_one_of_mem_parahoric {g : GLw D w} (hg : g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (i j : Fin D.N) : Valued.v (g.val i j) ≤ 1 := hg.1.1 i j

theorem valued_inv_apply_le_one_of_mem_parahoric {g : GLw D w} (hg : g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (i j : Fin D.N) : Valued.v (g⁻¹.val i j) ≤ 1 := hg.1.2 i j

theorem valued_lowerLeft_lt_one_of_mem_parahoric {g : GLw D w} (hs : Str D w) (hg : g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (i l : Fin D.N)
    (hi : B.b + 1 ≤ i.val) (hl : ¬ B.b + 1 ≤ l.val) : Valued.v (g.val i l) < 1 :=
  lt_of_le_of_lt (hg.2 i l (by rw [if_pos hs]; omega)) exp_lt

theorem valued_upperRight_lt_one_of_mem_parahoric {g : GLw D w} (hs : ¬ Str D w) (hg : g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (l j : Fin D.N)
    (hl : ¬ B.b + 1 ≤ l.val) (hj : B.b + 1 ≤ j.val) : Valued.v (g.val l j) < 1 :=
  lt_of_le_of_lt (hg.2 l j (by rw [if_neg hs]; omega)) exp_lt

theorem blockDet_mul_congr_of_mem_parahoric {g h : GLw D w} (hg : g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (hh : h ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) :
    Valued.v (lowerBlockDet D (B.b + 1) (g * h) - lowerBlockDet D (B.b + 1) g * lowerBlockDet D (B.b + 1) h) < 1 := by
  rw [blockDet_eq_det_block, blockDet_eq_det_block, blockDet_eq_det_block, Units.val_mul]
  refine blk_cong Valued.v (B.b + 1) g.val h.val (valued_apply_le_one_of_mem_parahoric hg) (valued_apply_le_one_of_mem_parahoric hh) ?_
  by_cases hs : Str D w
  · exact Or.inl fun i l hi hl => valued_lowerLeft_lt_one_of_mem_parahoric hs hg i l hi hl
  · exact Or.inr fun l j hl hj => valued_upperRight_lt_one_of_mem_parahoric hs hh l j hl hj

theorem bS_one_eq_one (k : ℕ) : bS k (1 : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) = 1 := by
  ext i j
  simp only [bS, Matrix.one_apply, Subtype.ext_iff]

theorem blockDet_one₂ : lowerBlockDet D (B.b + 1) (1 : GLw D w) = 1 := by
  rw [blockDet_eq_det_block, Units.val_one, bS_one_eq_one, Matrix.det_one]

theorem valued_blockDet_le_one_of_mem_parahoric (g : GLw D w) (hg : g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) : Valued.v (lowerBlockDet D (B.b + 1) g) ≤ 1 := by
  rw [blockDet_eq_det_block]; exact det_int Valued.v _ fun i j => valued_apply_le_one_of_mem_parahoric hg _ _

theorem blockDet_mul_blockDet_inv_congr_one {g : GLw D w} (hg : g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (hg' : g⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) :
    Valued.v (lowerBlockDet D (B.b + 1) g * lowerBlockDet D (B.b + 1) g⁻¹ - 1) < 1 := by
  have h := blockDet_mul_congr_of_mem_parahoric hg hg'
  rw [mul_inv_cancel, blockDet_one₂, ← Valuation.map_neg, neg_sub] at h
  exact h

theorem valued_blockDet_eq_one_of_mem_parahoric {g : GLw D w} (hg : g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (hg' : g⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) :
    Valued.v (lowerBlockDet D (B.b + 1) g) = 1 :=
  unit_of_cong Valued.v (valued_blockDet_le_one_of_mem_parahoric g hg) (valued_blockDet_le_one_of_mem_parahoric _ hg') (blockDet_mul_blockDet_inv_congr_one hg hg')

theorem th_val (g : GLw D w) : (inverseTransposeHom₄ g).val = (g⁻¹.val).transpose := rfl

theorem blockDet_thetaGL_eq_blockDet_inv (g : GLw D w) : lowerBlockDet D (B.b + 1) (inverseTransposeHom₄ g) = lowerBlockDet D (B.b + 1) g⁻¹ := by
  rw [blockDet_eq_det_block, blockDet_eq_det_block, th_val]
  rw [show bS (B.b + 1) (g⁻¹.val).transpose = (bS (B.b + 1) g⁻¹.val).transpose from rfl, Matrix.det_transpose]

theorem th_str {g : GLw D w} (hs : ¬ Str D w) (hg' : g⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (i l : Fin D.N)
    (hi : B.b + 1 ≤ i.val) (hl : ¬ B.b + 1 ≤ l.val) : Valued.v ((inverseTransposeHom₄ g).val i l) < 1 := by
  rw [th_val, Matrix.transpose_apply]; exact valued_upperRight_lt_one_of_mem_parahoric hs hg' l i hl hi

theorem th_int {g : GLw D w} (hg : g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (i j : Fin D.N) : Valued.v ((inverseTransposeHom₄ g).val i j) ≤ 1 := by
  rw [th_val, Matrix.transpose_apply]; exact valued_inv_apply_le_one_of_mem_parahoric hg _ _

theorem th_diag (T : GLw D w) (d : Fin D.N → w.adicCompletion D.K) (hd : ∀ j, d j ≠ 0)
    (hT : T.val = Matrix.diagonal d) : (inverseTransposeHom₄ T).val = Matrix.diagonal fun j => (d j)⁻¹ := by
  rw [th_val]
  have h1 : T⁻¹.val = Matrix.diagonal fun j => (d j)⁻¹ := by
    rw [Matrix.coe_units_inv, hT]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    conv_rhs => rw [← Matrix.diagonal_one]
    congr 1; funext j; exact inv_mul_cancel₀ (hd j)
  rw [h1, Matrix.diagonal_transpose]

end ArtinGaloisProofs.AuxiliaryPlaceOperator
