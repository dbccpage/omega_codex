import Gln.ArtinConjecture.GaloisFields.RealGroups.PositiveHermitianCone.Concavity
open Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.t6_conv

variable {n : ℕ}

abbrev ColumnBlock (n : ℕ) : Type := Matrix (Fin n) (Fin 1) ℂ

abbrev BorderedBlockMatrix₂ (n : ℕ) : Type := Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ

abbrev splitE (n : ℕ) : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv

theorem splitE_inr (i : Fin 1) : splitE n (Sum.inr i) = Fin.last n := by
  rw [Subsingleton.elim i 0]
  ext
  simp

def mkBlk (B : Msq n) (U : ColumnBlock n) (σ : ℂ) : BorderedBlockMatrix₂ n :=
  fromBlocks 1 0 Uᴴ 1 * fromBlocks B 0 0 (σ • 1) * fromBlocks 1 U 0 1

theorem blockMatrix_eq_fromBlocks (B : Msq n) (U : ColumnBlock n) (σ : ℂ) :
    mkBlk B U σ = fromBlocks B (B * U) (Uᴴ * B) (Uᴴ * B * U + σ • 1) := by
  simp [mkBlk, fromBlocks_multiply, Matrix.mul_assoc]

theorem posDef_diag {B : Msq n} {σ : ℂ} (hB : B.PosDef) (hσ : 0 < σ) :
    (fromBlocks B 0 0 (σ • 1) : BorderedBlockMatrix₂ n).PosDef := by
  have hD : (σ • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosDef := PosDef.one.smul hσ
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · exact IsHermitian.fromBlocks hB.isHermitian (by simp) hD.isHermitian
  · have key : star x ⬝ᵥ ((fromBlocks B 0 0 (σ • 1) : BorderedBlockMatrix₂ n) *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (B *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ ((σ • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ (x ∘ Sum.inr)) := by
      rw [fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [key]
    by_cases h1 : x ∘ Sum.inl = (0 : Fin n → ℂ)
    · have h2 : x ∘ Sum.inr ≠ (0 : Fin 1 → ℂ) := fun h2 => hx (by
        funext i
        rcases i with i | i
        · exact congrFun h1 i
        · exact congrFun h2 i)
      rw [h1]
      simpa using hD.dotProduct_mulVec_pos h2
    · by_cases h2 : x ∘ Sum.inr = (0 : Fin 1 → ℂ)
      · rw [h2]
        simpa using hB.dotProduct_mulVec_pos h1
      · exact add_pos (hB.dotProduct_mulVec_pos h1) (hD.dotProduct_mulVec_pos h2)

theorem posDef_blockMatrix {B : Msq n} (U : ColumnBlock n) {σ : ℂ} (hB : B.PosDef) (hσ : 0 < σ) : (mkBlk B U σ).PosDef := by
  have hL : Function.Injective (fromBlocks 1 U 0 1 : BorderedBlockMatrix₂ n).mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (by simp))
  have := (posDef_diag hB hσ).conjTranspose_mul_mul_same hL
  have e : mkBlk B U σ = (fromBlocks 1 U 0 1 : BorderedBlockMatrix₂ n)ᴴ * fromBlocks B 0 0 (σ • 1) * fromBlocks 1 U 0 1 := by
    simp [mkBlk, fromBlocks_conjTranspose]
  rw [e]
  exact this

theorem det_blockMatrix₂ (B : Msq n) (U : ColumnBlock n) (σ : ℂ) : (mkBlk B U σ).det = B.det * σ := by
  simp [mkBlk, det_fromBlocks_zero₂₁]

theorem one_by_one (M : Matrix (Fin 1) (Fin 1) ℂ) : M = M 0 0 • 1 := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp

theorem blk_eq {R : BorderedBlockMatrix₂ n} (hR : R.IsHermitian) (hB : R.toBlocks₁₁.det ≠ 0) :
    R = mkBlk R.toBlocks₁₁ (R.toBlocks₁₁⁻¹ * R.toBlocks₁₂)
      ((R.toBlocks₂₂ - R.toBlocks₂₁ * R.toBlocks₁₁⁻¹ * R.toBlocks₁₂) 0 0) := by
  have hu : IsUnit R.toBlocks₁₁.det := isUnit_iff_ne_zero.2 hB
  have hBh : R.toBlocks₁₁ᴴ = R.toBlocks₁₁ := by
    ext i j
    exact hR.apply (Sum.inl i) (Sum.inl j)
  have h21 : R.toBlocks₂₁ = R.toBlocks₁₂ᴴ := by
    ext i j
    exact (hR.apply (Sum.inr i) (Sum.inl j)).symm
  have hUB : (R.toBlocks₁₁⁻¹ * R.toBlocks₁₂)ᴴ * R.toBlocks₁₁ = R.toBlocks₂₁ := by
    rw [conjTranspose_mul, conjTranspose_nonsing_inv, hBh, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one, h21]
  rw [blockMatrix_eq_fromBlocks, hUB, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul,
    ← one_by_one, Matrix.mul_assoc]
  conv_lhs => rw [← fromBlocks_toBlocks R]
  congr 1
  abel

def blkOf (Q : Msq (n + 1)) : BorderedBlockMatrix₂ n := Q.submatrix (splitE n) (splitE n)

def chartA (Q : Msq (n + 1)) : Msq n := (blkOf Q).toBlocks₁₁⁻¹

def chartU (Q : Msq (n + 1)) : ColumnBlock n := chartA Q * (blkOf Q).toBlocks₁₂

def chartT (Q : Msq (n + 1)) : ℝ := Real.log Q.det.re

def mkMat (A : Msq n) (U : ColumnBlock n) (t : ℝ) : Msq (n + 1) :=
  (mkBlk A⁻¹ U ((Real.exp t : ℂ) * A.det)).submatrix (splitE n).symm (splitE n).symm

theorem blk_posDef {Q : Msq (n + 1)} (hQ : Q.PosDef) : (blkOf Q).PosDef := hQ.submatrix (splitE n).injective

theorem posDef_upperLeftBlock {Q : Msq (n + 1)} (hQ : Q.PosDef) : (blkOf Q).toBlocks₁₁.PosDef :=
  (blk_posDef hQ).submatrix Sum.inl_injective

theorem posDef_chartBlock {Q : Msq (n + 1)} (hQ : Q.PosDef) : (chartA Q).PosDef := (posDef_upperLeftBlock hQ).inv

theorem det_ne {m : ℕ} {M : Msq m} (h : M.PosDef) : M.det ≠ 0 := h.det_pos.ne'

theorem inv_inv_of_posDef₂ {m : ℕ} {M : Msq m} (h : M.PosDef) : M⁻¹⁻¹ = M :=
  nonsing_inv_nonsing_inv M (isUnit_iff_ne_zero.2 (det_ne h))

theorem real_of_pos {z : ℂ} (h : 0 < z) : ((z.re : ℝ) : ℂ) = z ∧ 0 < z.re := by
  obtain ⟨h1, h2⟩ := Complex.pos_iff.1 h
  exact ⟨Complex.ext (by simp) (by simp [h2]), h1⟩

theorem mkQ_posDef {A : Msq n} (U : ColumnBlock n) (t : ℝ) (hA : A.PosDef) : (mkMat A U t).PosDef :=
  (posDef_blockMatrix U hA.inv (mul_pos (Complex.zero_lt_real.2 (Real.exp_pos t)) hA.det_pos)).submatrix
    (splitE n).symm.injective

theorem mkQ_det {A : Msq n} (U : ColumnBlock n) (t : ℝ) (hA : A.PosDef) : (mkMat A U t).det = (Real.exp t : ℂ) := by
  rw [mkMat, det_submatrix_equiv_self, det_blockMatrix₂, det_nonsing_inv, Ring.inverse_eq_inv']
  have := det_ne hA
  field_simp

theorem blk_mkQ (A : Msq n) (U : ColumnBlock n) (t : ℝ) : blkOf (mkMat A U t) = mkBlk A⁻¹ U ((Real.exp t : ℂ) * A.det) := by
  simp [blkOf, mkMat]

theorem chart_mkQ {A : Msq n} (U : ColumnBlock n) (t : ℝ) (hA : A.PosDef) :
    chartA (mkMat A U t) = A ∧ chartU (mkMat A U t) = U ∧ chartT (mkMat A U t) = t := by
  have h1 : chartA (mkMat A U t) = A := by
    rw [chartA, blk_mkQ, blockMatrix_eq_fromBlocks, toBlocks_fromBlocks₁₁, inv_inv_of_posDef₂ hA]
  refine ⟨h1, ?_, ?_⟩
  · rw [chartU, h1, blk_mkQ, blockMatrix_eq_fromBlocks, toBlocks_fromBlocks₁₂, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne hA)), Matrix.one_mul]
  · rw [chartT, mkQ_det U t hA, Complex.ofReal_re, Real.log_exp]

theorem mkQ_chart {Q : Msq (n + 1)} (hQ : Q.PosDef) : mkMat (chartA Q) (chartU Q) (chartT Q) = Q := by
  have hB := posDef_upperLeftBlock hQ
  have hu : IsUnit (blkOf Q).toBlocks₁₁.det := isUnit_iff_ne_zero.2 (det_ne hB)
  have hR := blk_eq (blk_posDef hQ).isHermitian (det_ne hB)
  set s := ((blkOf Q).toBlocks₂₂ - (blkOf Q).toBlocks₂₁ * (blkOf Q).toBlocks₁₁⁻¹ * (blkOf Q).toBlocks₁₂) 0 0 with hs
  have hdet : Q.det = (blkOf Q).toBlocks₁₁.det * s := by
    have := congrArg det hR
    rw [det_blockMatrix₂, blkOf, det_submatrix_equiv_self] at this
    exact this
  obtain ⟨hre, -⟩ := real_of_pos hQ.det_pos
  have hσ : (Real.exp (chartT Q) : ℂ) * (chartA Q).det = s := by
    rw [chartT, Real.exp_log (real_of_pos hQ.det_pos).2, hre, hdet, chartA, det_nonsing_inv, Ring.inverse_eq_inv']
    have := det_ne hB
    field_simp
  have hA : (chartA Q)⁻¹ = (blkOf Q).toBlocks₁₁ := inv_inv_of_posDef₂ hB
  rw [mkMat, hσ, hA, chartU, chartA, ← hR, blkOf]
  simp

theorem quad_last (Q : Msq (n + 1)) {x : Fin (n + 1) → ℂ} (hx : x (Fin.last n) = 0) :
    star x ⬝ᵥ (Q *ᵥ x) = star (fun i => x (splitE n (Sum.inl i))) ⬝ᵥ
      ((blkOf Q).toBlocks₁₁ *ᵥ fun i => x (splitE n (Sum.inl i))) := by
  have hv : x ∘ splitE n = Sum.elim (fun i => x (splitE n (Sum.inl i))) 0 := by
    funext i
    rcases i with i | i
    · rfl
    · show x (splitE n (Sum.inr i)) = 0
      rw [splitE_inr, hx]
  have e1 : star x ⬝ᵥ (Q *ᵥ x) = star (x ∘ splitE n) ⬝ᵥ (blkOf Q *ᵥ (x ∘ splitE n)) := by
    simp only [dotProduct, mulVec, blkOf, submatrix_apply, Function.comp_apply, Pi.star_apply]
    rw [← Equiv.sum_comp (splitE n)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp (splitE n)]
  rw [e1, hv]
  simp [dotProduct, mulVec, Fintype.sum_sum_type, toBlocks₁₁]

theorem cont_inv {Y : Type} [TopologicalSpace Y] {m : ℕ} {f : Y → Msq m} (hf : Continuous f)
    (h : ∀ y, (f y).det ≠ 0) : Continuous fun y => (f y)⁻¹ := by
  simp only [inv_def, Ring.inverse_eq_inv']
  exact (hf.matrix_det.inv₀ h).smul hf.matrix_adjugate

theorem cont_chart {Y : Type} [TopologicalSpace Y] {f : Y → Msq (n + 1)} (hf : Continuous f)
    (h : ∀ y, (f y).PosDef) : Continuous fun y => (chartA (f y), chartU (f y), chartT (f y)) := by
  have hb : Continuous fun y => blkOf (f y) := hf.matrix_submatrix _ _
  have h1 : Continuous fun y => (blkOf (f y)).toBlocks₁₁ :=
    continuous_matrix fun i j => hb.matrix_elem (.inl i) (.inl j)
  have h2 : Continuous fun y => (blkOf (f y)).toBlocks₁₂ :=
    continuous_matrix fun i j => hb.matrix_elem (.inl i) (.inr j)
  have hA : Continuous fun y => chartA (f y) := cont_inv h1 fun y => det_ne (posDef_upperLeftBlock (h y))
  have hT : Continuous fun y => chartT (f y) :=
    (Complex.continuous_re.comp hf.matrix_det).log fun y => (real_of_pos (h y).det_pos).2.ne'
  exact hA.prodMk ((hA.matrix_mul h2).prodMk hT)

theorem cont_mkQ {Y : Type} [TopologicalSpace Y] {f : Y → Msq n} {g : Y → ColumnBlock n} {k : Y → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) (h : ∀ y, (f y).det ≠ 0) :
    Continuous fun y => mkMat (f y) (g y) (k y) := by
  have hs : Continuous fun y => (Real.exp (k y) : ℂ) * (f y).det :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hk)).mul hf.matrix_det
  refine Continuous.matrix_submatrix ?_ _ _
  refine Continuous.matrix_mul (Continuous.matrix_mul ?_ ?_) ?_
  · exact Continuous.matrix_fromBlocks continuous_const continuous_const hg.matrix_conjTranspose continuous_const
  · exact Continuous.matrix_fromBlocks (cont_inv hf h) continuous_const continuous_const (hs.smul continuous_const)
  · exact Continuous.matrix_fromBlocks continuous_const hg continuous_const continuous_const

end ArtinGaloisProofs.t6_conv
