import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfoldingPointwise.LowerRightBlock
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnfolding
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

def middleCoordsOf {n r : ℕ} (bA : QL.TA n r → Q.x.K) : QL.InertMiddleCoordinates n r → Q.x.K := fun q =>
  bA ⟨(⟨q.1.1.val - r, by have := q.2.2.1; have := q.1.1.isLt; omega⟩, ⟨q.1.2.val - r, by have := q.2.2.2; omega⟩),
    Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 q.2.1; have := q.2.2.1; omega), by (try simp only); have := q.2.2.2; omega⟩

def outerCoordsOf {n r : ℕ} (h : 2 * r < n) (a X : Matrix (Fin r) (Fin r) Q.x.K) (z : Fin r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K)
    (zz : Fin r × Fin (n - r - 1) → Q.x.K) : QL.OffBlockIndex n r → Q.x.K := fun q =>
  if hi : q.1.1.val < r then
    (if hj : q.1.2.val < n - r then (firstColumnMatrix₃ z + a⁻¹ * MiddleColumnEntries h zz : Matrix (Fin r) (Fin (n - 2 * r)) Q.x.K) ⟨q.1.1.val, hi⟩ ⟨q.1.2.val - r, by have := q.2.2.1; omega⟩
     else (a⁻¹ * LastColumnsBlock h zz + X * Ybr h bB : Matrix (Fin r) (Fin r) Q.x.K) ⟨q.1.1.val, hi⟩ ⟨q.1.2.val - (n - r), by have := q.1.2.isLt; omega⟩)
  else Ymb h bB ⟨q.1.1.val - r, by have := q.2.2.2.1; omega⟩
    ⟨q.1.2.val - (n - r), by have := q.1.2.isLt; have := q.2.2.2.2; have := q.2.2.2.1; omega⟩

theorem YMm_middleCoordsOf {n r : ℕ} (bA : QL.TA n r → Q.x.K) : YMm (middleCoordsOf Q bA) = MiddleUnitriangularBlock bA := by
  refine Matrix.ext fun l l' => ?_
  simp only [YMm, MiddleUnitriangularBlock, middleCoordsOf, Matrix.of_apply]
  (try split_ifs) <;>
    first | rfl | omega | (exfalso; omega) | (simp_all [Fin.ext_iff]; done) | (simp_all [Fin.ext_iff]; omega) |
      (congr 1; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega) |
      (congr 2; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega) |
      (congr 1; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega) |
      (congr 2; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega) | skip

theorem blocks_outerCoordsOf {n r : ℕ} (h : 2 * r < n) (a X : Matrix (Fin r) (Fin r) Q.x.K) (z : Fin r → Q.x.K)
    (bB : QL.UpperTriangularTailIndex n r → Q.x.K) (zz : Fin r × Fin (n - r - 1) → Q.x.K) :
    TopMiddleBlock h (outerCoordsOf Q h a X z bB zz) = firstColumnMatrix₃ z + a⁻¹ * MiddleColumnEntries h zz ∧
      TopLastBlock h (outerCoordsOf Q h a X z bB zz) = a⁻¹ * LastColumnsBlock h zz + X * Ybr h bB ∧ MiddleLastBlock h (outerCoordsOf Q h a X z bB zz) = Ymb h bB := by
  refine ⟨Matrix.ext fun i l => ?_, Matrix.ext fun i c => ?_, Matrix.ext fun l c => ?_⟩
  · simp only [TopMiddleBlock, outerCoordsOf, Matrix.of_apply]
    rw [dif_pos (by exact i.isLt), dif_pos (by (try dsimp only); omega)]
    exact congr (congrArg _ (Fin.ext (by first | rfl | omega | (dsimp only; omega)))) (Fin.ext (by first | rfl | omega | (dsimp only; omega)))
  · simp only [TopLastBlock, outerCoordsOf, Matrix.of_apply]
    rw [dif_pos (by exact i.isLt), dif_neg (by (try dsimp only); omega)]
    exact congr (congrArg _ (Fin.ext (by first | rfl | omega | (dsimp only; omega)))) (Fin.ext (by first | rfl | omega | (dsimp only; omega)))
  · simp only [MiddleLastBlock, outerCoordsOf, Matrix.of_apply]
    rw [dif_neg (by (try dsimp only); omega)]
    exact congr (congrArg _ (Fin.ext (by first | rfl | omega | (dsimp only; omega)))) (Fin.ext (by first | rfl | omega | (dsimp only; omega)))

theorem Ybr_det {n r : ℕ} (h : 2 * r < n) (bB : QL.UpperTriangularTailIndex n r → Q.x.K) : IsUnit (Ybr h bB).det := by
  rw [Ybr_eq, det_unitriangularMatrix₂]; exact isUnit_one

theorem recon {n r : ℕ} (h : 2 * r < n) (a X : Matrix (Fin r) (Fin r) Q.x.K) (ha : IsUnit a.det) (z : Fin r → Q.x.K)
    (bA : QL.TA n r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K) (zz : Fin r × Fin (n - r - 1) → Q.x.K) :
    Q.splitLocalYElement n r (middleCoordsOf Q bA) (outerCoordsOf Q h a X z bB zz) =
      lowerRightBlockEmbed n (Ybr h bB)⁻¹ * (upperRightBlockUnipotent n X * upperLeftBlockEmbed₂ n a⁻¹ * (Q.splitUnipotentSection n r bA bB zz * upperLeftBlockEmbed n a * Q.nUp n r r z)) := by
  obtain ⟨e1, e2, e3'⟩ := blocks_outerCoordsOf Q h a X z bB zz
  rw [splitLocalYElement_eq_submatrix_fromBlocks Q h, W_rep Q h a X ha, lowerRightBlockEmbed_mul_submatrix_fromBlocks h, YMm_middleCoordsOf, e1, e2, e3', Matrix.nonsing_inv_mul _ (Ybr_det Q h bB)]

theorem splitUnipotentSection_det_eq_one {n r : ℕ} (bA : QL.TA n r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K) (zz : Fin r × Fin (n - r - 1) → Q.x.K) :
    (Q.splitUnipotentSection n r bA bB zz).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [QS.splitUnipotentSection]
  · intro i j hij
    have : j.val < i.val := hij
    simp only [QS.splitUnipotentSection, Matrix.of_apply]
    rw [if_neg (by intro e; subst e; exact lt_irrefl _ hij), dif_neg (by omega), dif_neg (by omega)]

theorem nUp_det {n r : ℕ} (z : Fin r → Q.x.K) : (Q.nUp n r r z).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [QS.nUp]
  · intro i j hij
    have : j.val < i.val := hij
    simp only [QS.nUp, Matrix.of_apply]
    rw [if_neg (by intro e; subst e; exact lt_irrefl _ hij), dif_neg (by omega)]

theorem middleCoordsOf_zero {n r : ℕ} : middleCoordsOf Q (0 : QL.TA n r → Q.x.K) = 0 := funext fun _ => rfl

theorem unitriangular_eq_unitriangularMatrix {n : ℕ} (b : QL.Tri n → Q.x.K) : Q.uT b = QL.uT0 b := rfl

theorem arg {n r : ℕ} (h : 2 * r < n) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (h₁ : IsUnit a₁.det) (h₂ : IsUnit a₂.det)
    (z₁ z₂ : Fin r → Q.x.K) (bA : QL.TA n r → Q.x.K) (bB₁ bB₂ : QL.UpperTriangularTailIndex n r → Q.x.K)
    (zz₁ zz₂ : Fin r × Fin (n - r - 1) → Q.x.K) :
    (upperLeftBlockEmbed n (Q.uT (triInv r (lowerRightBlockCoords Q h bB₂)) * ((-(2 * Q.dv)) • a₁)) *
        Q.splitLocalYElement n r (middleCoordsOf Q bA) (outerCoordsOf Q h a₁ ((-(2 * Q.dv)) • a₁)⁻¹ z₁ bB₁ zz₁))⁻¹ * blockSwapMatrix n r *
      (upperLeftBlockEmbed n (Q.uT (triInv r (lowerRightBlockCoords Q h bB₁)) * ((2 * Q.dv) • a₂)) *
        Q.splitLocalYElement n r 0 (outerCoordsOf Q h a₂ ((2 * Q.dv) • a₂)⁻¹ z₂ bB₂ zz₂)) =
      (Q.nUp n r r z₁)⁻¹ * ((Q.splitUnipotentSection n r bA bB₁ zz₁ * upperLeftBlockEmbed n a₁)⁻¹ * Q.sX n r (Q.eRS n r) *
        (Q.splitUnipotentSection n r 0 bB₂ zz₂ * upperLeftBlockEmbed n a₂)) * Q.nUp n r r z₂ := by
  rw [← middleCoordsOf_zero Q, recon Q h a₁ _ h₁, recon Q h a₂ _ h₂, unitriangular_eq_unitriangularMatrix, unitriangular_eq_unitriangularMatrix, unitriangularMatrix_triInv, unitriangularMatrix_triInv, ← Ybr_eq, ← Ybr_eq]
  have hP : IsUnit (Q.splitUnipotentSection n r bA bB₁ zz₁ * upperLeftBlockEmbed n a₁ * Q.nUp n r r z₁).det := by
    rw [det_mul, det_mul, splitUnipotentSection_det_eq_one, nUp_det, upperLeftBlockEmbed_eq_upperLeftBlockEmbed2, det_upperLeftBlockEmbed2 h.le]; simpa using h₁
  have hm := mat_id Q h a₁ a₂ _ _ h₁ h₂ (Matrix.isUnit_nonsing_inv_det _ (Ybr_det Q h bB₂))
    (Matrix.isUnit_nonsing_inv_det _ (Ybr_det Q h bB₁)) _ (Q.splitUnipotentSection n r 0 bB₂ zz₂ * upperLeftBlockEmbed n a₂ * Q.nUp n r r z₂) hP
  simp only [upperLeftBlockEmbed_eq_upperLeftBlockEmbed2] at hm ⊢
  rw [hm, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

end ArtinGaloisProofs.SplitUnfolding
