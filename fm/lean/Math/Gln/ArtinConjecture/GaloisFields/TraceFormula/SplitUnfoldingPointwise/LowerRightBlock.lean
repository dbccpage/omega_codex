import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfoldingPointwise.UnitriangularBlocks
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfoldingPointwise.TriangularInversion
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnfolding
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS

section alg
variable {K : Type} [Field K] {r m : ℕ}

theorem fromBlocks_mul_stackedColumnBlock (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) (Fin m) K) (D : Matrix (Fin m) (Fin m) K)
    (C₁ : Matrix (Fin r) (Fin r) K) (C₂ : Matrix (Fin m) (Fin r) K) :
    fromBlocks A B 0 D * stackedColumnBlock C₁ C₂ = stackedColumnBlock (A * C₁ + B * C₂) (D * C₂) := by
  ext p c; rcases p with i | i <;> simp [Matrix.mul_apply, stackedColumnBlock, Fintype.sum_sum_type]

theorem stackedColumnBlock_mul (C₁ : Matrix (Fin r) (Fin r) K) (C₂ : Matrix (Fin m) (Fin r) K) (Y : Matrix (Fin r) (Fin r) K) :
    stackedColumnBlock C₁ C₂ * Y = stackedColumnBlock (C₁ * Y) (C₂ * Y) := by
  ext p c; rcases p with i | i <;> simp [Matrix.mul_apply, stackedColumnBlock]

theorem stackedColumnBlock_add_zeroPaddedColumnBlock (X C₁ : Matrix (Fin r) (Fin r) K) (C₂ : Matrix (Fin m) (Fin r) K) :
    stackedColumnBlock C₁ C₂ + zeroPaddedColumnBlock X = stackedColumnBlock (C₁ + X) C₂ := by
  ext p c; rcases p with i | i <;> simp [stackedColumnBlock, zeroPaddedColumnBlock]

theorem blockTriangular_unitriangularMatrix_inv {r : ℕ} (b : QL.Tri r → K) : ((QL.uT0 b)⁻¹).BlockTriangular id := by
  haveI : Invertible (QL.uT0 b) := invertibleOfIsUnitDet _ (by rw [det_unitriangularMatrix₂]; exact isUnit_one)
  apply Matrix.blockTriangular_inv_of_blockTriangular
  intro i j hij
  simp only [QL.uT0, Matrix.of_apply]
  have h1 : i ≠ j := fun e => lt_irrefl _ (e ▸ hij)
  have h2 : ¬ i < j := fun e => lt_asymm e hij
  simp [h1, h2]

theorem unitriangularMatrix_inv_apply_self {r : ℕ} (b : QL.Tri r → K) (i : Fin r) : (QL.uT0 b)⁻¹ i i = 1 := by
  have e2 := congrFun (congrFun (Matrix.nonsing_inv_mul (QL.uT0 b) (by rw [det_unitriangularMatrix₂]; exact isUnit_one)) i) i
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at e2
  · simpa [QL.uT0] using e2
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hk | hk
    · rw [blockTriangular_unitriangularMatrix_inv b hk, zero_mul]
    · simp only [QL.uT0, Matrix.of_apply, hk.ne', if_false]
      rw [dif_neg (not_lt.2 hk.le), mul_zero]
  · simp

theorem unitriangularMatrix_triInv {x : LocalCorrespondence.LF} {r : ℕ} (b : QL.Tri r → x.K) : QL.uT0 (triInv r b) = (QL.uT0 b)⁻¹ := by
  refine Matrix.ext fun i j => ?_
  simp only [QL.uT0, Matrix.of_apply, triInv]
  split_ifs with h1 h2
  · subst h1; exact (unitriangularMatrix_inv_apply_self b i).symm
  · rfl
  · exact (blockTriangular_unitriangularMatrix_inv b (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1))).symm

theorem lowerRightBlockEmbed_mul_submatrix_fromBlocks {n r : ℕ} (h : 2 * r < n) (U : Matrix (Fin r) (Fin r) K) (TM : Matrix (Fin r) (Fin (n - 2 * r)) K)
    (Ym : Matrix (Fin (n - 2 * r)) (Fin (n - 2 * r)) K) (TL : Matrix (Fin r) (Fin r) K) (ML : Matrix (Fin (n - 2 * r)) (Fin r) K)
    (Yb : Matrix (Fin r) (Fin r) K) :
    lowerRightBlockEmbed n U * (fromBlocks (fromBlocks 1 TM 0 Ym) (stackedColumnBlock TL ML) 0 Yb).submatrix (e3 n r h.le) (e3 n r h.le) =
      (fromBlocks (fromBlocks 1 TM 0 Ym) (stackedColumnBlock TL ML) 0 (U * Yb)).submatrix (e3 n r h.le) (e3 n r h.le) := by
  rw [lowerRightBlockEmbed_eq_submatrix_fromBlocks h.le, submatrix_mul_equiv]
  congr 1
  simp [fromBlocks_multiply]

end alg

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

theorem W_rep {n r : ℕ} (h : 2 * r < n) (a X : Matrix (Fin r) (Fin r) Q.x.K) (ha : IsUnit a.det)
    (bA : QL.TA n r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K) (zz : Fin r × Fin (n - r - 1) → Q.x.K) (z : Fin r → Q.x.K) :
    upperRightBlockUnipotent n X * upperLeftBlockEmbed₂ n a⁻¹ * (Q.splitUnipotentSection n r bA bB zz * upperLeftBlockEmbed n a * Q.nUp n r r z) =
      (fromBlocks (fromBlocks 1 (firstColumnMatrix₃ z + a⁻¹ * MiddleColumnEntries h zz) 0 (MiddleUnitriangularBlock bA)) (stackedColumnBlock (a⁻¹ * LastColumnsBlock h zz + X * Ybr h bB) (Ymb h bB))
        0 (Ybr h bB)).submatrix (e3 n r h.le) (e3 n r h.le) := by
  rw [upperLeftBlockEmbed_eq_upperLeftBlockEmbed2, splitUnipotentSection_eq_submatrix_fromBlocks Q h, nUp_rep Q h, upperRightBlockUnipotent_eq_submatrix_fromBlocks h, upperLeftBlockEmbed2_eq_submatrix_fromBlocks h.le, upperLeftBlockEmbed2_eq_submatrix_fromBlocks h.le]
  simp only [submatrix_mul_equiv]
  congr 1
  have i1 : a⁻¹ * a = 1 := Matrix.nonsing_inv_mul a ha
  simp [fromBlocks_multiply, fromBlocks_mul_stackedColumnBlock, zeroPaddedColumnBlock_mul, Matrix.mul_assoc, i1, Matrix.mul_add]
  refine ⟨by rw [← Matrix.mul_assoc, i1, Matrix.one_mul], stackedColumnBlock_add_zeroPaddedColumnBlock _ _ _⟩

def lowerRightBlockCoords {n r : ℕ} (h : 2 * r < n) (bB : QL.UpperTriangularTailIndex n r → Q.x.K) : QL.Tri r → Q.x.K := fun q =>
  bB ⟨(⟨n - 2 * r + q.1.1.val, by omega⟩, ⟨n - 2 * r + q.1.2.val, by omega⟩),
    Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 q.2; omega), by (try simp only); omega⟩

theorem Ybr_eq {n r : ℕ} (h : 2 * r < n) (bB : QL.UpperTriangularTailIndex n r → Q.x.K) : Ybr h bB = QL.uT0 (lowerRightBlockCoords Q h bB) := by
  refine Matrix.ext fun c c' => ?_
  simp only [Ybr, QL.uT0, lowerRightBlockCoords, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; simp_all [Fin.lt_def]) | simp_all [Fin.lt_def]

end ArtinGaloisProofs.SplitUnfolding
