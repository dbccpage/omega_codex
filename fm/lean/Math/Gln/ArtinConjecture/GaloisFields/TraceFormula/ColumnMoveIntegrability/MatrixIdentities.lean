import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMoveIntegrability.MovedBlock
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMoveIntegrability
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

section
variable {n r j : ℕ} (h2r : 2 * r < n) (hr0 : 0 < r) (hrj : r < j) (hjn : j < n) (hnj : n < j + r)
include h2r hr0 hrj hjn hnj

theorem m3 (c : Fin (j - 1 + r - n + 1) → Q.x.K) (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    upperUnipotentColumn n r j (-(cHat Q r c)) * (Q.splitBlockSectionMatrix n r j 0 0 yk (fun _ => 0) * Q.nZS n r (j - 1) z) =
      Q.splitBlockSectionMatrix n r j 0 0 yk (fun _ => 0) * Q.nZS n r (j - 1) (fun p => z p - cHat Q r c p.1 * sectionUnipotentRowEntry Q yk p.2) := by
  rw [u_eq, upperRightUnipotent_eq_one_add Q hrj.le, upperRightUnipotent_eq_one_add Q hrj.le, nCol_eq1 Q hrj.le, Lx_zero_eq_zero, add_zero, I2a Q h2r hr0 hrj hjn hnj c 0 yk z]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
    lowerLeft_mul_lowerLeft Q h2r hr0 hrj hjn hnj, lowerLeft_mul_lowerLeft_mul Q h2r hr0 hrj hjn hnj,
    lowerLeft_mul_upperTri Q h2r hr0 hrj hjn hnj, lowerLeft_mul_upperTri_mul Q h2r hr0 hrj hjn hnj,
    YuZ Q h2r hr0 hrj hjn hnj, strictUpper_mul_upperRight_mul_eq_zero Q h2r hr0 hrj hjn hnj,
    upperTri_mul_column Q h2r hr0 hrj hjn hnj, upperTri_mul_column_mul Q h2r hr0 hrj hjn hnj,
    upperTri_mul_cornerBlock Q h2r hr0 hrj hjn hnj, upperTri_mul_cornerBlock_mul Q h2r hr0 hrj hjn hnj,
    ZLx Q h2r hr0 hrj hjn hnj, upperRight_mul_lowerLeft_mul_eq_zero Q h2r hr0 hrj hjn hnj,
    upperRightBlock_mul_upperRightBlock Q h2r hr0 hrj hjn hnj, ZZ' Q h2r hr0 hrj hjn hnj,
    upperRight_mul_column Q h2r hr0 hrj hjn hnj, upperRight_mul_column_mul Q h2r hr0 hrj hjn hnj,
    ZNb Q h2r hr0 hrj hjn hnj, upperRight_mul_nilpotent_mul_eq_zero Q h2r hr0 hrj hjn hnj,
    column_mul_lowerLeft Q h2r hr0 hrj hjn hnj, column_mul_lowerLeft_mul Q h2r hr0 hrj hjn hnj,
    column_mul_upperRight Q h2r hr0 hrj hjn hnj, column_mul_upperRight_mul Q h2r hr0 hrj hjn hnj,
    column_mul_column Q h2r hr0 hrj hjn hnj, column_mul_column_mul Q h2r hr0 hrj hjn hnj,
    column_mul_cornerBlock Q h2r hr0 hrj hjn hnj, column_mul_cornerBlock_mul Q h2r hr0 hrj hjn hnj,
    cornerBlock_mul_lowerLeft Q h2r hr0 hrj hjn hnj, cornerBlock_mul_lowerLeft_mul Q h2r hr0 hrj hjn hnj,
    cornerBlock_mul_upperTri Q h2r hr0 hrj hjn hnj, cornerBlock_mul_upperTri_mul Q h2r hr0 hrj hjn hnj,
    cornerBlock_mul_cornerBlock Q h2r hr0 hrj hjn hnj, cornerBlock_mul_cornerBlock_mul Q h2r hr0 hrj hjn hnj,
    add_zero, zero_add]
  abel

theorem m2 (c : Fin (j - 1 + r - n + 1) → Q.x.K) (q : MixedParameterSpace Q n r j) :
    Q.splitBlockSectionMatrix n r j (Tm Q c q).1 (Tm Q c q).2.1 q.2.2.1.1 (fun _ => 0) * Q.nZS n r (j - 1) (Tm Q c q).2.2.1.2 *
      upperLeftBlockEmbed n (cMat Q r c) = upperLeftBlockEmbed n (cMat Q r c) * upperUnipotentColumn n r j (-(cHat Q r c)) *
      (Q.splitBlockSectionMatrix n r j q.1 q.2.1 q.2.2.1.1 (fun _ => 0) * Q.nZS n r (j - 1) q.2.2.1.2) := by
  have hz : (Tm Q c q).2.2.1.2 = fun p => ∑ s : Fin r, cMat Q r c p.1 s *
      (q.2.2.1.2 (s, p.2) - cHat Q r c s * sectionUnipotentRowEntry Q q.2.2.1.1 p.2) := rfl
  have hz' := I2b Q h2r hr0 hrj hjn hnj c (fun p' => q.2.2.1.2 p' - cHat Q r c p'.1 * sectionUnipotentRowEntry Q q.2.2.1.1 p'.2)
  rw [u_eq, u_eq, upperRightUnipotent_eq_one_add Q hrj.le, upperRightUnipotent_eq_one_add Q hrj.le, nCol_eq1 Q hrj.le, upperLeftBlockEmbed_eq_one_add_nilpotent, hz, hz',
    I2a Q h2r hr0 hrj hjn hnj c q.2.1, I1 Q h2r hr0 hrj hjn hnj, I3 Q h2r hr0 hrj hjn hnj]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc,
    lowerLeft_mul_lowerLeft Q h2r hr0 hrj hjn hnj, lowerLeft_mul_lowerLeft_mul Q h2r hr0 hrj hjn hnj,
    lowerLeft_mul_upperTri Q h2r hr0 hrj hjn hnj, lowerLeft_mul_upperTri_mul Q h2r hr0 hrj hjn hnj,
    YuZ Q h2r hr0 hrj hjn hnj, strictUpper_mul_upperRight_mul_eq_zero Q h2r hr0 hrj hjn hnj,
    upperTri_mul_column Q h2r hr0 hrj hjn hnj, upperTri_mul_column_mul Q h2r hr0 hrj hjn hnj,
    upperTri_mul_cornerBlock Q h2r hr0 hrj hjn hnj, upperTri_mul_cornerBlock_mul Q h2r hr0 hrj hjn hnj,
    ZLx Q h2r hr0 hrj hjn hnj, upperRight_mul_lowerLeft_mul_eq_zero Q h2r hr0 hrj hjn hnj,
    upperRightBlock_mul_upperRightBlock Q h2r hr0 hrj hjn hnj, ZZ' Q h2r hr0 hrj hjn hnj,
    upperRight_mul_column Q h2r hr0 hrj hjn hnj, upperRight_mul_column_mul Q h2r hr0 hrj hjn hnj,
    ZNb Q h2r hr0 hrj hjn hnj, upperRight_mul_nilpotent_mul_eq_zero Q h2r hr0 hrj hjn hnj,
    column_mul_lowerLeft Q h2r hr0 hrj hjn hnj, column_mul_lowerLeft_mul Q h2r hr0 hrj hjn hnj,
    column_mul_upperRight Q h2r hr0 hrj hjn hnj, column_mul_upperRight_mul Q h2r hr0 hrj hjn hnj,
    column_mul_column Q h2r hr0 hrj hjn hnj, column_mul_column_mul Q h2r hr0 hrj hjn hnj,
    column_mul_cornerBlock Q h2r hr0 hrj hjn hnj, column_mul_cornerBlock_mul Q h2r hr0 hrj hjn hnj,
    cornerBlock_mul_lowerLeft Q h2r hr0 hrj hjn hnj, cornerBlock_mul_lowerLeft_mul Q h2r hr0 hrj hjn hnj,
    cornerBlock_mul_upperTri Q h2r hr0 hrj hjn hnj, cornerBlock_mul_upperTri_mul Q h2r hr0 hrj hjn hnj,
    cornerBlock_mul_cornerBlock Q h2r hr0 hrj hjn hnj, cornerBlock_mul_cornerBlock_mul Q h2r hr0 hrj hjn hnj,
    NbN Q c, cornerBlock_mul_column_mul Q h2r hr0 hrj hjn hnj c, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sub_zero]
  abel
end

end ArtinGaloisProofs.ColumnMoveIntegrability
