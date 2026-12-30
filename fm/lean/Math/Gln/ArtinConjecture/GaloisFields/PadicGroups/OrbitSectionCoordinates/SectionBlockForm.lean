import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.SuperdiagonalSum
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ThetaBlockAlgebra
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.QuadraticExtensionCoordinates (re im)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} {Q : QL G}
variable {n r : ℕ} {h : r ≤ n} {j L : ℕ}

theorem bl_apply_eq_dite {K : Type} [CommRing K] (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) (Fin (n - r)) K)
    (C : Matrix (Fin (n - r)) (Fin r) K) (D : Matrix (Fin (n - r)) (Fin (n - r)) K) (i c : Fin n) (hic : i.val + 1 = c.val) :
    bl h A B C D i c = if hc : c.val < r then A ⟨i.val, by omega⟩ ⟨c.val, hc⟩ else if hi : i.val < r then
      B ⟨i.val, hi⟩ ⟨c.val - r, by omega⟩ else D ⟨i.val - r, by omega⟩ ⟨c.val - r, by omega⟩ := by
  split_ifs with hc hi
  · exact bl_apply_upper_left h _ _ _ _ i c (by omega) hc
  · exact bl_apply_upper_right h _ _ _ _ i c hi (by omega)
  · exact bl_apply_lower_right h _ _ _ _ i c (by omega) (by omega)

variable (hrj : r < j)
include hrj

theorem product_eq_blockMatrix (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Q.uP n r (j - 1) q.2 =
    bl h 1 (ProductUpperRightBlock Q h j L q) (Qb Q h j L q) (Qb Q h j L q * ProductUpperRightBlock Q h j L q + ProductLowerRightBlock Q h j L q) := by
  unfold QL.uP QL.stabiliserQuotientSection
  rw [eq_blockMatrix_of_blocks h (Q.uJ n r (j - 1) q.2.1 q.2.2.1 q.2.2.2.1 fun _ => 0) (uJ_upper_left_block_eq_one Q h _ _ _ _) (uJ_upper_right_block_eq_zero Q h _ _ _ _) rfl rfl,
    eq_blockMatrix_of_blocks h (Q.nZ n r (j - 1) q.2.2.2.2) (upperLeftBlock_upperRightUnipotent Q h _ (by omega) _) rfl (lowerLeftBlock_upperRightUnipotent Q h _ _) (lowerRightBlock_upperRightUnipotent Q h _ _), blockMatrix_mul₇]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rfl

theorem newSection_eq_blockMatrix (hjn : j < n) (hL : j + r = n + L) (h2r : 2 * r < n) (x : Fin r → Q.x.K)
    (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Q.uP n r j (pJ Q h j L hrj hjn x q) =
    bl h 1 (b12 h (Q.nZ n r j (pJ Q h j L hrj hjn x q).2.2.2)) (Q.δv • NewSectionLowerLeft Q h j L x q)
      ((Q.δv • NewSectionLowerLeft Q h j L x q) * b12 h (Q.nZ n r j (pJ Q h j L hrj hjn x q).2.2.2) + NewSectionLowerRight Q h j L x q) := by
  set p := pJ Q h j L hrj hjn x q
  have hX : b21 h (Q.uJ n r j p.1 p.2.1 p.2.2.1 fun _ => 0) = Q.δv • NewSectionLowerLeft Q h j L x q := by
    refine Matrix.ext fun a c => ?_
    rw [uJ_lower_left_block_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with ha
    · simp only [p, pJ]; rw [map_re_newSectionLowerLeft hrj]
    · rw [Xp_eq_zero_of_le hrj x q a c (by omega), mul_zero]
  have hY : b22 h (Q.uJ n r j p.1 p.2.1 p.2.2.1 fun _ => 0) = NewSectionLowerRight Q h j L x q := by
    refine Matrix.ext fun a b => ?_
    rw [lowerRightBlock_section_apply]
    split_ifs with e1 e2 e3
    · subst e1; rw [Yp_diag_eq_one hrj]
    · rfl
    · simp only [p, pJ]
      rw [delta_mul_im_Yp_eq_Yp hrj x q a b e2 (by rw [Fin.lt_def] at e2; omega)]
    · rw [Yp_eq_zero_below_diagonal hrj x q a b (lt_of_le_of_ne (not_lt.1 e2) (Ne.symm e1))]
  unfold QL.uP QL.stabiliserQuotientSection
  conv_lhs => rw [eq_blockMatrix_of_blocks h (Q.uJ n r j p.1 p.2.1 p.2.2.1 fun _ => 0) (uJ_upper_left_block_eq_one Q h _ _ _ _) (uJ_upper_right_block_eq_zero Q h _ _ _ _) rfl rfl,
    eq_blockMatrix_of_blocks h (Q.nZ n r j p.2.2.2) (upperLeftBlock_upperRightUnipotent Q h _ (by omega) _) rfl (lowerLeftBlock_upperRightUnipotent Q h _ _) (lowerRightBlock_upperRightUnipotent Q h _ _)]
  rw [blockMatrix_mul₇, hX, hY]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

end ArtinGaloisProofs.ThetaBlockAlgebra
