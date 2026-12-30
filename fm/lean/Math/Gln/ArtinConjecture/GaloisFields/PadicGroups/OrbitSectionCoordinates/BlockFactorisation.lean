import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.SectionProperty
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ThetaBlockAlgebra
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.QuadraticExtensionCoordinates (re im)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r : ℕ} (h : r ≤ n) (j L : ℕ)

def pJ (hrj : r < j) (hjn : j < n) (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Q.SectionCoordinates n r j :=
  (fun ac => re Q (NewSectionLowerLeft Q h j L x q ⟨ac.1.val, by have := ac.1.isLt; omega⟩ ac.2),
   fun t => im Q (NewSectionLowerRight Q h j L x q t.1.1 t.1.2), fun t => NewSectionLowerRight Q h j L x q t.1.1 t.1.2,
   fun ic => ProductUpperRightBlock Q h j L q ic.1 ⟨ic.2.val + j + 1 - r, by have := ic.2.isLt; omega⟩)
def pz (hrj : r < j) (hjn : j < n) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Fin r → Q.x.K :=
  fun i => ProductUpperRightBlock Q h j L q i ⟨j - r, by omega⟩

variable {Q h j L}
variable (hrj : r < j)
include hrj

theorem Xp_eq_zero_of_le (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a : Fin (n - r)) (c : Fin r)
    (ha : j ≤ a.val + r) : NewSectionLowerLeft Q h j L x q a c = 0 := by
  simp only [NewSectionLowerLeft, ImW, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Wm_eq_zero_of_le hrj x q a c ha,
    ArtinGaloisProofs.QuadraticExtensionCoordinates.im_zero, map_zero, zero_add]
  exact Finset.sum_eq_zero fun t _ => by rw [Hm_eq_zero_of_le_row hrj x q a t ha, zero_mul]

theorem im_Xp_eq_zero (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a : Fin (n - r)) (c : Fin r) :
    im Q (NewSectionLowerLeft Q h j L x q a c) = 0 := by
  simp only [NewSectionLowerLeft, ImW, StabiliserNilpotentPartMap, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, ArtinGaloisProofs.QuadraticExtensionCoordinates.im_add,
    ArtinGaloisProofs.QuadraticExtensionCoordinates.im_e, ArtinGaloisProofs.QuadraticExtensionCoordinates.im_sum, ArtinGaloisProofs.QuadraticExtensionCoordinates.im_embedding_mul, zero_add]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [BasePointLowerLeftBlock, of_apply]; split_ifs <;> simp [ArtinGaloisProofs.QuadraticExtensionCoordinates.im_one, ArtinGaloisProofs.QuadraticExtensionCoordinates.im_zero]

theorem map_re_newSectionLowerLeft (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a : Fin (n - r)) (c : Fin r) :
    Q.e.f (re Q (NewSectionLowerLeft Q h j L x q a c)) = NewSectionLowerLeft Q h j L x q a c := by
  have := ArtinGaloisProofs.QuadraticExtensionCoordinates.re_im Q (NewSectionLowerLeft Q h j L x q a c)
  rw [im_Xp_eq_zero hrj, map_zero, mul_zero, add_zero] at this; exact this

theorem delta_mul_im_Yp_eq_Yp (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a b : Fin (n - r)) (hab : a < b)
    (ha : a.val + r < j) : Q.δv * Q.e.f (im Q (NewSectionLowerRight Q h j L x q a b)) = NewSectionLowerRight Q h j L x q a b := by
  have := ArtinGaloisProofs.QuadraticExtensionCoordinates.re_im Q (NewSectionLowerRight Q h j L x q a b)
  rw [re_Yp_eq_zero hrj x q a b hab ha, map_zero, zero_add] at this; exact this

theorem ident (hjn : j < n) (hL : j + r = n + L) (h2r : 2 * r < n) (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) :
    Q.uP n r j (pJ Q h j L hrj hjn x q) * Q.nCol n r j (pz Q h j L hrj hjn q) =
      bl h 1 0 (Q.δv • NewSectionLowerLeft Q h j L x q) (NewSectionLowerRight Q h j L x q) * bl h 1 (ProductUpperRightBlock Q h j L q) 0 1 := by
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
  have hZ : b12 h (Q.nCol n r j (pz Q h j L hrj hjn q)) + b12 h (Q.nZ n r j p.2.2.2) = ProductUpperRightBlock Q h j L q := by
    refine Matrix.ext fun i b => ?_
    rw [Matrix.add_apply, upperRightBlock_upperRightUnipotent_apply, upperRightBlock_columnUnipotent_apply]
    by_cases hb1 : j + 1 ≤ b.val + r
    · rw [dif_pos hb1, if_neg (by omega), zero_add]
      simp only [p, pJ]; congr 1; ext; simp only; omega
    · rw [dif_neg hb1, add_zero]
      by_cases hb2 : b.val + r = j
      · rw [if_pos hb2]; simp only [pz]; congr 1; ext; simp only; omega
      · rw [if_neg hb2, Zb_eq_zero_of_lt hrj q i b (by omega)]
  unfold QL.uP QL.stabiliserQuotientSection
  rw [Matrix.mul_assoc]
  rw [eq_blockMatrix_of_blocks h (Q.uJ n r j p.1 p.2.1 p.2.2.1 fun _ => 0) (uJ_upper_left_block_eq_one Q h _ _ _ _) (uJ_upper_right_block_eq_zero Q h _ _ _ _) rfl rfl,
    eq_blockMatrix_of_blocks h (Q.nZ n r j p.2.2.2) (upperLeftBlock_upperRightUnipotent Q h _ (by omega) _) rfl (lowerLeftBlock_upperRightUnipotent Q h _ _) (lowerRightBlock_upperRightUnipotent Q h _ _),
    eq_blockMatrix_of_blocks h (Q.nCol n r j _) (upperLeftBlock_columnUnipotent Q h j hrj _) rfl (lowerLeftBlock_columnUnipotent Q h j _) (lowerRightBlock_columnUnipotent Q h j _), blockMatrix_mul₇ (h := h) 1]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [hX, hY, hZ]

end ArtinGaloisProofs.ThetaBlockAlgebra
