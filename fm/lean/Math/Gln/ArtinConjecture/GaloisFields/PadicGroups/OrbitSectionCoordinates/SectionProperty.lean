import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.PointIdentity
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
variable (hrj : r < j)
include hrj

theorem Hm_eq_zero_of_col_lt (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a t : Fin (n - r)) (ht : t.val + r < j) :
    StabiliserNilpotentPartMap Q h j L x q a t = 0 := by
  simp only [StabiliserNilpotentPartMap, Matrix.map_apply, Hf_col hrj x q a t ht, map_zero]
theorem Hm_eq_zero_of_le_row (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a t : Fin (n - r)) (ha : j ≤ a.val + r) :
    StabiliserNilpotentPartMap Q h j L x q a t = 0 := by
  simp only [StabiliserNilpotentPartMap, Matrix.map_apply, Hf_row hrj x q a t ha, map_zero]

theorem Yp_apply_eq_Yt_sub_sum (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a b : Fin (n - r)) :
    NewSectionLowerRight Q h j L x q a b = SchurComplementBlock Q h j L x q a b - ∑ t, StabiliserNilpotentPartMap Q h j L x q a t * SchurComplementBlock Q h j L x q t b := by
  rw [NewSectionLowerRight, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]

theorem Yp_eq_zero_below_diagonal (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a b : Fin (n - r)) (hab : b < a) :
    NewSectionLowerRight Q h j L x q a b = 0 := by
  rw [Yp_apply_eq_Yt_sub_sum hrj, Yt_eq_zero_below_diagonal hrj x q a b hab, zero_sub, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t.val + r < j
  · rw [Hm_eq_zero_of_col_lt hrj x q a t ht, zero_mul]
  · by_cases ha : j ≤ a.val + r
    · rw [Hm_eq_zero_of_le_row hrj x q a t ha, zero_mul]
    · rw [Yt_eq_zero_below_diagonal hrj x q t b (by rw [Fin.lt_def] at hab ⊢; omega), mul_zero]

theorem Yp_diag_eq_one (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a : Fin (n - r)) :
    NewSectionLowerRight Q h j L x q a a = 1 := by
  rw [Yp_apply_eq_Yt_sub_sum hrj, Yt_diag_eq_one hrj x q a, sub_eq_self]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t.val + r < j
  · rw [Hm_eq_zero_of_col_lt hrj x q a t ht, zero_mul]
  · by_cases ha : j ≤ a.val + r
    · rw [Hm_eq_zero_of_le_row hrj x q a t ha, zero_mul]
    · rw [Yt_eq_zero_below_diagonal hrj x q t a (by rw [Fin.lt_def]; omega), mul_zero]

theorem re_Yp_eq_zero (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a b : Fin (n - r)) (hab : a < b)
    (ha : a.val + r < j) : re Q (NewSectionLowerRight Q h j L x q a b) = 0 := by
  have e : re Q (NewSectionLowerRight Q h j L x q a b) = (Tm Q h j L x q - StabiliserNilpotentPart Q h j L x q * Tm Q h j L x q) a b := by
    rw [Yp_apply_eq_Yt_sub_sum hrj, ArtinGaloisProofs.QuadraticExtensionCoordinates.re_sub, ArtinGaloisProofs.QuadraticExtensionCoordinates.re_sum]
    simp only [StabiliserNilpotentPartMap, Matrix.map_apply, ArtinGaloisProofs.QuadraticExtensionCoordinates.re_embedding_mul, Matrix.sub_apply, Matrix.mul_apply, Tm]
  rw [e, Hf_T hrj x q, Matrix.sub_apply]
  simp only [Phi, Plo, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [if_pos ha, one_mul]
  by_cases hb : b.val + r < j
  · rw [if_pos hb, mul_zero, sub_zero]
    simp only [Tm, Matrix.map_apply]
    rw [Yt_apply_eq_Yb_of_lt hrj x q a b hb]
    exact re_Yb_eq_zero hrj q a b hab (by rw [Fin.lt_def] at hab; omega)
  · rw [if_neg hb, mul_one, sub_self]

end ArtinGaloisProofs.ThetaBlockAlgebra
