import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.ProductBlocks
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

def SchurComplementLowerLeftBlock (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Matrix (Fin (n - r)) (Fin r) Q.x.K :=
  ProductLowerLeftBlock Q h j L q + Qb Q h j L q + ProductLowerRightBlock Q h j L q * Rb Q h j x
def ProductCornerBlock (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Matrix (Fin (n - r)) (Fin (n - r)) Q.x.K :=
  (ProductLowerLeftBlock Q h j L q + Qb Q h j L q) * ProductUpperRightBlock Q h j L q + ProductLowerRightBlock Q h j L q
def SchurComplementBlock (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Matrix (Fin (n - r)) (Fin (n - r)) Q.x.K :=
  ProductCornerBlock Q h j L q - SchurComplementLowerLeftBlock Q h j L x q * ProductUpperRightBlock Q h j L q

variable {Q h j L}

theorem Yt_eq_Yb_sub_Yb_mul (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) :
    SchurComplementBlock Q h j L x q = ProductLowerRightBlock Q h j L q - ProductLowerRightBlock Q h j L q * (Rb Q h j x * ProductUpperRightBlock Q h j L q) := by
  simp only [SchurComplementBlock, ProductCornerBlock, SchurComplementLowerLeftBlock, Matrix.add_mul, Matrix.mul_assoc]; abel

variable (hrj : r < j)
include hrj

theorem productLowerRight_mul_mul_productUpperRight_eq_zero (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a b : Fin (n - r))
    (hab : b.val + r < j ∨ j ≤ a.val + r) : (ProductLowerRightBlock Q h j L q * (Rb Q h j x * ProductUpperRightBlock Q h j L q)) a b = 0 := by
  simp only [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t.val + r + 1 = j
  · rcases hab with hb | ha
    · rw [Finset.sum_eq_zero (fun i _ => by rw [Zb_eq_zero_of_lt hrj q i b hb, mul_zero]), mul_zero]
    · rw [Yb_eq_zero_below_diagonal hrj q a t (by rw [Fin.lt_def]; omega), zero_mul]
  · rw [Finset.sum_eq_zero (fun i _ => by rw [rowBlock_apply_eq_zero_of_ne hrj x t i ht, zero_mul]), mul_zero]

theorem Wm_eq_zero_of_le (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a : Fin (n - r)) (c : Fin r)
    (ha : j ≤ a.val + r) : SchurComplementLowerLeftBlock Q h j L x q a c = 0 := by
  simp only [SchurComplementLowerLeftBlock, Matrix.add_apply, Matrix.mul_apply]
  rw [Pb_eq_zero_of_ne hrj q a c (by omega), Qb_eq_zero_of_le hrj q a c (by omega), zero_add, zero_add]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t.val + r + 1 = j
  · rw [Yb_eq_zero_below_diagonal hrj q a t (by rw [Fin.lt_def]; omega), zero_mul]
  · rw [rowBlock_apply_eq_zero_of_ne hrj x t c ht, mul_zero]

theorem Yt_eq_zero_below_diagonal (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a b : Fin (n - r)) (hab : b < a) :
    SchurComplementBlock Q h j L x q a b = 0 := by
  rw [Yt_eq_Yb_sub_Yb_mul, Matrix.sub_apply, Yb_eq_zero_below_diagonal hrj q a b hab, zero_sub, neg_eq_zero]
  by_cases hb : b.val + r < j
  · exact productLowerRight_mul_mul_productUpperRight_eq_zero hrj x q a b (Or.inl hb)
  · exact productLowerRight_mul_mul_productUpperRight_eq_zero hrj x q a b (Or.inr (by rw [Fin.lt_def] at hab; omega))

theorem Yt_apply_eq_Yb_of_lt (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a b : Fin (n - r)) (hb : b.val + r < j) :
    SchurComplementBlock Q h j L x q a b = ProductLowerRightBlock Q h j L q a b := by
  rw [Yt_eq_Yb_sub_Yb_mul, Matrix.sub_apply, productLowerRight_mul_mul_productUpperRight_eq_zero hrj x q a b (Or.inl hb), sub_zero]

theorem Yt_diag_eq_one (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a : Fin (n - r)) :
    SchurComplementBlock Q h j L x q a a = 1 := by
  by_cases ha : a.val + r < j
  · rw [Yt_apply_eq_Yb_of_lt hrj x q a a ha, productLowerRightBlock_diag hrj]
  · rw [Yt_eq_Yb_sub_Yb_mul, Matrix.sub_apply, productLowerRight_mul_mul_productUpperRight_eq_zero hrj x q a a (Or.inr (by omega)), sub_zero, productLowerRightBlock_diag hrj]

end ArtinGaloisProofs.ThetaBlockAlgebra
