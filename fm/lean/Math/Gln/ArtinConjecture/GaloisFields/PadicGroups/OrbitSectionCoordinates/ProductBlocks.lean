import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.Stabiliser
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

def ProductLowerLeftBlock (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Matrix (Fin (n - r)) (Fin r) Q.x.K :=
  b21 h (Q.nRow n r j (-(Q.δv • Q.zc r L q.1)))
def Qb (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Matrix (Fin (n - r)) (Fin r) Q.x.K :=
  b21 h (Q.uJ n r (j - 1) q.2.1 q.2.2.1 q.2.2.2.1 fun _ => 0)
def ProductLowerRightBlock (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Matrix (Fin (n - r)) (Fin (n - r)) Q.x.K :=
  b22 h (Q.uJ n r (j - 1) q.2.1 q.2.2.1 q.2.2.2.1 fun _ => 0)
def ProductUpperRightBlock (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Matrix (Fin r) (Fin (n - r)) Q.x.K :=
  b12 h (Q.nZ n r (j - 1) q.2.2.2.2)
def Rb (x : Fin r → Q.x.K) : Matrix (Fin (n - r)) (Fin r) Q.x.K := b21 h (Q.nRow n r j x)

variable {Q h j L}
variable (hrj : r < j) (hjn : j < n) (hL : j + r = n + L) (h2r : 2 * r < n)
include hrj

theorem Zb_eq_zero_of_lt (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (i : Fin r) (b : Fin (n - r)) (hb : b.val + r < j) :
    ProductUpperRightBlock Q h j L q i b = 0 := by
  simp only [ProductUpperRightBlock, upperRightBlock_upperRightUnipotent_apply]; rw [dif_neg (by omega)]

theorem rowBlock_apply_eq_zero_of_ne (x : Fin r → Q.x.K) (a : Fin (n - r)) (c : Fin r) (ha : a.val + r + 1 ≠ j) : Rb Q h j x a c = 0 := by
  simp only [Rb, lowerLeftBlock_rowUnipotent_apply, if_neg ha]

theorem upperRightBlock_mul_lowerBlock_eq_zero (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (x : Fin r → Q.x.K) : ProductUpperRightBlock Q h j L q * Rb Q h j x = 0 := by
  refine Matrix.ext fun i c => ?_
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t.val + r < j
  · rw [Zb_eq_zero_of_lt hrj q i t ht, zero_mul]
  · rw [rowBlock_apply_eq_zero_of_ne hrj x t c (by omega), mul_zero]

theorem Pb_eq_zero_of_ne (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a : Fin (n - r)) (c : Fin r) (ha : a.val + r + 1 ≠ j) :
    ProductLowerLeftBlock Q h j L q a c = 0 := by
  simp only [ProductLowerLeftBlock, lowerLeftBlock_rowUnipotent_apply, if_neg ha]

theorem Qb_eq_zero_of_le (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a : Fin (n - r)) (c : Fin r) (ha : j - 1 - r ≤ a.val) :
    Qb Q h j L q a c = 0 := by
  simp only [Qb, uJ_lower_left_block_apply]; rw [dif_neg (by omega)]

theorem Yb_eq_zero_below_diagonal (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a b : Fin (n - r)) (hab : b < a) : ProductLowerRightBlock Q h j L q a b = 0 := by
  simp only [ProductLowerRightBlock, lowerRightBlock_section_apply]
  rw [if_neg (fun e => by rw [e] at hab; exact lt_irrefl _ hab), dif_neg (not_lt.2 hab.le)]

theorem productLowerRightBlock_diag (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a : Fin (n - r)) : ProductLowerRightBlock Q h j L q a a = 1 := by
  simp only [ProductLowerRightBlock, lowerRightBlock_section_apply, ↓reduceIte]

theorem re_Yb_eq_zero (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a b : Fin (n - r)) (hab : a < b) (ha : a.val + 1 + r < j) :
    re Q (ProductLowerRightBlock Q h j L q a b) = 0 := by
  simp only [ProductLowerRightBlock, lowerRightBlock_section_apply]
  rw [if_neg (ne_of_lt hab), dif_pos hab, dif_neg (by omega), ArtinGaloisProofs.QuadraticExtensionCoordinates.re_delta_mul_embedding]

end ArtinGaloisProofs.ThetaBlockAlgebra
