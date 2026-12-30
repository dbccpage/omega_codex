import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.SectionBlockForm
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ThetaBlockAlgebra
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.QuadraticExtensionCoordinates (re im)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r : ℕ} (h : r ≤ n) (j L : ℕ)

def Zn (hrj : r < j) (hjn : j < n) (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) :
    Matrix (Fin r) (Fin (n - r)) Q.x.K := b12 h (Q.nZ n r j (pJ Q h j L hrj hjn x q).2.2.2)

variable {Q h j L}
variable (hrj : r < j) (hjn : j < n)
include hrj hjn

theorem Zn_eq_zero_of_le (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (i : Fin r) (b : Fin (n - r))
    (hb : b.val + r ≤ j) : Zn Q h j L hrj hjn x q i b = 0 := by
  simp only [Zn]; rw [upperRightBlock_upperRightUnipotent_apply, dif_neg (by omega)]

theorem hDelta (hL : j + r = n + L) (h2r : 2 * r < n) (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) :
    Q.uP n r j (pJ Q h j L hrj hjn x q) = Q.uP n r (j - 1) q.2 +
      bl h 0 (Zn Q h j L hrj hjn x q - ProductUpperRightBlock Q h j L q) (Q.δv • NewSectionLowerLeft Q h j L x q - Qb Q h j L q)
        (Q.δv • NewSectionLowerLeft Q h j L x q * Zn Q h j L hrj hjn x q - Qb Q h j L q * ProductUpperRightBlock Q h j L q) +
      bl h 0 0 0 (-(ProductLowerRightBlock Q h j L q * (Rb Q h j x * ProductUpperRightBlock Q h j L q))) +
      bl h 0 0 0 (-(StabiliserNilpotentPartMap Q h j L x q * SchurComplementBlock Q h j L x q)) := by
  rw [product_eq_blockMatrix hrj, newSection_eq_blockMatrix hrj hjn hL h2r, blockMatrix_add₂, blockMatrix_add₂, blockMatrix_add₂]
  have hYp : NewSectionLowerRight Q h j L x q = SchurComplementBlock Q h j L x q - StabiliserNilpotentPartMap Q h j L x q * SchurComplementBlock Q h j L x q := by
    rw [NewSectionLowerRight, Matrix.sub_mul, Matrix.one_mul]
  simp only [Zn]
  have bc : ∀ {A A' : Matrix (Fin r) (Fin r) Q.x.K} {B B' : Matrix (Fin r) (Fin (n - r)) Q.x.K}
      {C C' : Matrix (Fin (n - r)) (Fin r) Q.x.K} {D D' : Matrix (Fin (n - r)) (Fin (n - r)) Q.x.K},
      A = A' → B = B' → C = C' → D = D' → bl h A B C D = bl h A' B' C' D' := by
    intros; subst_vars; rfl
  refine bc ?_ ?_ ?_ ?_
  · simp
  · abel
  · abel
  · rw [hYp, Yt_eq_Yb_sub_Yb_mul]; abel

theorem superdiagonalSum_blockMatrix_sub_eq_zero (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) :
    sd Q (bl h 0 (Zn Q h j L hrj hjn x q - ProductUpperRightBlock Q h j L q) (Q.δv • NewSectionLowerLeft Q h j L x q - Qb Q h j L q)
        (Q.δv • NewSectionLowerLeft Q h j L x q * Zn Q h j L hrj hjn x q - Qb Q h j L q * ProductUpperRightBlock Q h j L q)) = 0 := by
  refine sd_eq_zero Q _ fun i c hic => ?_
  rw [bl_apply_eq_dite _ _ _ _ i c hic]
  split_ifs with hc hi
  · rfl
  · rw [Matrix.sub_apply, Zb_eq_zero_of_lt hrj q _ _ (by simp only []; omega), sub_zero, Zn_eq_zero_of_le hrj hjn x q _ _ (by simp only []; omega)]
  · rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
    · intro t _
      by_cases ht : j - 1 - r ≤ i.val - r
      · rw [Qb_eq_zero_of_le hrj q _ t ht, zero_mul]
      · rw [Zb_eq_zero_of_lt hrj q t _ (by simp only []; omega), mul_zero]
    · intro t _
      by_cases ht : j ≤ i.val - r + r
      · rw [Matrix.smul_apply, Xp_eq_zero_of_le hrj x q _ t ht, smul_zero, zero_mul]
      · rw [Zn_eq_zero_of_le hrj hjn x q t _ (by simp only []; omega), mul_zero]

end ArtinGaloisProofs.ThetaBlockAlgebra
