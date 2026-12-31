import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalRegularity.LeftInverse
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.PointwiseReduction
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5y_reg
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

theorem sig_delta : Q.σ Q.δv = -Q.δv := by
  unfold QL.δv
  rw [Q.ext, G.δσ, map_neg]

theorem conjMatrix_map_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (A + B) = Q.entrywiseConjugate A + Q.entrywiseConjugate B := by
  ext i j; simp [QL.entrywiseConjugate]

theorem conjMatrix_map_smul {n : ℕ} (c : Q.x.K) (A : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (c • A) = Q.σ c • Q.entrywiseConjugate A := by
  ext i j; simp [QL.entrywiseConjugate]

theorem conjMatrix_map_one {n : ℕ} : Q.entrywiseConjugate (1 : Matrix (Fin n) (Fin n) Q.x.K) = 1 := by
  ext i j; simp [QL.entrywiseConjugate, Matrix.one_apply]

def LowerBlock (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i j =>
  if h : r ≤ i.val ∧ j.val < r then Q.e.f (X ⟨i.val - r, by omega⟩ ⟨j.val, h.2⟩) else 0

theorem orbitPoint_eq_one_add_two_delta_smul_lowerBlock (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : Q.sX n r X = 1 + (2 * Q.δv) • LowerBlock Q n r X := by
  refine Matrix.ext fun i j => ?_
  simp only [QL.sX, LowerBlock, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; split_ifs with h1 <;> first | (exfalso; omega) | simp
  · simp only [h, if_false, zero_add]; split_ifs <;> ring

theorem fixF (a : Q.y.K) : Q.σ (Q.e.f a) = Q.e.f a := (Q.fix _).2 ⟨a, rfl⟩

theorem act_lowshift {n : ℕ} (M L : Matrix (Fin n) (Fin n) Q.x.K) (hLL : L * L = 0) (hLM : L * M = 0)
    (hML : M * Q.entrywiseConjugate L = 0) (hLb : L * Q.entrywiseConjugate L = 0) :
    Q.act (1 + M) (1 + L) = 1 + M + (Q.entrywiseConjugate L - L) := by
  unfold QL.act
  have hinv : (1 + L)⁻¹ = 1 - L := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hLL]; abel
  rw [hinv, conjMatrix_map_add, conjMatrix_map_one]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, hLM, hML, hLb,
    Matrix.zero_mul]
  abel

def OrbitPartialRowMatrix (n j L : ℕ) (y : Fin L → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if h : i.val + 1 = j ∧ c.val < L then Q.e.f (y ⟨c.val, h.2⟩) else 0

def yfull (r L : ℕ) (y : Fin L → Q.y.K) : Fin r → Q.y.K := fun c => if h : c.val < L then y ⟨c.val, h⟩ else 0

section
variable {n r j L : ℕ}

theorem rowUnipotent_eq_one_add_smul_orbitPartialRowMatrix (hLr : L < r) (hrj : r < j) (y : Fin L → Q.y.K) :
    Q.nRow n r j (-(Q.δv • Q.zc r L y)) = 1 + (-Q.δv) • OrbitPartialRowMatrix Q n j L y := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.nRow, QL.zc, OrbitPartialRowMatrix, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.neg_apply, Pi.smul_apply]
  by_cases h : i = c
  · subst h; split_ifs <;> first | (exfalso; omega) | simp
  · simp only [h, if_false, zero_add]
    split_ifs <;> first | (exfalso; omega) | ring | simp

theorem conj_orbitPartialRowMatrix (y : Fin L → Q.y.K) : Q.entrywiseConjugate (OrbitPartialRowMatrix Q n j L y) = OrbitPartialRowMatrix Q n j L y := by
  refine Matrix.ext fun a b => ?_
  simp only [QL.entrywiseConjugate, Matrix.map_apply, OrbitPartialRowMatrix, of_apply]
  split_ifs <;> simp [fixF]

theorem orbitPartialRowMatrix_mul_self (hLj : L + 1 < j) (y : Fin L → Q.y.K) : OrbitPartialRowMatrix Q n j L y * OrbitPartialRowMatrix Q n j L y = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [OrbitPartialRowMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem orbitPartialRowMatrix_mul_lowerBlock (hLr : L < r) (y : Fin L → Q.y.K) (Y : Fin (n - r) → Fin r → Q.y.K) :
    OrbitPartialRowMatrix Q n j L y * LowerBlock Q n r Y = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [OrbitPartialRowMatrix, LowerBlock, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem lowerBlock_mul_orbitPartialRowMatrix (hrj : r < j) (y : Fin L → Q.y.K) (Y : Fin (n - r) → Fin r → Q.y.K) :
    LowerBlock Q n r Y * OrbitPartialRowMatrix Q n j L y = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [OrbitPartialRowMatrix, LowerBlock, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem translatedPoint_eq_lowerBlock_add_orbitPartialRow (hLr : L < r) (hrj : r < j) (y : Fin L → Q.y.K) :
    Q.LowerTranslatedPoint n r j L y = 1 + (2 * Q.δv) • (LowerBlock Q n r (Q.eJ n r j) + OrbitPartialRowMatrix Q n j L y) := by
  unfold QL.LowerTranslatedPoint
  have hLj : L + 1 < j := by omega
  rw [orbitPoint_eq_one_add_two_delta_smul_lowerBlock, rowUnipotent_eq_one_add_smul_orbitPartialRowMatrix Q hLr hrj]
  rw [act_lowshift Q _ _ ?_ ?_ ?_ ?_]
  · rw [conjMatrix_map_smul, conj_orbitPartialRowMatrix, map_neg, sig_delta, neg_neg]
    rw [smul_add, show (2 * Q.δv) • OrbitPartialRowMatrix Q n j L y = Q.δv • OrbitPartialRowMatrix Q n j L y + Q.δv • OrbitPartialRowMatrix Q n j L y by
      rw [two_mul, add_smul]]
    rw [neg_smul, sub_neg_eq_add, add_assoc]
  · rw [Matrix.smul_mul, Matrix.mul_smul, orbitPartialRowMatrix_mul_self Q hLj, smul_zero, smul_zero]
  · rw [Matrix.smul_mul, Matrix.mul_smul, orbitPartialRowMatrix_mul_lowerBlock Q hLr, smul_zero, smul_zero]
  · rw [conjMatrix_map_smul, conj_orbitPartialRowMatrix, Matrix.smul_mul, Matrix.mul_smul, lowerBlock_mul_orbitPartialRowMatrix Q hrj, smul_zero, smul_zero]
  · rw [conjMatrix_map_smul, conj_orbitPartialRowMatrix, Matrix.smul_mul, Matrix.mul_smul, orbitPartialRowMatrix_mul_self Q hLj, smul_zero, smul_zero]

theorem lowerBlock_EJy (hl : j + r = n + L) (hL : 0 < L) (h2r : 2 * r < n) (hjn : j < n) (hLr : L < r) (hrj : r < j)
    (y : Fin L → Q.y.K) :
    LowerBlock Q n r (Q.eJ n r j) + OrbitPartialRowMatrix Q n j L y = LowerBlock Q n r (EJy Q n r (j - 1) (yfull Q r L y)) := by
  refine Matrix.ext fun i c => ?_
  simp only [LowerBlock, QL.eJ, OrbitPartialRowMatrix, EJy, yfull, of_apply, Matrix.add_apply]
  split_ifs <;> first | (exfalso; omega) | simp | rfl

theorem Ty_eq_sX_EJy (hl : j + r = n + L) (hL : 0 < L) (h2r : 2 * r < n) (hjn : j < n) (hLr : L < r) (hrj : r < j)
    (y : Fin L → Q.y.K) : Q.LowerTranslatedPoint n r j L y = Q.sX n r (EJy Q n r (j - 1) (yfull Q r L y)) := by
  rw [translatedPoint_eq_lowerBlock_add_orbitPartialRow Q hLr hrj, lowerBlock_EJy Q hl hL h2r hjn hLr hrj, orbitPoint_eq_one_add_two_delta_smul_lowerBlock]

end
end ArtinGaloisProofs.a5y_reg
