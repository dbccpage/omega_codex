import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.BlockConjugation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ThetaBlockAlgebra
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

section generic
variable {K : Type} [CommRing K] {n r : ℕ} (h : r ≤ n)

theorem A_form (P Qx R : Matrix (Fin (n - r)) (Fin r) K) (Y : Matrix (Fin (n - r)) (Fin (n - r)) K)
    (Z : Matrix (Fin r) (Fin (n - r)) K) (hZR : Z * R = 0) :
    bl h 1 0 P 1 * (bl h 1 0 Qx Y * bl h 1 Z 0 1) * bl h 1 0 R 1 = bl h 1 Z (P + Qx + Y * R) ((P + Qx) * Z + Y) := by
  simp only [blockMatrix_mul₇, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  all_goals (try simp only [Matrix.add_mul, Matrix.mul_assoc, hZR, Matrix.mul_zero, zero_add, add_zero])
  all_goals abel

theorem stabiliser_mul_blockMatrix_factorisation (W Cre ImW E : Matrix (Fin (n - r)) (Fin r) K) (V Hm : Matrix (Fin (n - r)) (Fin (n - r)) K)
    (Z : Matrix (Fin r) (Fin (n - r)) K) (δ : K) (hW : W = Cre + δ • ImW) (hHH : Hm * Hm = 0) (hHI : Hm * ImW = 0) :
    bl h 1 0 (Cre - δ • (Hm * E)) (1 + Hm) *
      (bl h 1 0 (δ • (ImW + Hm * E)) ((1 - Hm) * (V - W * Z)) * bl h 1 Z 0 1) = bl h 1 Z W V := by
  have key1 : (Cre - δ • (Hm * E)) + (1 + Hm) * (δ • (ImW + Hm * E)) = W := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_add, ← Matrix.mul_assoc, hHH, Matrix.zero_mul,
      hHI, zero_add, hW, smul_add]
    simp only [smul_zero, add_zero]; abel
  have key2 : (1 + Hm) * (1 - Hm) = (1 : Matrix (Fin (n - r)) (Fin (n - r)) K) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hHH]; abel
  simp only [blockMatrix_mul₇, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  rw [Matrix.mul_add, ← Matrix.mul_assoc (1 + Hm) (1 - Hm), key2, Matrix.one_mul,
    ← Matrix.mul_assoc (1 + Hm) (δ • (ImW + Hm * E)) Z, ← add_assoc, ← Matrix.add_mul, key1]; abel

theorem E2_sq (E : Matrix (Fin (n - r)) (Fin r) K) : bl h 0 0 E 0 * bl h 0 0 E 0 = 0 := by
  rw [blockMatrix_mul₇]; simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have : bl h (0 : Matrix (Fin r) (Fin r) K) 0 0 0 = 0 := by unfold bl; rw [fromBlocks_zero]; rfl
  exact this

end generic

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r : ℕ} (h : r ≤ n)

theorem sX_eJ_eq_one_add_smul_bl (j : ℕ) : Q.sX n r (Q.eJ n r j) = 1 + (2 * Q.δv) • bl h 0 0 (BasePointLowerLeftBlock Q n r j) 0 := by
  rw [sX_eJ_eq_bl Q h, blockMatrix_smul₂, ← blockMatrix_one₆ h, blockMatrix_add₂]; simp only [smul_zero, add_zero, zero_add]

theorem barM_EJ (j : ℕ) : Q.entrywiseConjugate (BasePointLowerLeftBlock Q n r j) = BasePointLowerLeftBlock Q n r j := by
  ext a c; simp only [QL.entrywiseConjugate, Matrix.map_apply, BasePointLowerLeftBlock, of_apply]; split_ifs <;> simp

theorem stab_fix (j : ℕ) (Cre : Matrix (Fin (n - r)) (Fin r) Q.x.K) (Hm : Matrix (Fin (n - r)) (Fin (n - r)) Q.x.K)
    (hC : Q.entrywiseConjugate Cre = Cre) (hH : Q.entrywiseConjugate Hm = Hm) (hHH : Hm * Hm = 0) :
    Q.act (Q.sX n r (Q.eJ n r j)) (bl h 1 0 (Cre - Q.δv • (Hm * BasePointLowerLeftBlock Q n r j)) (1 + Hm)) = Q.sX n r (Q.eJ n r j) := by
  set E' := bl h (0 : Matrix (Fin r) (Fin r) Q.x.K) 0 (BasePointLowerLeftBlock Q n r j) 0
  set g := bl h (1 : Matrix (Fin r) (Fin r) Q.x.K) 0 Cre (1 + Hm)
  have hS : bl h 1 0 (Cre - Q.δv • (Hm * BasePointLowerLeftBlock Q n r j)) (1 + Hm) = g + Q.δv • (E' * g - g * E') := by
    have h1 : E' * g = bl h 0 0 (BasePointLowerLeftBlock Q n r j) 0 := by
      simp only [E', g, blockMatrix_mul₇, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero]
    have h2 : g * E' = bl h 0 0 ((1 + Hm) * BasePointLowerLeftBlock Q n r j) 0 := by
      simp only [E', g, blockMatrix_mul₇, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add]
    rw [h1, h2, blockMatrix_sub₂, blockMatrix_smul₂, blockMatrix_add₂]
    simp only [sub_zero, smul_zero, add_zero]
    congr 1
    rw [Matrix.add_mul, Matrix.one_mul, sub_add_cancel_left, smul_neg, ← sub_eq_add_neg]
  have hg : Q.entrywiseConjugate g = g := by
    have z1 : Q.entrywiseConjugate (0 : Matrix (Fin r) (Fin (n - r)) Q.x.K) = 0 := by ext; simp [QL.entrywiseConjugate]
    simp only [g, conjMatrix_blockMatrix]
    rw [ArtinGaloisProofs.QuadraticExtensionCoordinates.conjMatrix_add_eq, ArtinGaloisProofs.QuadraticExtensionCoordinates.conjMatrix_one_eq_one, ArtinGaloisProofs.QuadraticExtensionCoordinates.conjMatrix_one_eq_one, hC, hH, z1]
  have hE : Q.entrywiseConjugate E' = E' := by
    simp only [E', conjMatrix_blockMatrix, barM_EJ]; congr 1 <;> ext a b <;> simp [QL.entrywiseConjugate]
  have hu : IsUnit (g + Q.δv • (E' * g - g * E')).det := by
    rw [← hS, det_blockMatrix_one_zero]
    have key2 : (1 + Hm) * (1 - Hm) = (1 : Matrix (Fin (n - r)) (Fin (n - r)) Q.x.K) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hHH]; abel
    have := congrArg Matrix.det key2
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.2 ⟨_, this⟩
  rw [hS, sX_eJ_eq_one_add_smul_bl Q h]
  exact ArtinGaloisProofs.QuadraticExtensionCoordinates.act_fix Q g E' hg hE (E2_sq h _) hu

end ArtinGaloisProofs.ThetaBlockAlgebra
