import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.SectionBlocks
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_conv (eN val_eN_inl val_eN_inr submatrix_sX_eq_fromBlocks₂ bar_mul bar_up)
open ArtinGaloisProofs.InertUnramifiedVector (σσ σe σδ two_δ_ne)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r j : ℕ}

variable (h : r ≤ n)

theorem blockTriangular_orbitalSectionLowerRightBlock (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K) :
    (OrbitalSectionLowerRightBlock Q h X yd yk).BlockTriangular id := fun a b (hba : b < a) => by
  rw [orbitalSectionLowerRightBlock_apply, if_neg (fun e => by subst e; exact lt_irrefl _ hba), dif_neg (fun e => lt_asymm e hba)]

theorem orbitalSectionLowerRightBlock_apply_self (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (a : Fin (n - r)) : OrbitalSectionLowerRightBlock Q h X yd yk a a = 1 := by rw [orbitalSectionLowerRightBlock_apply, if_pos rfl]

theorem det_orbitalSectionLowerRightBlock (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K) :
    (OrbitalSectionLowerRightBlock Q h X yd yk).det = 1 := by
  rw [det_of_upperTriangular (blockTriangular_orbitalSectionLowerRightBlock Q h X yd yk)]
  simp [orbitalSectionLowerRightBlock_apply_self]

theorem barM_orbitalSectionLowerLeftBlock (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K) :
    Q.entrywiseConjugate (OrbitalSectionLowerLeftBlock Q h X yd yk) = -OrbitalSectionLowerLeftBlock Q h X yd yk := by
  ext a c
  simp only [QL.entrywiseConjugate, Matrix.map_apply, Matrix.neg_apply]
  rw [orbitalSectionLowerLeftBlock_apply]
  split_ifs
  · rw [map_mul, σδ, σe, neg_mul]
  · rw [map_zero, neg_zero]

theorem sub_u (hrj : r ≤ j) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) :
    (Q.stabiliserQuotientSection n r j X yd yk z).submatrix (eN h) (eN h) =
      fromBlocks 1 (OrbitalUnipotentUpperRightBlock Q h z) (OrbitalSectionLowerLeftBlock Q h X yd yk) (HMul.hMul (OrbitalSectionLowerLeftBlock Q h X yd yk) (OrbitalUnipotentUpperRightBlock Q h z) + OrbitalSectionLowerRightBlock Q h X yd yk) := by
  rw [QL.stabiliserQuotientSection, ← submatrix_mul_equiv _ _ _ (eN h) _, sub_A0, submatrix_nZ_eq_fromBlocks Q h hrj, fromBlocks_multiply]
  simp

include h in
theorem u_det (hrj : r ≤ j) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) : (Q.stabiliserQuotientSection n r j X yd yk z).det = 1 := by
  rw [QL.stabiliserQuotientSection, det_mul, ← det_submatrix_equiv_self (eN h), ← det_submatrix_equiv_self (eN h) (Q.nZ n r j z),
    sub_A0, submatrix_nZ_eq_fromBlocks Q h hrj, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_orbitalSectionLowerRightBlock]
  simp

theorem bar_blocks {a b c d : ℕ} (A : Matrix (Fin a) (Fin c) Q.x.K) (B : Matrix (Fin a) (Fin d) Q.x.K)
    (C : Matrix (Fin b) (Fin c) Q.x.K) (D : Matrix (Fin b) (Fin d) Q.x.K) :
    Q.entrywiseConjugate (fromBlocks A B C D) = fromBlocks (Q.entrywiseConjugate A) (Q.entrywiseConjugate B) (Q.entrywiseConjugate C) (Q.entrywiseConjugate D) := by
  simp only [QL.entrywiseConjugate, fromBlocks_map]

theorem bar_one' {a : ℕ} : Q.entrywiseConjugate (1 : Matrix (Fin a) (Fin a) Q.x.K) = 1 := by
  simp only [QL.entrywiseConjugate]; exact Matrix.map_one _ (map_zero Q.σ) (map_one Q.σ)

theorem bar_zero' {a b : ℕ} : Q.entrywiseConjugate (0 : Matrix (Fin a) (Fin b) Q.x.K) = 0 := by
  simp only [QL.entrywiseConjugate]; exact Matrix.map_zero _ (map_zero Q.σ)

def OrbitalReindexedPoint (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) Q.x.K :=
  (Q.act (Q.sX n r (Q.eJ n r j)) (Q.stabiliserQuotientSection n r j X yd yk z)).submatrix (eN h) (eN h)

def E2 : Matrix (Fin (n - r)) (Fin r) Q.x.K := (2 * Q.δv) • Q.up (Matrix.of (Q.eJ n r j))

theorem eqs (hrj : r ≤ j) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) :
    (OrbitalReindexedPoint Q h X yd yk z).toBlocks₁₁ + HMul.hMul (OrbitalUnipotentUpperRightBlock Q h z) (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ = 1 ∧
    HMul.hMul (OrbitalSectionLowerRightBlock Q h X yd yk) (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ = E2 Q (n := n) (r := r) (j := j) - 2 • OrbitalSectionLowerLeftBlock Q h X yd yk ∧
    OrbitalSectionLowerRightBlock Q h X yd yk * ((OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₂ - HMul.hMul (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ (Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h z))) =
      Q.entrywiseConjugate (OrbitalSectionLowerRightBlock Q h X yd yk) := by
  set u := Q.stabiliserQuotientSection n r j X yd yk z with hu
  set s := Q.sX n r (Q.eJ n r j) with hs
  have hdet : IsUnit u.det := by rw [hu, u_det Q h hrj]; exact isUnit_one
  have e0 : u * Q.act s u = s * Q.entrywiseConjugate u := by
    rw [QL.act, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
  have e1 := congrArg (fun M => M.submatrix (eN h) (eN h)) e0
  rw [← submatrix_mul_equiv _ _ _ (eN h) _, ← submatrix_mul_equiv _ _ _ (eN h) _] at e1
  rw [show (Q.entrywiseConjugate u).submatrix (eN h) (eN h) = Q.entrywiseConjugate (u.submatrix (eN h) (eN h)) by simp only [QL.entrywiseConjugate, submatrix_map]] at e1
  rw [show (Q.act s u).submatrix (eN h) (eN h) = OrbitalReindexedPoint Q h X yd yk z from rfl] at e1
  rw [hu, sub_u Q h hrj, hs, submatrix_sX_eq_fromBlocks₂, ← fromBlocks_toBlocks (OrbitalReindexedPoint Q h X yd yk z), bar_blocks, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_inj] at e1
  simp only [bar_one', bar_zero'] at e1
  obtain ⟨h11, h12, h21, h22⟩ := e1
  set W := OrbitalSectionLowerLeftBlock Q h X yd yk with hW
  set Y := OrbitalSectionLowerRightBlock Q h X yd yk with hY
  set Z := OrbitalUnipotentUpperRightBlock Q h z with hZ
  set T11 := (OrbitalReindexedPoint Q h X yd yk z).toBlocks₁₁
  set T12 := (OrbitalReindexedPoint Q h X yd yk z).toBlocks₁₂
  set T21 := (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁
  set T22 := (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₂
  have hE : (2 * Q.δv) • Q.up (Matrix.of (Q.eJ n r j)) = E2 Q (n := n) (r := r) (j := j) := rfl
  rw [hE] at h21 h22
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add] at h11 h12 h21 h22
  have hWb : Q.entrywiseConjugate W = -W := barM_orbitalSectionLowerLeftBlock Q h X yd yk
  rw [hWb] at h21
  rw [show Q.entrywiseConjugate (HMul.hMul W Z + Y) = HMul.hMul (-W) (Q.entrywiseConjugate Z) + Q.entrywiseConjugate Y by
    rw [← hWb, ← bar_mul]; simp only [QL.entrywiseConjugate]; exact Matrix.map_add _ (map_add Q.σ) _ _] at h22
  have hA : HMul.hMul W T11 + HMul.hMul (HMul.hMul W Z + Y) T21 = W + HMul.hMul Y T21 := by
    rw [Matrix.add_mul, Matrix.mul_assoc, ← add_assoc, ← Matrix.mul_add, h11, Matrix.mul_one]
  rw [hA] at h21
  have e5 : HMul.hMul Y T21 = E2 Q (n := n) (r := r) (j := j) - 2 • W := by
    rw [two_smul, sub_add_eq_sub_sub, show HMul.hMul Y T21 = (W + HMul.hMul Y T21) - W by abel, h21]; abel
  refine ⟨h11, e5, ?_⟩
  have hB : HMul.hMul W T12 + (HMul.hMul W Z + Y) * T22 = HMul.hMul W (Q.entrywiseConjugate Z) + Y * T22 := by
    rw [Matrix.add_mul, Matrix.mul_assoc, ← add_assoc, ← Matrix.mul_add, h12]
  rw [hB] at h22
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, e5]
  rw [Matrix.sub_mul, Matrix.smul_mul, two_smul]
  have h22' : Y * T22 = HMul.hMul (E2 Q (n := n) (r := r) (j := j)) (Q.entrywiseConjugate Z) + HMul.hMul (-W) (Q.entrywiseConjugate Z) + Q.entrywiseConjugate Y - HMul.hMul W (Q.entrywiseConjugate Z) := by
    rw [show Y * T22 = (HMul.hMul W (Q.entrywiseConjugate Z) + Y * T22) - HMul.hMul W (Q.entrywiseConjugate Z) by abel, h22]; abel
  rw [h22', Matrix.neg_mul]; abel

end ArtinGaloisProofs.InertOrbitalIntegrability
