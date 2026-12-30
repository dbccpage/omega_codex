import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.SchurComplement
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

def Tm (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Matrix (Fin (n - r)) (Fin (n - r)) Q.y.K :=
  (SchurComplementBlock Q h j L x q).map (re Q)
def Plo (n r j : ℕ) : Matrix (Fin (n - r)) (Fin (n - r)) Q.y.K := diagonal fun a => if a.val + r < j then 1 else 0
def Phi (n r j : ℕ) : Matrix (Fin (n - r)) (Fin (n - r)) Q.y.K := diagonal fun a => if a.val + r < j then 0 else 1
def BlockDiagonalUnipotent (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Matrix (Fin (n - r)) (Fin (n - r)) Q.y.K :=
  Plo Q n r j + Phi Q n r j * Tm Q h j L x q * Phi Q n r j
def StabiliserNilpotentPart (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Matrix (Fin (n - r)) (Fin (n - r)) Q.y.K :=
  Plo Q n r j * Tm Q h j L x q * Phi Q n r j * (BlockDiagonalUnipotent Q h j L x q).adjugate
def StabiliserNilpotentPartMap (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Matrix (Fin (n - r)) (Fin (n - r)) Q.x.K :=
  (StabiliserNilpotentPart Q h j L x q).map Q.e.f
def Cre (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Matrix (Fin (n - r)) (Fin r) Q.x.K :=
  ((SchurComplementLowerLeftBlock Q h j L x q).map (re Q)).map Q.e.f
def ImW (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Matrix (Fin (n - r)) (Fin r) Q.x.K :=
  ((SchurComplementLowerLeftBlock Q h j L x q).map (im Q)).map Q.e.f
def NewSectionLowerLeft (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Matrix (Fin (n - r)) (Fin r) Q.x.K :=
  ImW Q h j L x q + StabiliserNilpotentPartMap Q h j L x q * BasePointLowerLeftBlock Q n r j
def NewSectionLowerRight (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Matrix (Fin (n - r)) (Fin (n - r)) Q.x.K :=
  (1 - StabiliserNilpotentPartMap Q h j L x q) * SchurComplementBlock Q h j L x q

variable {Q h j L}
variable (hrj : r < j)
include hrj

theorem Tm_blockTriangular (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : (Tm Q h j L x q).BlockTriangular id :=
  fun a b hba => by simp only [Tm, Matrix.map_apply, Yt_eq_zero_below_diagonal hrj x q a b hba, ArtinGaloisProofs.QuadraticExtensionCoordinates.re_zero]

theorem triangularBlock_diag_eq_one (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a : Fin (n - r)) : Tm Q h j L x q a a = 1 := by
  simp only [Tm, Matrix.map_apply, Yt_diag_eq_one hrj x q a, ArtinGaloisProofs.QuadraticExtensionCoordinates.re_one]

theorem isUnit_det_Tm (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : IsUnit (Tm Q h j L x q).det := by
  rw [Matrix.det_of_isUpperTriangular (Tm_blockTriangular hrj x q)]; simp [triangularBlock_diag_eq_one hrj x q]

omit hrj in
theorem lowProjection_mul_self : Plo Q n r j * Plo Q n r j = Plo Q n r j := by
  simp only [Plo, Matrix.diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp
omit hrj in
theorem highProjection_mul_self : Phi Q n r j * Phi Q n r j = Phi Q n r j := by
  simp only [Phi, Matrix.diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp
omit hrj in
theorem Plo_mul_Phi_eq_zero : Plo Q n r j * Phi Q n r j = 0 := by
  simp only [Plo, Phi, Matrix.diagonal_mul_diagonal]; rw [← Matrix.diagonal_zero]; congr 1; funext a; split_ifs <;> simp
omit hrj in
theorem Phi_mul_Plo_eq_zero : Phi Q n r j * Plo Q n r j = 0 := by
  simp only [Plo, Phi, Matrix.diagonal_mul_diagonal]; rw [← Matrix.diagonal_zero]; congr 1; funext a; split_ifs <;> simp
omit hrj in
theorem lowProjection_add_highProjection : Plo Q n r j + Phi Q n r j = 1 := by
  simp only [Plo, Phi, Matrix.diagonal_add]; rw [← Matrix.diagonal_one]; congr 1; funext a; split_ifs <;> simp

theorem Phi_mul_Tm_mul_Plo (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) :
    Phi Q n r j * Tm Q h j L x q * Plo Q n r j = 0 := by
  refine Matrix.ext fun a b => ?_
  simp only [Phi, Plo, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply]
  by_cases ha : a.val + r < j
  · rw [if_pos ha, zero_mul, zero_mul]
  · by_cases hb : b.val + r < j
    · rw [Tm_blockTriangular hrj x q (show b < a by rw [Fin.lt_def]; omega), mul_zero, zero_mul]
    · rw [if_neg hb, mul_zero]

theorem Mm_blockTriangular (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : (BlockDiagonalUnipotent Q h j L x q).BlockTriangular id := by
  intro a b hba
  simp only [BlockDiagonalUnipotent, Plo, Phi, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply]
  rw [if_neg (fun e => by rw [e] at hba; exact lt_irrefl _ hba), Tm_blockTriangular hrj x q hba]; simp

theorem Mm_diag_eq_one (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a : Fin (n - r)) : BlockDiagonalUnipotent Q h j L x q a a = 1 := by
  simp only [BlockDiagonalUnipotent, Plo, Phi, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply, if_true,
    triangularBlock_diag_eq_one hrj x q a]
  split_ifs <;> simp

theorem det_Mm_eq_one (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : (BlockDiagonalUnipotent Q h j L x q).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (Mm_blockTriangular hrj x q)]; simp [Mm_diag_eq_one hrj x q]

theorem adjugate_mul_blockDiagonalUnipotent (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) :
    (BlockDiagonalUnipotent Q h j L x q).adjugate * BlockDiagonalUnipotent Q h j L x q = 1 := by
  rw [Matrix.adjugate_mul, det_Mm_eq_one hrj x q, one_smul]

theorem Mm_mul_Plo_eq_Plo (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) :
    BlockDiagonalUnipotent Q h j L x q * Plo Q n r j = Plo Q n r j := by
  rw [BlockDiagonalUnipotent, Matrix.add_mul, lowProjection_mul_self, Matrix.mul_assoc, Phi_mul_Plo_eq_zero, Matrix.mul_zero, add_zero]

theorem adjugate_blockDiagonalUnipotent_mul_lowProjection (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) :
    (BlockDiagonalUnipotent Q h j L x q).adjugate * Plo Q n r j = Plo Q n r j := by
  conv_lhs => rw [← Mm_mul_Plo_eq_Plo (h := h) hrj x q, ← Matrix.mul_assoc, adjugate_mul_blockDiagonalUnipotent (h := h) hrj x q, Matrix.one_mul]

theorem Hf_col (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a t : Fin (n - r)) (ht : t.val + r < j) :
    StabiliserNilpotentPart Q h j L x q a t = 0 := by
  have e : StabiliserNilpotentPart Q h j L x q * Plo Q n r j = 0 := by
    rw [StabiliserNilpotentPart, Matrix.mul_assoc, adjugate_blockDiagonalUnipotent_mul_lowProjection hrj x q, Matrix.mul_assoc, Phi_mul_Plo_eq_zero, Matrix.mul_zero]
  have := congrFun (congrFun e a) t
  simp only [Plo, Matrix.mul_diagonal, Matrix.zero_apply, if_pos ht, mul_one] at this
  exact this

theorem Hf_row (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a t : Fin (n - r)) (ha : j ≤ a.val + r) :
    StabiliserNilpotentPart Q h j L x q a t = 0 := by
  simp only [StabiliserNilpotentPart, Matrix.mul_assoc, Plo, Matrix.diagonal_mul]; rw [if_neg (by omega), zero_mul]

theorem Hf_T (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) :
    StabiliserNilpotentPart Q h j L x q * Tm Q h j L x q = Plo Q n r j * Tm Q h j L x q * Phi Q n r j := by
  set T := Tm Q h j L x q
  set A := (BlockDiagonalUnipotent Q h j L x q).adjugate
  have h1 : Phi Q n r j * T = BlockDiagonalUnipotent Q h j L x q * Phi Q n r j := by
    have : Phi Q n r j * T = Phi Q n r j * T * (Plo Q n r j + Phi Q n r j) := by rw [lowProjection_add_highProjection, Matrix.mul_one]
    rw [this, Matrix.mul_add, Phi_mul_Tm_mul_Plo hrj x q, zero_add, BlockDiagonalUnipotent, Matrix.add_mul, Plo_mul_Phi_eq_zero, zero_add, Matrix.mul_assoc _ (Phi Q n r j),
      highProjection_mul_self]
  have h2 : A * (Phi Q n r j * T) = Phi Q n r j := by
    rw [h1, ← Matrix.mul_assoc, adjugate_mul_blockDiagonalUnipotent hrj x q, Matrix.one_mul]
  have h3 : Phi Q n r j * A * T = Phi Q n r j := by
    have : T = Plo Q n r j * T + Phi Q n r j * T := by rw [← Matrix.add_mul, lowProjection_add_highProjection, Matrix.one_mul]
    have e1 : Phi Q n r j * A * (Plo Q n r j * T) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, adjugate_blockDiagonalUnipotent_mul_lowProjection hrj x q, ← Matrix.mul_assoc, Phi_mul_Plo_eq_zero, Matrix.zero_mul]
    have e2 : Phi Q n r j * A * (Phi Q n r j * T) = Phi Q n r j := by rw [Matrix.mul_assoc, h2, highProjection_mul_self]
    rw [this, Matrix.mul_add, e1, e2, zero_add]
  rw [StabiliserNilpotentPart, Matrix.mul_assoc, Matrix.mul_assoc (Plo Q n r j * T), ← Matrix.mul_assoc (Phi Q n r j), h3]

theorem Hm_mul_self_eq_zero (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : StabiliserNilpotentPartMap Q h j L x q * StabiliserNilpotentPartMap Q h j L x q = 0 := by
  rw [StabiliserNilpotentPartMap, ← Matrix.map_mul]
  have : StabiliserNilpotentPart Q h j L x q * StabiliserNilpotentPart Q h j L x q = 0 := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t.val + r < j
    · rw [Hf_col hrj x q a t ht, zero_mul]
    · rw [Hf_row hrj x q t b (by omega), mul_zero]
  rw [this]; exact Matrix.map_zero _ (map_zero _)

theorem Hm_mul_ImW_eq_zero (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : StabiliserNilpotentPartMap Q h j L x q * ImW Q h j L x q = 0 := by
  rw [StabiliserNilpotentPartMap, ImW, ← Matrix.map_mul]
  have : StabiliserNilpotentPart Q h j L x q * (SchurComplementLowerLeftBlock Q h j L x q).map (im Q) = 0 := by
    refine Matrix.ext fun a c => ?_
    simp only [Matrix.mul_apply, Matrix.zero_apply, Matrix.map_apply]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t.val + r < j
    · rw [Hf_col hrj x q a t ht, zero_mul]
    · rw [Wm_eq_zero_of_le hrj x q t c (by omega), ArtinGaloisProofs.QuadraticExtensionCoordinates.im_zero, mul_zero]
  rw [this]; exact Matrix.map_zero _ (map_zero _)

omit hrj in
theorem W_eq (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) :
    SchurComplementLowerLeftBlock Q h j L x q = Cre Q h j L x q + Q.δv • ImW Q h j L x q := by
  refine Matrix.ext fun a c => ?_
  simp only [Cre, ImW, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact (ArtinGaloisProofs.QuadraticExtensionCoordinates.re_im Q _).symm

omit hrj in
theorem Cre_bar (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Q.entrywiseConjugate (Cre Q h j L x q) = Cre Q h j L x q := by
  refine Matrix.ext fun a c => ?_; simp only [Cre, QL.entrywiseConjugate, Matrix.map_apply, ArtinGaloisProofs.QuadraticExtensionCoordinates.conj_embedding_eq]

omit hrj in
theorem barM_Hm (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) : Q.entrywiseConjugate (StabiliserNilpotentPartMap Q h j L x q) = StabiliserNilpotentPartMap Q h j L x q := by
  refine Matrix.ext fun a c => ?_; simp only [StabiliserNilpotentPartMap, QL.entrywiseConjugate, Matrix.map_apply, ArtinGaloisProofs.QuadraticExtensionCoordinates.conj_embedding_eq]

theorem point (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) :
    Q.act (Q.LowerTranslatedPoint n r j L q.1) (Q.uP n r (j - 1) q.2 * Q.nRow n r j x) =
      Q.act (Q.sX n r (Q.eJ n r j)) (bl h 1 0 (Q.δv • NewSectionLowerLeft Q h j L x q) (NewSectionLowerRight Q h j L x q) * bl h 1 (ProductUpperRightBlock Q h j L q) 0 1) := by
  have e1 : Q.nRow n r j (-(Q.δv • Q.zc r L q.1)) = bl h 1 0 (ProductLowerLeftBlock Q h j L q) 1 :=
    eq_blockMatrix_of_blocks h _ (upperLeftBlock_rowUnipotent Q h j hrj _) (upperRightBlock_rowUnipotent Q h j _) rfl (lowerRightBlock_rowUnipotent Q h j _)
  have e2 : Q.uP n r (j - 1) q.2 = bl h 1 0 (Qb Q h j L q) (ProductLowerRightBlock Q h j L q) * bl h 1 (ProductUpperRightBlock Q h j L q) 0 1 := by
    unfold QL.uP QL.stabiliserQuotientSection
    rw [eq_blockMatrix_of_blocks h (Q.uJ n r (j - 1) q.2.1 q.2.2.1 q.2.2.2.1 fun _ => 0) (uJ_upper_left_block_eq_one Q h _ _ _ _) (uJ_upper_right_block_eq_zero Q h _ _ _ _) rfl rfl,
      eq_blockMatrix_of_blocks h (Q.nZ n r (j - 1) q.2.2.2.2) (upperLeftBlock_upperRightUnipotent Q h _ (by omega) _) rfl (lowerLeftBlock_upperRightUnipotent Q h _ _) (lowerRightBlock_upperRightUnipotent Q h _ _)]
    rfl
  have e3 : Q.nRow n r j x = bl h 1 0 (Rb Q h j x) 1 :=
    eq_blockMatrix_of_blocks h _ (upperLeftBlock_rowUnipotent Q h j hrj _) (upperRightBlock_rowUnipotent Q h j _) rfl (lowerRightBlock_rowUnipotent Q h j _)
  unfold QL.LowerTranslatedPoint
  rw [ArtinGaloisProofs.QuadraticExtensionCoordinates.act_act, e1, e2, e3, ← Matrix.mul_assoc, A_form h _ _ _ _ _ (upperRightBlock_mul_lowerBlock_eq_zero hrj q x)]
  have e4 := stabiliser_mul_blockMatrix_factorisation h (SchurComplementLowerLeftBlock Q h j L x q) (Cre Q h j L x q) (ImW Q h j L x q) (BasePointLowerLeftBlock Q n r j) (ProductCornerBlock Q h j L q) (StabiliserNilpotentPartMap Q h j L x q)
    (ProductUpperRightBlock Q h j L q) Q.δv (W_eq x q) (Hm_mul_self_eq_zero hrj x q) (Hm_mul_ImW_eq_zero hrj x q)
  have e5 : bl h 1 (ProductUpperRightBlock Q h j L q) (ProductLowerLeftBlock Q h j L q + Qb Q h j L q + ProductLowerRightBlock Q h j L q * Rb Q h j x)
      ((ProductLowerLeftBlock Q h j L q + Qb Q h j L q) * ProductUpperRightBlock Q h j L q + ProductLowerRightBlock Q h j L q) = bl h 1 (ProductUpperRightBlock Q h j L q) (SchurComplementLowerLeftBlock Q h j L x q) (ProductCornerBlock Q h j L q) := rfl
  rw [e5, ← e4, ← ArtinGaloisProofs.QuadraticExtensionCoordinates.act_act, stab_fix Q h j _ _ (Cre_bar x q) (barM_Hm x q) (Hm_mul_self_eq_zero hrj x q)]
  rfl

end ArtinGaloisProofs.ThetaBlockAlgebra
