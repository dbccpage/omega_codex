import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnipotentFourier.TriangularChange
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5x_xs2
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)
variable {n r : ℕ} (h : r ≤ n)

def E1 : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
def E2 : Fin r ⊕ Fin (n - r) ≃ Fin n :=
  (Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (by omega)))

theorem E1l (i : Fin r) : (E1 h (Sum.inl i)).val = i.val := by simp [E1]
theorem E1r (i : Fin (n - r)) : (E1 h (Sum.inr i)).val = r + i.val := by simp [E1]
theorem E2l (i : Fin r) : (E2 h (Sum.inl i)).val = n - r + i.val := by simp [E2]
theorem E2r (i : Fin (n - r)) : (E2 h (Sum.inr i)).val = i.val := by simp [E2]

abbrev T3 (n r : ℕ) : Type := QL.Tri r ⊕ ((Fin (n - r) × Fin r) ⊕ QL.Tri (n - r))

def sgF : T3 n r → QL.Tri n
  | .inl p => ⟨(E2 h (.inl p.1.1), E2 h (.inl p.1.2)), by
      have := p.2; simp only [Fin.lt_def, E2l] at this ⊢; omega⟩
  | .inr (.inl p) => ⟨(E2 h (.inr p.1), E2 h (.inl p.2)), by
      have := p.1.isLt; simp only [Fin.lt_def, E2l, E2r]; omega⟩
  | .inr (.inr p) => ⟨(E2 h (.inr p.1.1), E2 h (.inr p.1.2)), by
      have := p.2; simp only [Fin.lt_def, E2r] at this ⊢; omega⟩

theorem bijective_threeBlockIndex : Function.Bijective (sgF h) := by
  constructor
  · rintro (⟨⟨a, b⟩, p⟩ | ⟨a, b⟩ | ⟨⟨a, b⟩, p⟩) (⟨⟨c, d⟩, q⟩ | ⟨c, d⟩ | ⟨⟨c, d⟩, q⟩) e <;>
      simp only [sgF, Subtype.mk.injEq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e <;>
      simp_all
  · rintro ⟨⟨i, j⟩, hij⟩
    obtain ⟨i, rfl⟩ := (E2 h).surjective i
    obtain ⟨j, rfl⟩ := (E2 h).surjective j
    simp only [Fin.lt_def] at hij
    rcases i with i | i <;> rcases j with j | j <;> simp only [E2l, E2r] at hij
    · exact ⟨.inl ⟨(i, j), by simp only [Fin.lt_def]; omega⟩, rfl⟩
    · exact absurd hij (by have := j.isLt; omega)
    · exact ⟨.inr (.inl (i, j)), rfl⟩
    · exact ⟨.inr (.inr ⟨(i, j), by simp only [Fin.lt_def]; omega⟩), rfl⟩

def sg : T3 n r ≃ QL.Tri n := Equiv.ofBijective _ (bijective_threeBlockIndex h)

def asm {K : Type} (a : QL.Tri r → K) (Y : Fin (n - r) × Fin r → K) (p : QL.Tri (n - r) → K) : QL.Tri n → K :=
  fun t => Sum.elim a (Sum.elim Y p) ((sg h).symm t)

theorem assemble_threeBlockIndex {K : Type} (a : QL.Tri r → K) (Y : Fin (n - r) × Fin r → K) (p : QL.Tri (n - r) → K) (t : T3 n r) :
    asm h a Y p (sgF h t) = Sum.elim a (Sum.elim Y p) t := by
  show Sum.elim _ _ ((sg h).symm (sg h t)) = _
  rw [Equiv.symm_apply_apply]

theorem submatrix_uT_asm_eq_fromBlocks (a : QL.Tri r → Q.x.K) (Y : Fin (n - r) × Fin r → Q.x.K) (p : QL.Tri (n - r) → Q.x.K) :
    (Q.uT (asm h a Y p)).submatrix (E2 h) (E2 h) =
      fromBlocks (Q.uT a) 0 (Matrix.of fun i c => Y (i, c)) (Q.uT p) := by
  apply Matrix.ext; rintro (i | i) (j | j) <;>
    simp only [submatrix_apply, QS.uT, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, Fin.lt_def,
      E2l, E2r, Matrix.zero_apply]
  · by_cases e : i = j
    · simp [e]
    · by_cases l : i.val < j.val
      · rw [if_neg e, if_neg e, dif_pos (by omega), dif_pos l]
        exact assemble_threeBlockIndex h a Y p (.inl ⟨(i, j), l⟩)
      · rw [if_neg e, if_neg e, dif_neg (by omega), dif_neg l]
  · rw [dif_neg (by have := j.isLt; omega)]
  · rw [dif_pos (by have := i.isLt; omega)]
    exact assemble_threeBlockIndex h a Y p (.inr (.inl (i, j)))
  · by_cases e : i = j
    · simp [e]
    · by_cases l : i.val < j.val
      · rw [if_neg e, if_neg e, dif_pos l, dif_pos l]
        exact assemble_threeBlockIndex h a Y p (.inr (.inr ⟨(i, j), l⟩))
      · rw [if_neg e, if_neg e, dif_neg l, dif_neg l]

theorem submatrix_blockShiftPermMatrix {x : LocalCorrespondence.LF} : (blockShiftPermMatrix n r : Matrix (Fin n) (Fin n) x.K).submatrix (E2 h) (E1 h) = 1 := by
  apply Matrix.ext; rintro (i | i) (j | j) <;> simp only [submatrix_apply, blockShiftPermMatrix, of_apply, one_apply, E2l, E2r, E1l, E1r, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, if_false, Fin.ext_iff]
  all_goals
    have := i.isLt
    have := j.isLt
    split_ifs <;> first | rfl | omega

theorem submatrix_upperLeftBlockEmbed {x : LocalCorrespondence.LF} (a : Matrix (Fin r) (Fin r) x.K) :
    (upperLeftBlockEmbed n a).submatrix (E1 h) (E1 h) = fromBlocks a 0 0 1 := by
  apply Matrix.ext; rintro (i | i) (j | j) <;>
    simp only [submatrix_apply, upperLeftBlockEmbed, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, E1l, E1r,
      Matrix.zero_apply, one_apply]
  · rw [dif_pos ⟨i.isLt, j.isLt⟩]
  · rw [dif_neg (by omega)]
  · rw [dif_neg (by omega)]
  · rw [dif_neg (by omega)]

theorem submatrix_lowerRightUnitriangular (p : QL.Tri (n - r) → Q.x.K) :
    (Q.lrU n r p).submatrix (E1 h) (E1 h) = fromBlocks 1 0 0 (Q.uT p) := by
  apply Matrix.ext; rintro (i | i) (j | j) <;>
    simp only [submatrix_apply, QS.lrU, QS.uT, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, E1l, E1r,
      Matrix.zero_apply, one_apply]
  · rw [dif_neg (by have := i.isLt; omega)]
  · rw [dif_neg (by have := i.isLt; omega)]
  · rw [dif_neg (by have := j.isLt; omega)]
  · by_cases e : i = j
    · simp [e]
    · rw [if_neg e, if_neg e]
      by_cases l : i.val < j.val
      · rw [dif_pos ⟨by omega, by omega, by omega⟩, dif_pos (Fin.lt_def.2 l)]
        congr 1
        exact Subtype.ext (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))
      · rw [dif_neg (by omega), dif_neg (fun c => l (Fin.lt_def.1 c))]

theorem submatrix_sX_eq_fromBlocks (X : Fin (n - r) → Fin r → Q.y.K) :
    (Q.sX n r X).submatrix (E1 h) (E1 h) = fromBlocks 1 0 (Matrix.of fun i c => phi Q (X i c)) 1 := by
  apply Matrix.ext; rintro (i | i) (j | j) <;>
    simp only [submatrix_apply, QS.sX, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, E1l, E1r,
      Matrix.zero_apply, one_apply]
  · rw [dif_neg (by have := i.isLt; omega)]
  · rw [dif_neg (by have := i.isLt; omega)]
  · rw [dif_pos ⟨by omega, j.isLt⟩, phi]
    refine congrArg (fun z => 2 * Q.dv * Q.e.f z) ?_
    exact congrArg₂ X (Fin.ext (Nat.add_sub_cancel_left r i.val)) rfl
  · rw [dif_neg (by omega)]

theorem det_unitriangular_eq_one₂ {m : ℕ} (b : QL.Tri m → Q.x.K) : (Q.uT b).det = 1 := by
  rw [det_of_isUpperTriangular]
  · simp [QS.uT]
  · intro i j hij
    have hij' : j < i := hij
    simp [QS.uT, hij'.ne', hij'.not_gt]

include h in
theorem det_upperLeftBlockEmbed₃ {x : LocalCorrespondence.LF} (a : Matrix (Fin r) (Fin r) x.K) : (upperLeftBlockEmbed n a).det = a.det := by
  rw [← det_submatrix_equiv_self (E1 h), submatrix_upperLeftBlockEmbed h, det_fromBlocks_zero₁₂, det_one, mul_one]

include h in
theorem det_blockShiftPermMatrix_ne_zero {x : LocalCorrespondence.LF} : (blockShiftPermMatrix n r : Matrix (Fin n) (Fin n) x.K).det ≠ 0 := by
  intro e
  have e1 := congrArg det (show (blockShiftPermMatrix n r : Matrix (Fin n) (Fin n) x.K) * (blockShiftPermMatrix n r)ᵀ = 1 by
    apply (Matrix.reindex (E2 h).symm (E2 h).symm).injective
    simp only [reindex_apply, Equiv.symm_symm, submatrix_one_equiv]
    rw [← submatrix_mul_equiv _ _ _ (E1 h), ← transpose_submatrix, submatrix_blockShiftPermMatrix, transpose_one, one_mul])
  rw [det_mul, e, zero_mul, det_one] at e1
  exact zero_ne_one e1

theorem uT_asm_mul_wwG_eq_wwG_mul (a : QL.Tri r → Q.x.K) (p : QL.Tri (n - r) → Q.x.K) (X : Fin (n - r) → Fin r → Q.y.K) :
    Q.uT (asm h a (low Q a fun q => X q.1 q.2) p) * blockShiftPermMatrix n r =
      blockShiftPermMatrix n r * (Q.sX n r (-X) * (Q.lrU n r p * upperLeftBlockEmbed n (Q.uT a))) := by
  apply (Matrix.reindex (E2 h).symm (E1 h).symm).injective
  simp only [reindex_apply, Equiv.symm_symm]
  rw [← submatrix_mul_equiv _ _ _ (E2 h), ← submatrix_mul_equiv _ _ _ (E1 h), submatrix_uT_asm_eq_fromBlocks, submatrix_blockShiftPermMatrix,
    ← submatrix_mul_equiv _ _ _ (E1 h), ← submatrix_mul_equiv _ _ _ (E1 h), submatrix_sX_eq_fromBlocks, submatrix_lowerRightUnitriangular, submatrix_upperLeftBlockEmbed]
  simp only [fromBlocks_multiply, one_mul, mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  refine Matrix.ext fun i c => ?_
  simp [low, phi, Matrix.mul_apply, Finset.sum_neg_distrib]

theorem orbitPoint_neg_inv (X : Fin (n - r) → Fin r → Q.y.K) (h : r ≤ n) : (Q.sX n r (-X))⁻¹ = Q.sX n r X := by
  refine inv_eq_right_inv ?_
  apply (Matrix.reindex (E1 h).symm (E1 h).symm).injective
  simp only [reindex_apply, Equiv.symm_symm, submatrix_one_equiv]
  rw [← submatrix_mul_equiv _ _ _ (E1 h), submatrix_sX_eq_fromBlocks, submatrix_sX_eq_fromBlocks, fromBlocks_multiply]
  simp only [mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, ← fromBlocks_one]
  congr 1
  refine Matrix.ext fun i c => ?_
  simp [phi]

include h in
theorem upperLeftBlockEmbed_mul_upperLeftBlockEmbed {x : LocalCorrespondence.LF} (a b : Matrix (Fin r) (Fin r) x.K) : upperLeftBlockEmbed n a * upperLeftBlockEmbed n b = upperLeftBlockEmbed n (a * b) := by
  apply (Matrix.reindex (E1 h).symm (E1 h).symm).injective
  simp only [reindex_apply, Equiv.symm_symm]
  rw [← submatrix_mul_equiv _ _ _ (E1 h), submatrix_upperLeftBlockEmbed, submatrix_upperLeftBlockEmbed, submatrix_upperLeftBlockEmbed, fromBlocks_multiply]
  simp

theorem arg_eq (a : QL.Tri r → Q.x.K) (p : QL.Tri (n - r) → Q.x.K) (X : Fin (n - r) → Fin r → Q.y.K)
    (g₁ g₂ : Matrix (Fin r) (Fin r) Q.x.K) :
    (blockShiftPermMatrix n r * upperLeftBlockEmbed n g₁)⁻¹ * (Q.uT (asm h a (low Q a fun q => X q.1 q.2) p))⁻¹ * (blockShiftPermMatrix n r * upperLeftBlockEmbed n g₂) =
      (Q.lrU n r p * upperLeftBlockEmbed n (Q.uT a * g₁))⁻¹ * Q.sX n r X * upperLeftBlockEmbed n g₂ := by
  have hw : IsUnit (blockShiftPermMatrix n r : Matrix (Fin n) (Fin n) Q.x.K).det := isUnit_iff_ne_zero.2 (det_blockShiftPermMatrix_ne_zero h)
  rw [← Matrix.mul_inv_rev, ← Matrix.mul_assoc (Q.uT _), uT_asm_mul_wwG_eq_wwG_mul, Matrix.mul_assoc (blockShiftPermMatrix n r),
    Matrix.mul_inv_rev (blockShiftPermMatrix n r), Matrix.mul_assoc _ (blockShiftPermMatrix n r)⁻¹, ← Matrix.mul_assoc (blockShiftPermMatrix n r)⁻¹,
    Matrix.nonsing_inv_mul _ hw, one_mul, Matrix.mul_assoc (Q.sX n r (-X)), Matrix.mul_assoc (Q.lrU n r p),
    upperLeftBlockEmbed_mul_upperLeftBlockEmbed h, Matrix.mul_inv_rev (Q.sX n r (-X)), orbitPoint_neg_inv Q X h]

end ArtinGaloisProofs.a5x_xs2
