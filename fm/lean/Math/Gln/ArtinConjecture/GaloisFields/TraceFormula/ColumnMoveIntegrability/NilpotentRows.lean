import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMoveIntegrability.SectionDecomposition
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMoveIntegrability
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

theorem apply_index_congr {n r j : ℕ} {K : Type*} (yk : QL.TYk n r j → K) (a b a' b' : Fin (n - r)) (h h')
    (ha : a.val = a'.val) (hb : b.val = b'.val) : yk ⟨(a, b), h⟩ = yk ⟨(a', b'), h'⟩ := by
  obtain rfl := Fin.ext ha; obtain rfl := Fin.ext hb; rfl

theorem yd_apply_congr_val {n r j : ℕ} {K : Type*} (yd : QL.TYd n r j → K) (a b a' b' : Fin (n - r)) (h h')
    (ha : a.val = a'.val) (hb : b.val = b'.val) : yd ⟨(a, b), h⟩ = yd ⟨(a', b'), h'⟩ := by
  obtain rfl := Fin.ext ha; obtain rfl := Fin.ext hb; rfl

section
variable {n r j : ℕ} (h2r : 2 * r < n) (hr0 : 0 < r) (hrj : r < j) (hjn : j < n) (hnj : n < j + r)
include h2r hr0 hrj hjn hnj

theorem Lx_mul (X : Fin (j - r) × Fin r → Q.x.K) (M : Matrix (Fin n) (Fin n) Q.x.K) (i k : Fin n) :
    (SectionLowerLeftBlock Q n r j X * M) i k = if h : r ≤ i.val ∧ i.val < j then
      ∑ s : Fin r, X (⟨i.val - r, by omega⟩, s) * M (Fin.castLE (by omega) s) k else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · refine (Fintype.sum_of_injective (Fin.castLE (by omega)) (Fin.castLE_injective _) _ _ (fun t ht => ?_)
      fun s => ?_).symm
    · have : ¬ t.val < r := fun h' => ht ⟨⟨t.val, h'⟩, rfl⟩
      simp only [SectionLowerLeftBlock, Matrix.of_apply]; rw [dif_neg (by omega), zero_mul]
    · simp only [SectionLowerLeftBlock, Matrix.of_apply, Fin.coe_castLE]; rw [dif_pos (by omega)]
  · refine Finset.sum_eq_zero fun s _ => ?_
    simp only [SectionLowerLeftBlock, Matrix.of_apply]; rw [dif_neg (by omega), zero_mul]

theorem nilpotentColumn_mul_apply (v : Fin r → Q.x.K) (M : Matrix (Fin n) (Fin n) Q.x.K) (i k : Fin n) :
    (NCm Q n r j v * M) i k = if h : i.val < r then v ⟨i.val, h⟩ * M ⟨j, hjn⟩ k else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j, hjn⟩]
  · simp only [NCm, Matrix.of_apply, true_and]
    split_ifs <;> simp
  · intro s _ hs
    simp only [NCm, Matrix.of_apply]; rw [dif_neg (fun h' => hs (Fin.ext h'.1)), zero_mul]
  · simp

theorem Nb_mul_apply (c : Fin (j - 1 + r - n + 1) → Q.x.K) (M : Matrix (Fin n) (Fin n) Q.x.K) (i k : Fin n) :
    (CornerNilpotentPart Q n r c * M) i k = if h : i.val < j - 1 + r - n + 1 then
      c ⟨i.val, h⟩ * M ⟨j - 1 + r - n + 1, by omega⟩ k else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j - 1 + r - n + 1, by omega⟩]
  · simp only [CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply, and_true]
    split_ifs <;> first | (exfalso; omega) | simp
  · intro s _ hs
    simp only [CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]
    split_ifs with h1 h2 <;> first | (exfalso; exact hs (Fin.ext h2.2)) | simp
  · simp

omit h2r hr0 hrj hjn hnj in
theorem sum_cm (c : Fin (j - 1 + r - n + 1) → Q.x.K) (f : Fin r → Q.x.K) (m : Fin r) :
    ∑ s : Fin r, f s * cMat Q r (-c) s m = f m - ∑ s : Fin r, f s * ColumnNilpotentPart Q r c s m := by
  rw [cMat_eq, Nc_map_neg]
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, mul_add, mul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_eq_add_neg]

theorem I1 (c : Fin (j - 1 + r - n + 1) → Q.x.K) (q : MixedParameterSpace Q n r j) :
    SectionLowerLeftBlock Q n r j (Tm Q c q).1 = SectionLowerLeftBlock Q n r j q.1 - SectionLowerLeftBlock Q n r j q.1 * CornerNilpotentPart Q n r c := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.sub_apply, Lx_mul Q h2r hr0 hrj hjn hnj]
  simp only [SectionLowerLeftBlock, Tm, Matrix.of_apply]
  split_ifs with h1 h2
  · rw [sum_cm]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [CornerNilpotentPart, Matrix.of_apply, Fin.coe_castLE]
    rw [dif_pos ⟨s.isLt, h1.2.2⟩]
  · exfalso; omega
  · rw [zero_sub, zero_eq_neg]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp only [CornerNilpotentPart, Matrix.of_apply, Fin.coe_castLE]
    rw [dif_neg (by omega), mul_zero]
  · simp

theorem I2a (c : Fin (j - 1 + r - n + 1) → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    SectionUpperRightBlock Q n r j (fun p => z p - cHat Q r c p.1 * sectionUnipotentRowEntry Q yk p.2) =
      SectionUpperRightBlock Q n r j z + NCm Q n r j (-(cHat Q r c)) + NCm Q n r j (-(cHat Q r c)) * SectionStrictUpperPart Q n r j yd yk := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.add_apply, Matrix.add_apply, nilpotentColumn_mul_apply Q h2r hr0 hrj hjn hnj]
  simp only [SectionUpperRightBlock, NCm, SectionStrictUpperPart, sectionUnipotentRowEntry, QS.splitBlockSectionMatrix, Matrix.of_apply, Pi.neg_apply, Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | ring1 | (simp only [add_zero, neg_mul, ← sub_eq_add_neg]; congr 2; exact apply_index_congr yk _ _ _ _ _ _ rfl (by dsimp only; omega))

theorem sum_cm2 (c : Fin (j - 1 + r - n + 1) → Q.x.K) (f : Fin r → Q.x.K) (i : Fin r) :
    ∑ s : Fin r, cMat Q r c i s * f s =
      f i + (if h : i.val < j - 1 + r - n + 1 then c ⟨i.val, h⟩ * f ⟨j - 1 + r - n + 1, by omega⟩ else 0) := by
  rw [cMat_eq]
  simp only [Matrix.add_apply, Matrix.one_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  rw [Finset.sum_eq_single ⟨j - 1 + r - n + 1, by omega⟩]
  · simp only [ColumnNilpotentPart, Matrix.of_apply, and_true]
    split_ifs <;> first | (exfalso; omega) | simp
  · intro s _ hs
    simp only [ColumnNilpotentPart, Matrix.of_apply]
    rw [dif_neg (fun h' => hs (Fin.ext h'.2)), zero_mul]
  · simp

theorem I2b (c : Fin (j - 1 + r - n + 1) → Q.x.K) (y : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    SectionUpperRightBlock Q n r j (fun p => ∑ s : Fin r, cMat Q r c p.1 s * y (s, p.2)) = SectionUpperRightBlock Q n r j y + CornerNilpotentPart Q n r c * SectionUpperRightBlock Q n r j y := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.add_apply, Nb_mul_apply Q h2r hr0 hrj hjn hnj]
  simp only [SectionUpperRightBlock, Matrix.of_apply]
  split_ifs with h1 h2 h3 <;> first | (exfalso; omega) | simp only [mul_zero, add_zero] | skip
  all_goals
    have := sum_cm2 Q h2r hr0 hrj hjn hnj c (fun s => y (s, ⟨(k : ℕ) - (j - 1) - 1, by have := k.isLt; omega⟩)) ⟨i, h1.1⟩
    simp only at this
    rw [this]
  · rw [dif_pos h2]
  · rw [dif_neg h2, add_zero]
end

end ArtinGaloisProofs.ColumnMoveIntegrability
