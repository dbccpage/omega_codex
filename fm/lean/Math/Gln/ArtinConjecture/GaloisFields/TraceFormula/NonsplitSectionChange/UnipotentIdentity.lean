import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.Stabiliser
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

theorem sum_fin_lt (hr : r ≤ n) (f : Fin r → Q.x.K) :
    ∑ s : Fin n, (if h : s.val < r then f ⟨s.val, h⟩ else 0) = ∑ t, f t := by
  refine (Fintype.sum_of_injective (Fin.castLE hr) (Fin.castLE_injective hr) _ _ (fun s hs => ?_) (fun t => ?_)).symm
  · have : ¬ s.val < r := fun h => hs ⟨⟨s.val, h⟩, rfl⟩
    simp [this]
  · simp

def z0 (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : Fin r × Fin (n - (j - 1) - 1) → Q.x.K := fun p =>
  if h : j + p.2.val < n then concatenatedUnipotentEntry Q (n := n) (j := j) q.2 q.1.2.2.2 p.1 ⟨j + p.2.val, h⟩ else 0

def CombinedUpperRightBlock (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if h : i.val < r ∧ j ≤ c.val then concatenatedUnipotentEntry Q (n := n) (j := j) q.2 q.1.2.2.2 ⟨i.val, h.1⟩ c else 0

def SingleColumnMatrix₃ (z' : Fin r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun t c =>
  if h : c.val = j ∧ t.val < r then z' ⟨t.val, h.2⟩ else 0

def Z1f (z1 : Fin r × Fin (n - j - 1) → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if h : i.val < r ∧ j + 1 ≤ c.val then z1 (⟨i.val, h.1⟩, ⟨c.val - j - 1, by omega⟩) else 0

theorem nZ_pred_eq_one_add_combinedUpperRightBlock (hrj : r < j) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : Q.nZ n r (j - 1) (z0 Q q) = 1 + CombinedUpperRightBlock Q q := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.nZ, z0, CombinedUpperRightBlock, of_apply, Matrix.add_apply, Matrix.one_apply]
  by_cases h : i = c
  · subst h; simp only [if_pos rfl]; split_ifs <;> first | (exfalso; omega) | simp
  · rw [if_neg h, if_neg h, zero_add]
    by_cases h1 : i.val < r ∧ j ≤ c.val
    · rw [dif_pos ⟨h1.1, by omega⟩, dif_pos h1, dif_pos (by omega)]
      congr 1; exact Fin.ext (by simp only [Fin.val_mk]; omega)
    · rw [dif_neg h1, dif_neg (by omega)]

theorem nCol_eq (hrj : r < j) (z' : Fin r → Q.x.K) : Q.nCol n r j z' = 1 + SingleColumnMatrix₃ Q (n := n) (j := j) z' := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.nCol, SingleColumnMatrix₃, of_apply, Matrix.add_apply, Matrix.one_apply]
  by_cases h : i = c
  · subst h; rw [if_pos rfl, if_pos rfl, dif_neg (by omega), add_zero]
  · rw [if_neg h, if_neg h, zero_add]

theorem nZ_eq_one_add_upperRightPart (hrj : r < j) (z1 : Fin r × Fin (n - j - 1) → Q.x.K) : Q.nZ n r j z1 = 1 + Z1f Q (n := n) (j := j) z1 := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.nZ, Z1f, of_apply, Matrix.add_apply, Matrix.one_apply]
  by_cases h : i = c
  · subst h; rw [if_pos rfl, if_pos rfl, dif_neg (by omega), add_zero]
  · rw [if_neg h, if_neg h, zero_add]

theorem upperRightPart_mul_columnPart (hrj : r < j) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    Z1f Q (n := n) (j := j) q.1.2.2.2 * SingleColumnMatrix₃ Q (n := n) (j := j) q.2 = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  simp only [Z1f, SingleColumnMatrix₃, of_apply]
  split_ifs with h1 h2 <;> first | (exfalso; omega) | simp

theorem combinedUpperRightBlock_eq (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    CombinedUpperRightBlock Q q = Z1f Q (n := n) (j := j) q.1.2.2.2 + SingleColumnMatrix₃ Q (n := n) (j := j) q.2 := by
  refine Matrix.ext fun i c => ?_
  simp only [CombinedUpperRightBlock, Z1f, SingleColumnMatrix₃, concatenatedUnipotentEntry, of_apply, Matrix.add_apply]
  by_cases h1 : i.val < r ∧ j ≤ c.val
  · rw [dif_pos h1]
    by_cases h2 : c.val = j
    · rw [if_pos h2, dif_neg (by omega), dif_pos ⟨h2, h1.1⟩, zero_add]
    · rw [if_neg h2, dif_pos (by omega), dif_pos ⟨h1.1, by omega⟩, dif_neg (by omega), add_zero]
  · rw [dif_neg h1, dif_neg (by omega), dif_neg (by omega), add_zero]

theorem nZ_mul_nCol_eq_one_add_combinedUpperRightBlock (hrj : r < j) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    Q.nZ n r j q.1.2.2.2 * Q.nCol n r j q.2 = 1 + CombinedUpperRightBlock Q q := by
  rw [nZ_eq_one_add_upperRightPart Q hrj, nCol_eq Q hrj, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, upperRightPart_mul_columnPart Q hrj, combinedUpperRightBlock_eq]
  abel

theorem conjugateRowRemainder_mul_rowMatrix (hrj : r < j) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : ConjugateRowRemainder Q x q * LowerUnipotentRowPart Q n r j x = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  simp only [ConjugateRowRemainder, LowerUnipotentRowPart, of_apply]
  split_ifs with h1 h2 h3 <;> first | (exfalso; omega) | (exfalso; exact h1 (Fin.ext (by omega))) | simp

theorem Zf_mul_Rm_eq_zero (hrj : r < j) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : CombinedUpperRightBlock Q q * LowerUnipotentRowPart Q n r j x = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  simp only [CombinedUpperRightBlock, LowerUnipotentRowPart, of_apply]
  split_ifs with h1 h2 <;> first | (exfalso; omega) | simp

theorem vv_eq_zero_of_lt (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (c : Fin n) (hc : c.val < j) : vv Q x q c = 0 := by
  simp only [vv, concatenatedUnipotentEntry]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [if_neg (by omega), dif_neg (by omega), mul_zero]

theorem Lr_mul_Zf_apply (hrj : r < j) (hjn : j ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (i c : Fin n) :
    (ConjugateRowRemainder Q x q * CombinedUpperRightBlock Q q) i c = if i.val + 1 = j ∧ j ≤ c.val then -vv Q x q c else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i.val + 1 = j
  · have e : ∀ s : Fin n, ConjugateRowRemainder Q x q i s * CombinedUpperRightBlock Q q s c =
        if h : s.val < r then -(x ⟨s.val, h⟩ * (if j ≤ c.val then concatenatedUnipotentEntry Q (n := n) (j := j) q.2 q.1.2.2.2 ⟨s.val, h⟩ c else 0)) else 0 := by
      intro s
      simp only [ConjugateRowRemainder, CombinedUpperRightBlock, of_apply]
      by_cases hs : s.val < r
      · rw [if_neg (by intro h; rw [← h] at hs; omega), if_pos hi, dif_pos hs, dif_pos hs]
        by_cases hc : j ≤ c.val
        · rw [dif_pos ⟨hs, hc⟩, if_pos hc]; ring
        · rw [dif_neg (fun h => hc h.2), if_neg hc]; ring
      · simp [hs]
    rw [Finset.sum_congr rfl fun s _ => e s,
      sum_fin_lt Q (by omega) (fun t => -(x t * if j ≤ c.val then concatenatedUnipotentEntry Q (n := n) (j := j) q.2 q.1.2.2.2 t c else 0))]
    by_cases hc : j ≤ c.val
    · rw [if_pos ⟨hi, hc⟩, vv, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [if_pos hc]
    · rw [if_neg (fun h => hc h.2)]
      simp [hc]
  · rw [if_neg (fun h => hi h.1)]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp only [ConjugateRowRemainder, of_apply]
    split_ifs <;> simp_all

theorem Lr_sum (hrj : r < j) (hjn : j ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    ConjugateRowRemainder Q x q + ConjugateRowRemainder Q x q * CombinedUpperRightBlock Q q + LowerUnipotentRowPart Q n r j x = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.add_apply, Matrix.add_apply, Lr_mul_Zf_apply Q hrj hjn, Matrix.zero_apply]
  by_cases hi : i.val + 1 = j
  · by_cases hic : i = c
    · subst hic
      have a1 : ¬(j ≤ i.val) := by omega
      have a2 : ¬(i.val < r) := by omega
      simp [ConjugateRowRemainder, LowerUnipotentRowPart, a1, a2]
    · by_cases hc : c.val < r
      · have a1 : ¬(j ≤ c.val) := by omega
        simp [ConjugateRowRemainder, LowerUnipotentRowPart, hic, hi, hc, a1]
      · by_cases hcj : j ≤ c.val
        · simp [ConjugateRowRemainder, LowerUnipotentRowPart, hic, hi, hc, hcj]
        · simp [ConjugateRowRemainder, LowerUnipotentRowPart, hic, hi, hc, hcj, vv_eq_zero_of_lt Q x q c (by omega)]
  · simp [ConjugateRowRemainder, LowerUnipotentRowPart, hi]

theorem unipotentIdentity_key (hrj : r < j) (hjn : j ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    (1 + ConjugateRowRemainder Q x q) * Q.nZ n r (j - 1) (z0 Q q) * Q.nRow n r j x = Q.nZ n r j q.1.2.2.2 * Q.nCol n r j q.2 := by
  rw [nZ_mul_nCol_eq_one_add_combinedUpperRightBlock Q hrj, nZ_pred_eq_one_add_combinedUpperRightBlock Q hrj, nRow_eq Q hrj]
  have h1 := conjugateRowRemainder_mul_rowMatrix Q hrj x q
  have h2 := Zf_mul_Rm_eq_zero Q hrj x q
  have h3 := Lr_sum Q hrj hjn x q
  have h4 : ConjugateRowRemainder Q x q * CombinedUpperRightBlock Q q * LowerUnipotentRowPart Q n r j x = 0 := by rw [Matrix.mul_assoc, h2, Matrix.mul_zero]
  have e : (1 + ConjugateRowRemainder Q x q) * (1 + CombinedUpperRightBlock Q q) * (1 + LowerUnipotentRowPart Q n r j x) = 1 + CombinedUpperRightBlock Q q + (ConjugateRowRemainder Q x q + ConjugateRowRemainder Q x q * CombinedUpperRightBlock Q q + LowerUnipotentRowPart Q n r j x) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h1, h2, h4]; abel
  rw [e, h3, add_zero]

end ArtinGaloisProofs.QuadraticExtensionCoordinates
