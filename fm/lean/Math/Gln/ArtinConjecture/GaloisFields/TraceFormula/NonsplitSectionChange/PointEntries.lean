import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.UnipotentIdentity
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

theorem sectionChangeMatrix_mul_baseOrbitNilpotent_apply (h2r : 2 * r < n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (i c : Fin n) :
    (SectionChangeMatrix Q x q * BaseOrbitNilpotent Q n r) i c = if h : c.val < r then SectionChangeMatrix Q x q i ⟨n - r + c.val, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hc
  · rw [Finset.sum_eq_single (⟨n - r + c.val, by omega⟩ : Fin n)]
    · simp only [BaseOrbitNilpotent, of_apply]; rw [if_pos ⟨by simp, hc, by simp⟩, mul_one]
    · intro t _ ht
      simp only [BaseOrbitNilpotent, of_apply]
      rw [if_neg (fun h => ht (Fin.ext (by simp; omega))), mul_zero]
    · simp
  · refine Finset.sum_eq_zero fun t _ => ?_
    simp only [BaseOrbitNilpotent, of_apply]
    rw [if_neg (fun h => hc h.2.1), mul_zero]

theorem sectionChangeMatrix_mul_sectionPart_apply_eq_zero (hrj : r < j) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (i c : Fin n)
    (hc : c.val < j) : (SectionChangeMatrix Q x q * L1 Q q.1) i c = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s.val < j
  · rw [Qm_eq_zero_outside_block Q x q i s (Or.inr (Or.inl hs)), zero_mul]
  · by_cases hcr : r ≤ c.val
    · rw [L1_below Q q.1 s c (by omega) hcr, mul_zero]
    · rw [sectionPart_apply_lowerLeft Q q.1 s c (by omega) (by omega), dif_neg (by omega), mul_zero]

theorem Lr_a0 (hrj : r < j) (hjn : j ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (c : Fin n) :
    ConjugateRowRemainder Q x q ⟨j - 1, by omega⟩ c = if h : c.val < r then -x ⟨c.val, h⟩ else vv Q x q c := by
  simp only [ConjugateRowRemainder, of_apply]
  by_cases hc : (⟨j - 1, by omega⟩ : Fin n) = c
  · rw [if_pos hc]
    have : ¬ c.val < r := by rw [← hc]; simp; omega
    rw [dif_neg this, vv_eq_zero_of_lt Q x q c (by rw [← hc]; simp; omega)]
  · rw [if_neg hc, if_pos (show j - 1 + 1 = j by omega)]

theorem changedPoint_apply_of_row_lt (h2r : 2 * r < n) (hrj : r < j) (hjn : j ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K))
    (i c : Fin n) (hi : i.val < r) : V0 Q x q i c = if i = c then 1 else 0 := by
  have a1 : L1 Q q.1 i ⟨j - 1, by omega⟩ = 0 := by
    rw [L1_up Q q.1 i _ hi, if_neg (fun h => absurd (congrArg Fin.val h) (by simp; omega))]
  have a2 : (SectionChangeMatrix Q x q * L1 Q q.1) i c = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero (fun s _ => by rw [Qm_eq_zero_outside_block Q x q i s (Or.inl hi), zero_mul])
  have a3 : (SectionChangeLowerBlock Q x q - Q.δv • (SectionChangeMatrix Q x q * BaseOrbitNilpotent Q n r)) i c = 0 := by
    rw [Matrix.sub_apply, Bg_eq_zero_outside_block Q x q i c (Or.inl hi), Matrix.smul_apply, sectionChangeMatrix_mul_baseOrbitNilpotent_apply Q h2r]
    split_ifs <;> simp [Qm_eq_zero_outside_block Q x q i _ (Or.inl hi)]
  rw [changedPoint_expansion Q h2r hrj hjn, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, L1_mul_Lr_apply Q hrj hjn, a1, a2, a3,
    L1_up Q q.1 i c hi]
  simp

theorem changedPoint_apply_of_le_row (h2r : 2 * r < n) (hrj : r < j) (hjn : j ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K))
    (i c : Fin n) (hi : j ≤ i.val) : V0 Q x q i c = L1 Q q.1 i c := by
  have a1 : L1 Q q.1 i ⟨j - 1, by omega⟩ = 0 := L1_below Q q.1 i _ (by simp; omega) (by simp; omega)
  have a2 : (SectionChangeMatrix Q x q * L1 Q q.1) i c = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero (fun s _ => by rw [Qm_eq_zero_outside_block Q x q i s (Or.inr (Or.inr hi)), zero_mul])
  have a3 : (SectionChangeLowerBlock Q x q - Q.δv • (SectionChangeMatrix Q x q * BaseOrbitNilpotent Q n r)) i c = 0 := by
    rw [Matrix.sub_apply, Bg_eq_zero_outside_block Q x q i c (Or.inr (Or.inr hi)), Matrix.smul_apply, sectionChangeMatrix_mul_baseOrbitNilpotent_apply Q h2r]
    split_ifs <;> simp [Qm_eq_zero_outside_block Q x q i _ (Or.inr (Or.inr hi))]
  rw [changedPoint_expansion Q h2r hrj hjn, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, L1_mul_Lr_apply Q hrj hjn, a1, a2, a3]
  simp

theorem changedPoint_apply_lowerLeft (h2r : 2 * r < n) (hrj : r < j) (hjn : j ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K))
    (i c : Fin n) (hi : r ≤ i.val) (hij : i.val < j) (hc : c.val < r) :
    V0 Q x q i c = Q.δv * Q.e.f (q.1.1 (⟨i.val - r, by omega⟩, ⟨c.val, hc⟩) - qq Q x q i ⟨n - r + c.val, by omega⟩ -
      im Q (L1 Q q.1 i ⟨j - 1, by omega⟩ * x ⟨c.val, hc⟩)) := by
  rw [changedPoint_expansion Q h2r hrj hjn, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, L1_mul_Lr_apply Q hrj hjn, Lr_a0 Q hrj hjn,
    dif_pos hc, sectionChangeMatrix_mul_sectionPart_apply_eq_zero Q hrj x q i c (by omega), add_zero, Matrix.sub_apply, Matrix.smul_apply, sectionChangeMatrix_mul_baseOrbitNilpotent_apply Q h2r,
    dif_pos hc, sectionPart_apply_lowerLeft Q q.1 i c hi hc, dif_pos hij, smul_eq_mul, Qm_apply_eq_embedding_qq]
  have hB : SectionChangeLowerBlock Q x q i c = Q.e.f (re Q (L1 Q q.1 i ⟨j - 1, by omega⟩ * x ⟨c.val, hc⟩)) := by
    simp only [SectionChangeLowerBlock, of_apply]; rw [dif_pos ⟨hi, hij, hc, hjn⟩]
  rw [hB]
  have := sub_re Q (L1 Q q.1 i ⟨j - 1, by omega⟩ * x ⟨c.val, hc⟩)
  simp only [map_sub]
  linear_combination -this

theorem changedPoint_apply_lowerRight (h2r : 2 * r < n) (hrj : r < j) (hjn : j ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K))
    (i c : Fin n) (hc : r ≤ c.val) :
    V0 Q x q i c = L1 Q q.1 i c + L1 Q q.1 i ⟨j - 1, by omega⟩ * ConjugateRowRemainder Q x q ⟨j - 1, by omega⟩ c +
      ∑ s, Q.e.f (qq Q x q i s) * L1 Q q.1 s c := by
  rw [changedPoint_expansion Q h2r hrj hjn, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, L1_mul_Lr_apply Q hrj hjn, Matrix.sub_apply,
    Matrix.smul_apply, sectionChangeMatrix_mul_baseOrbitNilpotent_apply Q h2r, dif_neg (by omega), Bg_eq_zero_outside_block Q x q i c (Or.inr (Or.inl hc)), Matrix.mul_apply]
  simp [Qm_apply_eq_embedding_qq]

theorem Dm_blockTriangular (q : Q.SectionCoordinates n r j) (hrj : r < j) : (SectionRealPartRows Q q).BlockTriangular id := by
  intro s c hcs
  simp only [SectionRealPartRows, of_apply]
  split_ifs with h1 h2
  · rw [L1_below Q q s c hcs (by omega), re_zero]
  · exact absurd (h2 ▸ hcs) (lt_irrefl _)
  · rfl

theorem det_sectionBlock_eq_one (q : Q.SectionCoordinates n r j) (hrj : r < j) : (SectionRealPartRows Q q).det = 1 := by
  rw [Matrix.det_of_upperTriangular (Dm_blockTriangular Q q hrj)]
  refine Finset.prod_eq_one fun s _ => ?_
  simp only [SectionRealPartRows, of_apply]
  split_ifs
  · rw [L1_diag, re_one]
  · rfl

theorem vecMul_sectionBlock_eq_im (hrj : r < j) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    Matrix.vecMul (w2 Q x q) (SectionRealPartRows Q q.1) = fun s => im Q (vv Q x q s) := by
  rw [w2, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (by rw [det_sectionBlock_eq_one Q q.1 hrj]; exact isUnit_one), Matrix.vecMul_one]

end ArtinGaloisProofs.QuadraticExtensionCoordinates
