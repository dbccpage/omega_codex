import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.ChangeOfSections
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

theorem Qm_apply_eq_embedding_qq (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (i c : Fin n) :
    SectionChangeMatrix Q x q i c = Q.e.f (qq Q x q i c) := rfl

theorem qq_eq_zero_outside_block (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (i c : Fin n) (h : i.val < r ∨ c.val < j ∨ j ≤ i.val) :
    qq Q x q i c = 0 := by
  simp only [qq]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem Qm_eq_zero_outside_block (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (i c : Fin n) (h : i.val < r ∨ c.val < j ∨ j ≤ i.val) :
    SectionChangeMatrix Q x q i c = 0 := by
  rw [Qm_apply_eq_embedding_qq, qq_eq_zero_outside_block Q x q i c h, map_zero]

theorem Bg_eq_zero_outside_block (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (i c : Fin n) (h : i.val < r ∨ r ≤ c.val ∨ j ≤ i.val) :
    SectionChangeLowerBlock Q x q i c = 0 := by
  simp only [SectionChangeLowerBlock, of_apply]
  split_ifs with h1 <;> first | rfl | (exfalso; omega)

theorem index_conditions_of_Ef_ne_zero (i c : Fin n) (h : BaseOrbitNilpotent Q n r i c ≠ 0) : n - r ≤ i.val ∧ c.val < r ∧ i.val = n - r + c.val := by
  simp only [BaseOrbitNilpotent, of_apply] at h
  split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

theorem Ef_mul_Qm_eq_zero (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : BaseOrbitNilpotent Q n r * SectionChangeMatrix Q x q = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases h : BaseOrbitNilpotent Q n r i t = 0
  · rw [h, zero_mul]
  · rw [Qm_eq_zero_outside_block Q x q t c (Or.inl (index_conditions_of_Ef_ne_zero Q i t h).2.1), mul_zero]

theorem Ef_mul_Bg_eq_zero (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : BaseOrbitNilpotent Q n r * SectionChangeLowerBlock Q x q = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases h : BaseOrbitNilpotent Q n r i t = 0
  · rw [h, zero_mul]
  · rw [Bg_eq_zero_outside_block Q x q t c (Or.inl (index_conditions_of_Ef_ne_zero Q i t h).2.1), mul_zero]

theorem Bg_mul_Ef_eq_zero (h2r : 2 * r < n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : SectionChangeLowerBlock Q x q * BaseOrbitNilpotent Q n r = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases h : BaseOrbitNilpotent Q n r t c = 0
  · rw [h, mul_zero]
  · have := index_conditions_of_Ef_ne_zero Q t c h
    rw [Bg_eq_zero_outside_block Q x q i t (Or.inr (Or.inl (by omega))), zero_mul]

theorem stabiliserMatrix_eq_one_add (h2r : 2 * r < n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    SectionChangeMatrix₂ Q x q = 1 + SectionChangeMatrix Q x q + (SectionChangeLowerBlock Q x q - Q.δv • (SectionChangeMatrix Q x q * BaseOrbitNilpotent Q n r)) := by
  simp only [SectionChangeMatrix₂, gS, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Ef_mul_Qm_eq_zero, Ef_mul_Bg_eq_zero, Bg_mul_Ef_eq_zero Q h2r]
  rw [smul_sub]
  have : BaseOrbitNilpotent Q n r + 0 + 0 - (BaseOrbitNilpotent Q n r + SectionChangeMatrix Q x q * BaseOrbitNilpotent Q n r + 0) = -(SectionChangeMatrix Q x q * BaseOrbitNilpotent Q n r) := by abel
  rw [← smul_sub, this, smul_neg]
  abel

theorem L1_mul_Lr_apply (hrj : r < j) (hjn : j ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (i c : Fin n) :
    (L1 Q q.1 * ConjugateRowRemainder Q x q) i c = L1 Q q.1 i ⟨j - 1, by omega⟩ * ConjugateRowRemainder Q x q ⟨j - 1, by omega⟩ c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)]
  · intro t _ ht
    have : ConjugateRowRemainder Q x q t c = 0 := by
      simp only [ConjugateRowRemainder, of_apply]
      split_ifs with h1 h2 <;> first | rfl | (exfalso; exact ht (Fin.ext (by simp; omega)))
    rw [this, mul_zero]
  · simp

theorem Qm_mul_L1_apply_eq_zero (hrj : r < j) (hjn : j ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (i : Fin n) :
    (SectionChangeMatrix Q x q * L1 Q q.1) i ⟨j - 1, by omega⟩ = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s.val < j
  · rw [Qm_eq_zero_outside_block Q x q i s (Or.inr (Or.inl hs)), zero_mul]
  · rw [L1_below Q q.1 s _ (by simp; omega) (by simp; omega), mul_zero]

theorem Qm_mul_L1_mul_Lr (hrj : r < j) (hjn : j ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    SectionChangeMatrix Q x q * (L1 Q q.1 * ConjugateRowRemainder Q x q) = 0 := by
  rw [← Matrix.mul_assoc]
  ext i c
  rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)]
  · rw [Qm_mul_L1_apply_eq_zero Q hrj hjn, zero_mul]
  · intro t _ ht
    have : ConjugateRowRemainder Q x q t c = 0 := by
      simp only [ConjugateRowRemainder, of_apply]
      split_ifs with h1 h2 <;> first | rfl | (exfalso; exact ht (Fin.ext (by simp; omega)))
    rw [this, mul_zero]
  · simp

theorem sectionChangeLowerBlock_sub_smul_apply_of_le (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (i s : Fin n) (hs : r ≤ s.val) :
    (SectionChangeLowerBlock Q x q - Q.δv • (SectionChangeMatrix Q x q * BaseOrbitNilpotent Q n r)) i s = 0 := by
  rw [Matrix.sub_apply, Matrix.smul_apply, Bg_eq_zero_outside_block Q x q i s (Or.inr (Or.inl hs)), Matrix.mul_apply,
    Finset.sum_eq_zero fun t _ => ?_]
  · simp
  · by_cases h : BaseOrbitNilpotent Q n r t s = 0
    · rw [h, mul_zero]
    · exact absurd (index_conditions_of_Ef_ne_zero Q t s h).2.1 (by omega)

theorem BqP (hrj : r < j) (hjn : j ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    (SectionChangeLowerBlock Q x q - Q.δv • (SectionChangeMatrix Q x q * BaseOrbitNilpotent Q n r)) * (L1 Q q.1 + L1 Q q.1 * ConjugateRowRemainder Q x q) =
      SectionChangeLowerBlock Q x q - Q.δv • (SectionChangeMatrix Q x q * BaseOrbitNilpotent Q n r) := by
  ext i c
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · by_cases hc : c.val < r
    · rw [Matrix.add_apply, L1_up Q q.1 c c hc, L1_mul_Lr_apply Q hrj hjn, L1_up Q q.1 c _ hc, if_pos rfl,
        if_neg (by intro h; rw [Fin.ext_iff] at h; simp at h; omega)]
      simp
    · rw [sectionChangeLowerBlock_sub_smul_apply_of_le Q x q i c (by omega), zero_mul]
  · intro s _ hs
    by_cases hsr : s.val < r
    · rw [Matrix.add_apply, L1_up Q q.1 s c hsr, if_neg hs, L1_mul_Lr_apply Q hrj hjn, L1_up Q q.1 s _ hsr,
        if_neg (by intro h; rw [Fin.ext_iff] at h; simp at h; omega)]
      simp
    · rw [sectionChangeLowerBlock_sub_smul_apply_of_le Q x q i s (by omega), zero_mul]
  · simp

theorem changedPoint_expansion (h2r : 2 * r < n) (hrj : r < j) (hjn : j ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    V0 Q x q = L1 Q q.1 + L1 Q q.1 * ConjugateRowRemainder Q x q + SectionChangeMatrix Q x q * L1 Q q.1 + (SectionChangeLowerBlock Q x q - Q.δv • (SectionChangeMatrix Q x q * BaseOrbitNilpotent Q n r)) := by
  rw [V0, stabiliserMatrix_eq_one_add Q h2r, Matrix.mul_assoc, Matrix.mul_add (L1 Q q.1), Matrix.mul_one, Matrix.add_mul, Matrix.add_mul,
    Matrix.one_mul, Matrix.mul_add (SectionChangeMatrix Q x q), Qm_mul_L1_mul_Lr Q hrj hjn, add_zero, BqP Q hrj hjn]

end ArtinGaloisProofs.QuadraticExtensionCoordinates
